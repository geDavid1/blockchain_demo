import hashlib
import json
import random
import time
import sys
from typing import List, Optional, Tuple


def inv_mod(k: int, p: int) -> int:
    #modular inverz
    return pow(k, -1, p)



Point = Optional[Tuple[int, int]]

class Curve:
    def __init__(self, p: int = 23, a: int = 1, b: int = 1,
        G: Tuple[int,int] = (9,7), n: int = 28, name: str = "demo"):
        self.p = p
        self.a = a
        self.b = b
        self.G = G
        self.n = n
        self.name = name

    def is_on_curve(self, P: Point) -> bool:
        if P is None:
            return True
        x, y = P
        return (y * y - (x * x * x + self.a * x + self.b)) % self.p == 0



O = None

def point_neg(P: Point, curve: Curve) -> Point:
    if P is None:
        return None
    x, y = P
    return (x, (-y) % curve.p)


def point_add(P: Point, Q: Point, curve: Curve) -> Point:
    if P is None:
        return Q
    if Q is None:
        return P

    p = curve.p
    if P[0] == Q[0] and (P[1] != Q[1] % p):
        return None

    if P == Q:
        # lambda = (3*x1^2 + a)/(2*y1)
        if P[1] == 0:
            return None
        lam = ((3 * P[0] * P[0] + curve.a) * inv_mod(2 * P[1] % p, p)) % p
    else:
        # lambda = (y2 - y1)/(x2 - x1)
        if (Q[0] - P[0]) % p == 0:
            return None
        lam = ((Q[1] - P[1]) * inv_mod((Q[0] - P[0]) % p, p)) % p

    x_r = (lam * lam - P[0] - Q[0]) % p
    y_r = (lam * (P[0] - x_r) - P[1]) % p
    return (x_r, y_r)


def scalar_mult(k: int, P: Point, curve: Curve) -> Point:
    if k % curve.n == 0 or P is None:
        return None
    if k < 0:
        return scalar_mult(-k, point_neg(P, curve), curve)

    result = None
    addend = P

    while k:
        if k & 1:
            result = point_add(result, addend, curve)
        addend = point_add(addend, addend, curve)
        k >>= 1
    return result



def sha256_hex(data: str) -> str:
    return hashlib.sha256(data.encode()).hexdigest()


def hash_to_int(message: str, n: int) -> int:
    h = hashlib.sha256(message.encode("utf-8")).digest()
    return int.from_bytes(h, "big") % n



def generate_keypair(curve: Curve) -> Tuple[int, Point]:
    d = random.randrange(1, curve.n)
    Q = scalar_mult(d, curve.G, curve)
    return d, Q


def math_gcd(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return abs(a)


def ecdsa_sign(message: str, d: int, curve: Curve) -> Tuple[int, int]:
    n = curve.n
    z = hash_to_int(message, n)

    while True:
        k = random.randrange(1, n)
        if math_gcd(k, n) != 1:
            continue
        P = scalar_mult(k, curve.G, curve)
        if P is None:
            continue
        x1, _ = P
        r = x1 % n
        if r == 0:
            continue
        k_inv = inv_mod(k, n)
        s = (k_inv * (z + r * d)) % n
        if s == 0 or math_gcd(s, n) != 1:
            continue
        return r, s


def ecdsa_verify(message: str, signature: Tuple[int,int], Q: Point, curve: Curve) -> bool:
    r, s = signature
    n = curve.n
    if not (1 <= r < n and 1 <= s < n):
        return False
    if math_gcd(s, n) != 1:
        return False
    z = hash_to_int(message, n)
    w = inv_mod(s, n)
    u1 = (z * w) % n
    u2 = (r * w) % n
    P = point_add(scalar_mult(u1, curve.G, curve), scalar_mult(u2, Q, curve), curve)
    if P is None:
        return False
    x1, _ = P
    return (x1 % n) == r


class KeyPair:
    def __init__(self, curve: Curve):
        self.curve = curve
        self.priv, self.pub = generate_keypair(self.curve)

    def public_key_hex(self) -> str:
        if self.pub is None:
            return "00"
        x, y = self.pub
        return f"{x:064x}{y:064x}"

    def sign(self, message: str) -> Tuple[int,int]:
        return ecdsa_sign(message, self.priv, self.curve)

    def verify(self, message: str, signature: Tuple[int,int]) -> bool:
        return ecdsa_verify(message, signature, self.pub, self.curve)


class Transaction:
    def __init__(self, sender_pub_hex: str, recipient_pub_hex: str, amount: float, signature: Optional[Tuple[int,int]] = None):
        self.sender = sender_pub_hex
        self.recipient = recipient_pub_hex
        self.amount = amount
        self.timestamp = time.time()
        self.signature = signature

    def to_dict(self):
        return {
            "sender": self.sender,
            "recipient": self.recipient,
            "amount": self.amount,
            "timestamp": self.timestamp
        }

    def sign(self, keypair: KeyPair):
        if keypair.public_key_hex() != self.sender:
            raise ValueError("Invalid keypair")
        msg = json.dumps(self.to_dict(), sort_keys=True)
        self.signature = keypair.sign(msg)

    def verify_signature(self, curve: Curve) -> bool:
        if self.signature is None:
            return False
        msg = json.dumps(self.to_dict(), sort_keys=True)
        try:
            x_hex = self.sender[:64]
            y_hex = self.sender[64:]
            x = int(x_hex, 16)
            y = int(y_hex, 16)
            Q = (x, y)
            return ecdsa_verify(msg, self.signature, Q, curve)
        except Exception:
            return False


class MerkleTree:
    @staticmethod
    def merkle_root_from_transaction_hashes(hashes: List[str]) -> Optional[str]:
        if not hashes:
            return None
        layer = hashes[:]
        while len(layer) > 1:
            if len(layer) % 2 == 1:
                layer.append(layer[-1])
            next_layer = []
            for i in range(0, len(layer), 2):
                combined = layer[i] + layer[i+1]
                next_layer.append(sha256_hex(combined))
            layer = next_layer
        return layer[0]

    @staticmethod
    def merkle_root_from_transactions(transactions: List[Transaction]) -> Optional[str]:
        hashes = [sha256_hex(json.dumps(tx.to_dict(), sort_keys=True) + (str(tx.signature) if tx.signature else "")) for tx in transactions]
        return MerkleTree.merkle_root_from_transaction_hashes(hashes)


class Block:
    def __init__(self, transactions: List[Transaction], prev_hash: str, difficulty: int):
        self.timestamp = time.time()
        self.transactions = transactions[:]
        self.prev_hash = prev_hash
        self.merkle_root = MerkleTree.merkle_root_from_transactions(self.transactions)
        self.nonce = 0
        self.hash_value: Optional[str] = None
        self.difficulty = difficulty

    def header_string(self) -> str:
        return json.dumps({
            "timestamp": self.timestamp,
            "prev_hash": self.prev_hash,
            "merkle_root": self.merkle_root,
            "nonce": self.nonce
        }, sort_keys=True)

    def compute_hash(self) -> str:
        return sha256_hex(self.header_string())

    def mine(self, max_tries: Optional[int] = None) -> str:
        target = "0" * self.difficulty
        tries = 0
        while True:
            self.hash_value = self.compute_hash()
            if self.hash_value.startswith(target):
                return self.hash_value
            self.nonce += 1
            tries += 1
            if max_tries is not None and tries >= max_tries:
                raise RuntimeError("max_tries reached, can't find block.")


class Blockchain:
    def __init__(self, curve: Curve, difficulty: int = 5):
        self.chain: List[Block] = []
        self.difficulty = difficulty
        self.curve = curve
        self.create_genesis_block()

    def create_genesis_block(self):
        genesis_tx = Transaction("0", "0", 0.0)
        genesis = Block([genesis_tx], prev_hash="0", difficulty=self.difficulty)
        genesis.mine()
        self.chain.append(genesis)

    def add_block(self, transactions: List[Transaction]):
        for tx in transactions:
            if not tx.verify_signature(self.curve):
                raise ValueError("Invalid Signature in one of the transactions.")
        prev_hash = self.chain[-1].hash_value
        block = Block(transactions, prev_hash, difficulty=self.difficulty)
        block.mine()
        self.chain.append(block)

    def is_valid_chain(self) -> bool:
        for i in range(1, len(self.chain)):
            cur = self.chain[i]
            prev = self.chain[i-1]
            if cur.prev_hash != prev.hash_value:
                print(f"Invalid prev_hash at index {i}")
                return False
            if cur.compute_hash() != cur.hash_value:
                print(f"Invalid hash at index {i}")
                return False
            recomputed_merkle = MerkleTree.merkle_root_from_transactions(cur.transactions)
            if recomputed_merkle != cur.merkle_root:
                print(f"Invalid merkle root at index {i}")
                return False
        return True

    def __repr__(self):
        lines = []
        for idx, blk in enumerate(self.chain):
            lines.append(f"=== Block {idx} ===")
            lines.append(f"Timestamp   : {time.ctime(blk.timestamp)}")
            lines.append(f"Prev hash   : {blk.prev_hash}")
            lines.append(f"Merkle root : {blk.merkle_root}")
            lines.append(f"Nonce       : {blk.nonce}")
            lines.append(f"Hash        : {blk.hash_value}")
            lines.append(f"Tx count    : {len(blk.transactions)}")
        return "\n".join(lines)



def demo():

    curve = Curve(name="demo")

    alice = KeyPair(curve)
    bob = KeyPair(curve)

    print("Alice public key:", alice.public_key_hex())
    print("Bob public key  :", bob.public_key_hex())

    chain = Blockchain(curve=curve, difficulty=5)

    # --- Valid transactions ---
    tx1 = Transaction(sender_pub_hex=alice.public_key_hex(), recipient_pub_hex=bob.public_key_hex(), amount=10.0)
    tx1.sign(alice)

    tx2 = Transaction(sender_pub_hex=bob.public_key_hex(), recipient_pub_hex=alice.public_key_hex(), amount=1.5)
    tx2.sign(bob)

    tx3 = Transaction(sender_pub_hex=alice.public_key_hex(), recipient_pub_hex=bob.public_key_hex(), amount=0.75)
    tx3.sign(alice)

    print("\n=== Block 1 (2 valid transactions) ===")
    chain.add_block([tx1, tx2])

    print("=== Block 2 (tx3 duplicated — 2 transactions) ===")
    chain.add_block([tx3, tx3])

    print("\n=== Blockchain structure ===\n")
    print(chain)

    print("\n=== All Transactions From All Blocks ===")
    for i, block in enumerate(chain.chain):
        print(f"\n-- Block {i} --")
        for t in block.transactions:
            print(f"from {t.sender[:8]}... to {t.recipient[:8]}... amount={t.amount} sig_ok={t.verify_signature(curve)}")

    print("\nChain validity:", chain.is_valid_chain())

    #Fake transaction
    print("\n=== Failed Transaction With Invalid Signature (Detailed) ===")

    fake_tx = Transaction(sender_pub_hex=alice.public_key_hex(),
                          recipient_pub_hex=bob.public_key_hex(),
                          amount=99.0)

    #Expected message
    msg = json.dumps(fake_tx.to_dict(), sort_keys=True)
    print("\nMessage that SHOULD be signed by Alice:\n", msg)

    print("\nCorrect signer public key (Alice):")
    print(alice.public_key_hex())

    print("\nAttacker tries to sign with Bob's key instead:")
    print(bob.public_key_hex())

    #Try signing with wrong key
    try:
        fake_tx.sign(bob)
    except ValueError as e:
        error_msg = f"[ERROR: Signature failed – {str(e)}]"
        fake_tx.signature = error_msg
        print("\nSignature creation failed (expected):", str(e))

    print("\nFake signature object:", fake_tx.signature)

    print("\nTrying to add fake transaction to chain...")
    try:
        chain.add_block([fake_tx])
    except ValueError as e:
        print("Chain rejected fake transaction:", e)

    print("\nVerification attempt")
    sig_ok = fake_tx.verify_signature(curve)

    if not sig_ok:
        print("Verification failed: Signature Missmatch")

    print("sig_ok =", sig_ok)



if __name__ == "__main__":
    demo()

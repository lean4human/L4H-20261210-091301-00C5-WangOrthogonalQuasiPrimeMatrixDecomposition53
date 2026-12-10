import Mathlib

def wang53LeftInverse {K : Type} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) : Prop :=
  m ≤ n ∧ ∃ B : Matrix (Fin m) (Fin m) K,
    B * A = (fun i j => if i.val = j.val then 1 else 0)

def wang53RightInverse {K : Type} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) : Prop :=
  n ≤ m ∧ ∃ C : Matrix (Fin n) (Fin n) K,
    A * C = (fun i j => if i.val = j.val then 1 else 0)

def wang53QuasiInvertible {K : Type} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) : Prop :=
  (wang53LeftInverse A ∧ ¬ wang53RightInverse A) ∨
    (wang53RightInverse A ∧ ¬ wang53LeftInverse A)

def wang53SemiPrime (m n : ℕ) : Prop :=
  Nat.Prime (min m n)

def wang53QuasiPrime {K : Type} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) : Prop :=
  ∃ k : ℕ, ∃ U : Matrix (Fin m) (Fin k) K, ∃ V : Matrix (Fin k) (Fin n) K,
    wang53SemiPrime m k ∧ wang53SemiPrime k n ∧
    wang53QuasiInvertible U ∧ wang53QuasiInvertible V ∧ U * V = A

def wang53Conjecture (K : Type) [Field K] [StarRing K] : Prop :=
  ∀ n : ℕ, Even n → 2 < n →
    ∀ A : Matrix (Fin n) (Fin n) K,
      ∃ X Y : Matrix (Fin n) (Fin n) K,
        wang53QuasiPrime X ∧ wang53QuasiPrime Y ∧
        X * Y.conjTranspose = 0 ∧ X.conjTranspose * Y = 0 ∧ X + Y = A

def wishpool_target_prop : Prop :=
  wang53Conjecture ℝ ∧ wang53Conjecture ℂ

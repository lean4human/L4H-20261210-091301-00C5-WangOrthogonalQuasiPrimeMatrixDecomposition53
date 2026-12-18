import Mathlib
import Target

def wang53Pad {K : Type} [Zero K] [One K] {m n : ℕ} : Matrix (Fin m) (Fin n) K :=
  fun i j => if i.val = j.val then 1 else 0

lemma wang53_top_mul {K : Type} [Field K] {k : ℕ} (hk : k < 4)
    (U : Matrix (Fin 4) (Fin k) K)
    (h : ∃ C : Matrix (Fin k) (Fin k) K, U * C = wang53Pad) :
    ∀ j : Fin k, U 3 j = 0 := by
  obtain ⟨C, hC⟩ := h
  let W : Matrix (Fin k) (Fin k) K := fun a b => U (Fin.castLE (Nat.le_of_lt hk) a) b
  have hWC : W * C = 1 := by
    ext a b
    have hab := congrFun (congrFun hC (Fin.castLE (Nat.le_of_lt hk) a)) b
    rw [Matrix.mul_apply] at hab
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [W, wang53Pad, Fin.val_castLE] at *
    rw [hab]
    simp [Fin.ext_iff]
  have hCW : C * W = 1 := mul_eq_one_comm.mp hWC
  have hU : ∀ i j, U i j = ∑ s, wang53Pad i s * W s j := by
    intro i j
    have h1 : U i j = ∑ a, U i a * (1 : Matrix (Fin k) (Fin k) K) a j := by
      simp [Matrix.one_apply]
    rw [h1, ← hCW]
    simp only [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    have h2 := congrFun (congrFun hC i) s
    rw [Matrix.mul_apply] at h2
    rw [← h2, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring
  intro j
  rw [hU]
  apply Finset.sum_eq_zero
  intro s _
  have hs : (3 : Fin 4).val ≠ s.val := by
    have := s.isLt
    have := hk; omega
  unfold wang53Pad
  rw [ite_eq_right hs, zero_mul]

lemma wang53_quasiPrime_entry {K : Type} [Field K]
    (A : Matrix (Fin 4) (Fin 4) K) (hA : wang53QuasiPrime A) : A 3 3 = 0 := by
  obtain ⟨k, U, V, hk1, hk2, hU, hV, hUV⟩ := hA
  have hk : k < 4 := by
    by_contra hlt
    have hm : min 4 k = 4 := min_eq_left (Nat.le_of_not_gt hlt)
    rw [wang53SemiPrime, hm] at hk1
    exact (by decide : ¬ Nat.Prime 4) hk1
  have hright : ∃ C : Matrix (Fin k) (Fin k) K, U * C = wang53Pad := by
    rcases hU with ⟨hL, _⟩ | ⟨hR, _⟩
    · exfalso
      have h4k : 4 ≤ k := hL.1
      have hm : min 4 k = 4 := min_eq_left h4k
      rw [wang53SemiPrime, hm] at hk1
      exact (by decide : ¬ Nat.Prime 4) hk1
    · exact hR.2
  have hzero := wang53_top_mul hk U hright
  rw [← hUV, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [hzero j, zero_mul]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨X, Y, hX, hY, _, _, hsum⟩ := h.1 4 (by decide) (by decide) 1
  have h33 := congrFun (congrFun hsum 3) 3
  rw [Matrix.add_apply, Matrix.one_apply_eq, wang53_quasiPrime_entry X hX,
    wang53_quasiPrime_entry Y hY, add_zero] at h33
  exact zero_ne_one h33

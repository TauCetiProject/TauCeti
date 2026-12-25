/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hessenberg.Basic

/-!
# Lower bandwidth of a matrix commuting with an unreduced Hessenberg matrix

When `B` commutes with an unreduced upper Hessenberg matrix, the first column of `B`
determines its lower bandwidth. In a cometric association scheme, the matrices of Krein
parameters commute and the first column of the `r`th such matrix is the `r`th coordinate
vector. The bandwidth bound then gives the vanishing of the parameters above degree `r + j`.
-/

public section

namespace Matrix

/-- If the first column of `B` vanishes below row `r` and `B` commutes with an unreduced
upper Hessenberg matrix, then column `j` of `B` vanishes below row `j + r`. -/
theorem IsUnreducedHessenberg.apply_eq_zero_of_commute {R : Type*} [Semiring R]
    [NoZeroDivisors R] {n r : ℕ} {H B : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hH : H.IsUnreducedHessenberg) (hc : Commute H B)
    (h₀ : ∀ i : Fin (n + 1), r < i.val → B i 0 = 0)
    {i j : Fin (n + 1)} (hij : j.val + r < i.val) : B i j = 0 := by
  obtain ⟨hband, hsub⟩ := isUnreducedHessenberg_fin_iff.mp hH
  induction j using WellFoundedLT.induction generalizing i with
  | ind j ih =>
    cases j using Fin.cases with
    | zero => exact h₀ i (by simpa using hij)
    | succ k =>
      have hk : k.succ.val = k.castSucc.val + 1 := rfl
      -- In column k of H B every summand vanishes by the bound on earlier columns.
      have hz : (H * B) i k.castSucc = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        by_cases ha : a.val + 1 < i.val
        · rw [hband i a ha, zero_mul]
        · rw [ih k.castSucc k.castSucc_lt_succ (i := a) (by omega), mul_zero]
      -- In B H the only remaining term has a nonzero subdiagonal factor.
      rw [hc.eq, Matrix.mul_apply, Finset.sum_eq_single k.succ] at hz
      · exact (mul_eq_zero.mp hz).resolve_right (hsub k.succ k.castSucc rfl)
      · intro a _ ha
        rcases lt_or_gt_of_ne ha with hlt | hgt
        · rw [ih a hlt (i := i) (by omega), zero_mul]
        · rw [hband a k.castSucc (by omega), mul_zero]
      · simp

end Matrix

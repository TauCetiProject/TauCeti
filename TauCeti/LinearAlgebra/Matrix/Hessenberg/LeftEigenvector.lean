/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hessenberg.Basic

/-!
# Left eigenvectors of unreduced upper Hessenberg matrices

If the first coordinate vanishes, the left eigenvector equation forces each successive
coordinate to vanish because the subdiagonal entries are nonzero. Over a ring without zero
divisors, applying this to a difference shows that the eigenvalue and the first coordinate
determine the vector.

In a cometric association scheme the rows of the dual eigenmatrix are left eigenvectors of
the matrix with entries `q^k_{1j}` in row `k`, column `j`. Their first coordinates are all one,
so distinct rows give distinct dual eigenvalues.
-/

public section

namespace Matrix.IsUnreducedHessenberg

variable {K : Type*} {n : ℕ}

/-- A left eigenvector of an unreduced upper Hessenberg matrix vanishing at the first
coordinate is zero. -/
theorem eq_zero_of_vecMul_eq_smul [NonUnitalNonAssocSemiring K] [NoZeroDivisors K]
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hH : H.IsUnreducedHessenberg)
    {v : Fin (n + 1) → K} {μ : K} (hv : v ᵥ* H = μ • v) (h₀ : v 0 = 0) : v = 0 := by
  obtain ⟨hband, hsub⟩ := isUnreducedHessenberg_fin_iff.mp hH
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    cases i using Fin.cases with
    | zero => exact h₀
    | succ k =>
      have hk := congrFun hv k.castSucc
      rw [vecMul, dotProduct, Pi.smul_apply, ih k.castSucc k.castSucc_lt_succ,
        Pi.zero_apply, smul_zero, Finset.sum_eq_single k.succ] at hk
      · exact (mul_eq_zero.mp hk).resolve_right (hsub k.succ k.castSucc rfl)
      · intro j _ hj
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · rw [ih j hlt, Pi.zero_apply, zero_mul]
        · rw [hband j k.castSucc hgt, mul_zero]
      · simp

/-- For an unreduced upper Hessenberg matrix, distinct left eigenvectors with a common
first coordinate have distinct eigenvalues. -/
theorem injective_of_vecMul_eq_smul [NonUnitalNonAssocRing K] [NoZeroDivisors K]
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hH : H.IsUnreducedHessenberg) {ι : Type*}
    {v : ι → Fin (n + 1) → K} {μ : ι → K} (hinj : Function.Injective v)
    (hv : ∀ i, v i ᵥ* H = μ i • v i) (h₀ : ∀ i j, v i 0 = v j 0) :
    Function.Injective μ := by
  intro i j hij
  apply hinj
  apply sub_eq_zero.mp
  refine hH.eq_zero_of_vecMul_eq_smul (μ := μ j) ?_ ?_
  · rw [sub_vecMul, hv, hv, hij, smul_sub]
  · exact sub_eq_zero.mpr (h₀ i j)

end Matrix.IsUnreducedHessenberg

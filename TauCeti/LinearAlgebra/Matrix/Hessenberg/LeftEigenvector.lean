/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hessenberg.Basic

/-!
# Left eigenvectors of upper Hessenberg matrices

If the first coordinate vanishes, the left eigenvector equation forces each successive
coordinate to vanish if
right multiplication by each subdiagonal entry reflects zero.
This holds in particular for right-regular entries. Over a ring without zero
divisors, applying this to a difference shows that the eigenvalue and the first coordinate
determine the vector.

In a cometric association scheme the rows of the dual eigenmatrix are left eigenvectors of
the matrix with entries `q^k_{1j}` in row `k`, column `j`. Their first coordinates are all one,
so distinct rows give distinct dual eigenvalues.
-/

public section

namespace Matrix

variable {K : Type*} {n : ℕ}

/-- If right multiplication by each subdiagonal entry reflects zero, a left eigenvector
of an upper Hessenberg matrix vanishing at the first coordinate is zero. -/
theorem IsUpperHessenberg.eq_zero_of_vecMul_eq_smul [NonUnitalNonAssocSemiring K]
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hH : H.IsUpperHessenberg)
    (hsub : ∀ j : Fin n, ∀ x : K, x * H j.succ j.castSucc = 0 → x = 0)
    {v : Fin (n + 1) → K} {μ : K} (hv : v ᵥ* H = μ • v) (h₀ : v 0 = 0) : v = 0 := by
  have hband := isUpperHessenberg_fin_iff.mp hH
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    cases i using Fin.cases with
    | zero => exact h₀
    | succ k =>
      have hk := congrFun hv k.castSucc
      rw [vecMul, dotProduct, Pi.smul_apply, ih k.castSucc k.castSucc_lt_succ,
        Pi.zero_apply, smul_zero, Finset.sum_eq_single k.succ] at hk
      · exact hsub k _ hk
      · intro j _ hj
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · rw [ih j hlt, Pi.zero_apply, zero_mul]
        · rw [hband j k.castSucc hgt, mul_zero]
      · simp

namespace IsUnreducedHessenberg

/-- A left eigenvector of an unreduced upper Hessenberg matrix vanishing at the first
coordinate is zero. -/
theorem eq_zero_of_vecMul_eq_smul [NonUnitalNonAssocSemiring K] [NoZeroDivisors K]
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hH : H.IsUnreducedHessenberg)
    {v : Fin (n + 1) → K} {μ : K} (hv : v ᵥ* H = μ • v) (h₀ : v 0 = 0) : v = 0 := by
  obtain ⟨hband, hsub⟩ := isUnreducedHessenberg_fin_iff.mp hH
  exact (isUpperHessenberg_fin_iff.mpr hband).eq_zero_of_vecMul_eq_smul
    (fun j _ hx ↦ (mul_eq_zero.mp hx).resolve_right (hsub j.succ j.castSucc rfl)) hv h₀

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

end IsUnreducedHessenberg

end Matrix

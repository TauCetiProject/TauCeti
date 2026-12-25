/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hessenberg.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Left eigenvectors of unreduced upper Hessenberg matrices

For a fixed eigenvalue the first coordinate determines a left eigenvector. Indeed, deleting
the first row and last column of the shifted matrix gives a nonsingular triangular matrix.

In a cometric association scheme the rows of the dual eigenmatrix are left eigenvectors of
the matrix with entries `q^k_{1j}` in row `k`, column `j`. Their first coordinates are all one,
so distinct rows give distinct dual eigenvalues.
-/

public section

namespace Matrix.IsUnreducedHessenberg

variable {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
  {H : Matrix (Fin (n + 1)) (Fin (n + 1)) K}

/-- A left eigenvector of an unreduced upper Hessenberg matrix vanishing at the first
coordinate is zero. -/
theorem eq_zero_of_vecMul_eq_smul (hH : H.IsUnreducedHessenberg)
    {v : Fin (n + 1) → K} {μ : K} (hv : v ᵥ* H = μ • v) (h₀ : v 0 = 0) : v = 0 := by
  let A := H - μ • 1
  have hA : v ᵥ* A = 0 := by
    rw [show A = H - μ • 1 from rfl, vecMul_sub, vecMul_smul, vecMul_one, hv, sub_self]
  have ht : v ∘ Fin.succ = 0 := by
    apply Matrix.eq_zero_of_vecMul_eq_zero
      (hH.sub_smul_one μ).det_submatrix_succ_castSucc_ne_zero
    ext j
    have hj := congrFun hA j.castSucc
    simpa only [vecMul, dotProduct, Fin.sum_univ_succ, h₀, zero_mul, zero_add, A,
      submatrix_apply, Function.comp_apply, Pi.zero_apply] using hj
  funext i
  exact Fin.cases h₀ (fun j ↦ congrFun ht j) i

/-- Distinct left eigenvectors with a common first coordinate have distinct eigenvalues. -/
theorem injective_of_vecMul_eq_smul (hH : H.IsUnreducedHessenberg) {ι : Type*}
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

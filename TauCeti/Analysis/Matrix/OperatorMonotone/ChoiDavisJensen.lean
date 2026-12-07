/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.Matrix.OperatorMonotone.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.Matrix.OperatorJensen
import TauCeti.Analysis.Matrix.OperatorMonotone.Inverse
import TauCeti.Analysis.Matrix.OperatorMonotone.Rpow

/-!
# The Choi–Davis–Jensen inequality

Let `Φ` be a positive unital linear map from `n × n` to `m × m` complex matrices, and let `f` be
operator convex on a set `I`. Then for every Hermitian `A` with spectrum in `I`,

`cfc f (Φ A) ≤ Φ (cfc f A)`.

No complete positivity is needed: `Φ` is only evaluated on the commuting family of spectral
projections of `A`. The special cases are Kadison's inequality `Φ A ^ 2 ≤ Φ (A ^ 2)`, Choi's
inequality `(Φ A)⁻¹ ≤ Φ A⁻¹` and the power inequality `Φ (A ^ r) ≤ Φ A ^ r` for `0 ≤ r ≤ 1`.

## Main results

* `TauCeti.IsOperatorConvexOn.cfc_map_le_map_cfc`: the Choi–Davis–Jensen inequality.
* `TauCeti.IsOperatorConcaveOn.map_cfc_le_cfc_map`: its form for operator concave functions.
* `PositiveLinearMap.sq_map_le_map_sq`: Kadison's inequality `Φ A ^ 2 ≤ Φ (A ^ 2)` for Hermitian
  `A`.
* `PositiveLinearMap.inv_map_le_map_inv`: `(Φ A)⁻¹ ≤ Φ A⁻¹` for positive definite `A`.
* `PositiveLinearMap.map_rpow_le_rpow_map`: `Φ (A ^ r) ≤ Φ A ^ r` for positive semidefinite `A`
  and `r ∈ [0, 1]`.

## The argument

Write `A = ∑ i, λᵢ • Pᵢ` with the rank-one eigenprojections `Pᵢ` of `A`. The images `Qᵢ = Φ Pᵢ`
are positive semidefinite with `∑ i, Qᵢ = Φ 1 = 1`, so their square roots `Kᵢ` satisfy
`∑ i, Kᵢᴴ * Kᵢ = 1`, and `Φ (cfc g A) = ∑ i, g λᵢ • Qᵢ = ∑ i, Kᵢᴴ * (g λᵢ • 1) * Kᵢ` for every `g`.
At `g = id` and `g = f`, the claim is Jensen's operator inequality for the Kraus family `Kᵢ` and
the scalar matrices `λᵢ • 1`, `TauCeti.IsOperatorConvexOn.cfc_sum_conjTranspose_mul_mul_le`.

## References

* M.-D. Choi, *A Schwarz inequality for positive linear maps on C⋆-algebras*, Illinois J. Math.
  **18** (1974), 565–574.
* C. Davis, *A Schwarz inequality for convex operator functions*, Proc. Amer. Math. Soc. **8**
  (1957), 42–44.
* X. Zhan, *Matrix Inequalities*, Lecture Notes in Mathematics 1790, Springer (2002), Lemma 1.5,
  p. 6, Theorem 1.7 and Corollary 1.8, p. 7.
* R. V. Kadison, *A generalized Schwarz inequality and algebraic invariants for operator
  algebras*, Ann. of Math. **56** (1952), 494–503.
-/

public section

open Matrix Set
open scoped MatrixOrder ComplexOrder

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

namespace TauCeti

variable {f : ℝ → ℝ} {I : Set ℝ}

/-- **The Choi–Davis–Jensen inequality.** For a positive unital linear map `Φ` between complex
matrix algebras and a function `f` that is operator convex on `I`,
`cfc f (Φ A) ≤ Φ (cfc f A)` for every Hermitian `A` with spectrum in `I`. -/
theorem IsOperatorConvexOn.cfc_map_le_map_cfc (hf : IsOperatorConvexOn f I)
    (Φ : Matrix n n ℂ →ₚ[ℂ] Matrix m m ℂ) (hΦ : Φ 1 = 1) {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (hAI : spectrum ℝ A ⊆ I) :
    cfc f (Φ A) ≤ Φ (cfc f A) := by
  -- the rank-one eigenprojections `P i` of `A`, and the functional calculus as their combination
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let P : n → Matrix n n ℂ := fun i ↦ U * single i i 1 * star U
  have hcfc (g : ℝ → ℝ) : cfc g A = ∑ i, g (hA.eigenvalues i) • P i := by
    rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← sum_single_eq_diagonal,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, smul_single, RCLike.real_smul_eq_coe_smul (K := ℂ),
      smul_eq_mul, mul_one, Function.comp_apply, Function.comp_apply]
  have hP (i : n) : 0 ≤ P i := by
    refine star_right_conjugate_nonneg ?_ _
    rw [← diagonal_single]
    exact (PosSemidef.diagonal (Pi.single_nonneg.2 zero_le_one)).nonneg
  -- the Kraus family `K i`, the square roots of the images `Φ (P i)`
  let K : n → Matrix m m ℂ := fun i ↦ CFC.sqrt (Φ (P i))
  have hKK (i : n) : (K i)ᴴ * K i = Φ (P i) := by
    rw [(CFC.sqrt_nonneg (Φ (P i))).isSelfAdjoint.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ (Φ.map_nonneg (hP i))
  have hsum (g : ℝ → ℝ) :
      ∑ i, (K i)ᴴ * algebraMap ℝ (Matrix m m ℂ) (g (hA.eigenvalues i)) * K i = Φ (cfc g A) := by
    rw [hcfc, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hKK,
      Φ.map_smul_of_tower]
  have hK : ∑ i, (K i)ᴴ * K i = 1 := by
    simpa only [map_one, Matrix.mul_one, cfc_const_one ℝ A, hΦ] using hsum fun _ ↦ 1
  have H := hf.cfc_sum_conjTranspose_mul_mul_le
    (A := fun i ↦ algebraMap ℝ (Matrix m m ℂ) (hA.eigenvalues i))
    (fun i ↦ (IsSelfAdjoint.algebraMap _ (.all _)).isHermitian)
    (fun i ↦ (CFC.spectrum_algebraMap_subset _).trans
      (singleton_subset_iff.2 (hAI (hA.eigenvalues_mem_spectrum_real i)))) hK
  simp only [cfc_algebraMap] at H
  rwa [hsum fun x ↦ x, hsum, cfc_id' ℝ A] at H

/-- **The Choi–Davis–Jensen inequality for operator concave functions.** For a positive unital
linear map `Φ` between complex matrix algebras and a function `f` that is operator concave on `I`,
`Φ (cfc f A) ≤ cfc f (Φ A)` for every Hermitian `A` with spectrum in `I`. -/
theorem IsOperatorConcaveOn.map_cfc_le_cfc_map (hf : IsOperatorConcaveOn f I)
    (Φ : Matrix n n ℂ →ₚ[ℂ] Matrix m m ℂ) (hΦ : Φ 1 = 1) {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (hAI : spectrum ℝ A ⊆ I) :
    Φ (cfc f A) ≤ cfc f (Φ A) := by
  have H := (isOperatorConcaveOn_iff.1 hf).cfc_map_le_map_cfc Φ hΦ hA hAI
  rwa [cfc_neg, cfc_neg, map_neg, neg_le_neg_iff] at H

end TauCeti

namespace PositiveLinearMap

/-- **Kadison's inequality.** For a positive unital linear map `Φ` between complex matrix
algebras and a Hermitian matrix `A`, `Φ A ^ 2 ≤ Φ (A ^ 2)`. -/
theorem sq_map_le_map_sq (Φ : Matrix n n ℂ →ₚ[ℂ] Matrix m m ℂ) (hΦ : Φ 1 = 1)
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    Φ A ^ 2 ≤ Φ (A ^ 2) := by
  have hΦA : IsSelfAdjoint (Φ A) := hA.isSelfAdjoint.map' Φ
  have H := TauCeti.isOperatorConvexOn_sq_and_not_isMatrixMonotoneOn.1.cfc_map_le_map_cfc Φ hΦ
    hA (subset_univ _)
  rwa [cfc_pow_id _ _ hA.isSelfAdjoint, cfc_pow_id _ _ hΦA] at H

/-- For a positive unital linear map `Φ` between complex matrix algebras and a positive definite
matrix `A`, `(Φ A)⁻¹ ≤ Φ A⁻¹`. -/
theorem inv_map_le_map_inv (Φ : Matrix n n ℂ →ₚ[ℂ] Matrix m m ℂ) (hΦ : Φ 1 = 1)
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    (Φ A)⁻¹ ≤ Φ A⁻¹ := by
  -- `Φ A` is positive definite, since `c • 1 ≤ A` for some `c > 0` and `Φ` is unital
  have hΦA : IsStrictlyPositive (Φ A) := by
    rcases subsingleton_or_nontrivial (Matrix n n ℂ) with hn | hn
    · rw [Subsingleton.elim A 1, hΦ]
      exact isStrictlyPositive_one
    obtain ⟨c, hc, hcA⟩ := (CFC.exists_pos_algebraMap_le_iff A).2 fun _ hx ↦
      hA.isStrictlyPositive.spectrum_pos hx
    have hcΦ := OrderHomClass.mono Φ hcA
    rw [Algebra.algebraMap_eq_smul_one, Φ.map_smul_of_tower, hΦ,
      ← Algebra.algebraMap_eq_smul_one] at hcΦ
    open scoped Matrix.Norms.L2Operator in
    exact (isStrictlyPositive_algebraMap hc).of_le hcΦ
  have H := TauCeti.isOperatorConvexOn_inv_Ioi.cfc_map_le_map_cfc Φ hΦ hA.isHermitian
    fun _ hx ↦ hA.isStrictlyPositive.spectrum_pos hx
  -- on positive definite matrices the functional calculus of `t ↦ t⁻¹` is the inverse
  rwa [cfc_ringInverse_id A hA.isStrictlyPositive.isUnit hA.isHermitian.isSelfAdjoint,
    cfc_ringInverse_id _ hΦA.isUnit hΦA.isSelfAdjoint, ← nonsing_inv_eq_ringInverse,
    ← nonsing_inv_eq_ringInverse] at H

/-- For a positive unital linear map `Φ` between complex matrix algebras, a positive semidefinite
matrix `A` and `r ∈ [0, 1]`, `Φ (A ^ r) ≤ Φ A ^ r`. -/
theorem map_rpow_le_rpow_map (Φ : Matrix n n ℂ →ₚ[ℂ] Matrix m m ℂ) (hΦ : Φ 1 = 1)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    Φ (A ^ r) ≤ Φ A ^ r := by
  have hΦA : 0 ≤ Φ A := Φ.map_nonneg hA.nonneg
  have H := (TauCeti.isOperatorConcaveOn_rpow hr).map_cfc_le_cfc_map Φ hΦ hA.isHermitian
    fun _ hx ↦ spectrum_nonneg_of_nonneg hA.nonneg hx
  rwa [← CFC.rpow_eq_cfc_real hA.nonneg, ← CFC.rpow_eq_cfc_real hΦA] at H

end PositiveLinearMap

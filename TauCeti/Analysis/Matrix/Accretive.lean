/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.Module
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Normed.Algebra.Spectrum

/-!
# Strictly accretive complex matrices

A complex square matrix is strictly accretive if `A + Aᴴ` is positive definite. Such a matrix
is invertible and congruent to a diagonal matrix with entries in the open right half-plane, and
its eigenvalues lie in the open right half-plane
(`Matrix.IsStrictlyAccretive.re_pos_of_mem_spectrum`).
Conjugate transpose, principal submatrices, congruence by matrices with injective `mulVec`, and
inversion all preserve strict accretivity; for a finite index type, the strictly accretive matrices
form an open set in the matrix topology, a matrix is strictly accretive if and only if the real
spectrum of `A + Aᴴ` is strictly positive (`Matrix.isStrictlyAccretive_iff_spectrum_pos`), and any
matrix within distance less than `1` of the identity in the `ℓ²` operator norm
(`Matrix.isStrictlyAccretive_of_l2_opNorm_sub_one_lt`) or the Frobenius norm
(`Matrix.isStrictlyAccretive_of_frobenius_norm_sub_one_lt`) is strictly accretive.

## Main results

* `Matrix.IsStrictlyAccretive`: `A + Aᴴ` is positive definite.
* `Matrix.IsStrictlyAccretive.det_ne_zero` and
  `Matrix.IsStrictlyAccretive.exists_eq_conjTranspose_mul_diagonal_mul`: invertibility and
  congruence to a diagonal matrix in the open right half-plane.
* `Matrix.IsStrictlyAccretive.re_pos_of_mem_spectrum`: every eigenvalue has positive real part.
* `Matrix.isStrictlyAccretive_conjTranspose_iff`, `Matrix.IsStrictlyAccretive.submatrix`,
  `Matrix.IsStrictlyAccretive.conjTranspose_mul_mul_same`, and
  `Matrix.isStrictlyAccretive_inv_iff`: closure under adjoint, principal submatrices, congruence,
  and inversion.
* `Matrix.isStrictlyAccretive_iff_spectrum_pos`: characterization via positivity of
  `spectrum ℝ (A + Aᴴ)`.
* `Matrix.isStrictlyAccretive_of_l2_opNorm_sub_one_lt` and
  `Matrix.isStrictlyAccretive_of_frobenius_norm_sub_one_lt`: strict accretivity for matrices with
  `‖A - 1‖ < 1` in the `ℓ²` operator norm or Frobenius norm.
* `TauCeti.isOpen_setOfPred_isStrictlyAccretive`: openness of strictly accretive matrices.

## Provenance

The definition, invertibility and congruence arguments adapt the formalization in `grh-lean`,
`src/Lib/General/Analysis/GaussianIntegral.lean` (see
`TauCeti.Analysis.SpecialFunctions.Gaussian.Accretive.Basic` for provenance); the openness,
congruence, and inversion lemmas adapt `Matrix.IsAccretive.setOf_mem_nhds`,
`Matrix.IsAccretive.conjTranspose_mul_mul`, and `Matrix.IsAccretive.det_ne_zero_and_inv_mul` from
`grh/src/Lib/General/LinearAlgebra/PolarDecomposition.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/LinearAlgebra/PolarDecomposition.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC); and
`Matrix.isStrictlyAccretive_of_l2_opNorm_sub_one_lt` and
`Matrix.isStrictlyAccretive_of_frobenius_norm_sub_one_lt` adapt `isAccretive_of_norm_sub_one_lt`
from [MatricesNearIdentity.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/LinearAlgebra/MatricesNearIdentity.lean)
of `grh-lean` (commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026
Anthropic, PBC), proved via the general normed star-algebra spectral bound
`spectrum.pos_of_mem_add_star_of_norm_sub_one_lt`.
-/

public section

open Complex CStarAlgebra
open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {ι : Type*} {A : Matrix ι ι ℂ}

/-- A complex square matrix `A` is strictly accretive if `A + Aᴴ` is positive definite. -/
def IsStrictlyAccretive (A : Matrix ι ι ℂ) : Prop := (A + Aᴴ).PosDef

/-- Strict accretivity is equivalent to positive definiteness of `A + Aᴴ`. -/
theorem isStrictlyAccretive_iff_posDef : A.IsStrictlyAccretive ↔ (A + Aᴴ).PosDef := Iff.rfl

/-- Every positive definite complex matrix is strictly accretive. -/
theorem PosDef.isStrictlyAccretive (hA : A.PosDef) : A.IsStrictlyAccretive :=
  isStrictlyAccretive_iff_posDef.mpr (hA.add hA.conjTranspose)

/-- The quadratic form of `A + Aᴴ` is the quadratic form of `A` plus its conjugate, that is
`2 Re (v* A v)`. -/
private theorem star_dotProduct_add_conjTranspose_mulVec [Fintype ι] (A : Matrix ι ι ℂ)
    (v : ι → ℂ) : star v ⬝ᵥ (A + Aᴴ) *ᵥ v = star v ⬝ᵥ A *ᵥ v + star (star v ⬝ᵥ A *ᵥ v) := by
  rw [add_mulVec, dotProduct_add, mulVec_conjTranspose, dotProduct_star, ← dotProduct_mulVec,
    star_star]

/-- Every strictly accretive matrix has nonzero determinant. -/
theorem IsStrictlyAccretive.det_ne_zero [Fintype ι] [DecidableEq ι] (hA : A.IsStrictlyAccretive) :
    A.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := A)).mpr hdet
  have hpos : 0 < star v ⬝ᵥ (A + Aᴴ) *ᵥ v :=
    (isStrictlyAccretive_iff_posDef.mp hA).dotProduct_mulVec_pos hv_ne
  have hzero : star v ⬝ᵥ (A + Aᴴ) *ᵥ v = 0 := by
    rw [star_dotProduct_add_conjTranspose_mulVec, hv, dotProduct_zero, star_zero, add_zero]
  exact hpos.ne' hzero

/-- A strictly accretive matrix `A` is congruent to a diagonal matrix whose entries have strictly
positive real part. -/
theorem IsStrictlyAccretive.exists_eq_conjTranspose_mul_diagonal_mul [Fintype ι] [DecidableEq ι]
    (hA : A.IsStrictlyAccretive) :
    ∃ (p : GL ι ℂ) (d : ι → ℂ),
      A = (p : Matrix ι ι ℂ)ᴴ * diagonal d * (p : Matrix ι ι ℂ) ∧ ∀ i : ι, 0 < (d i).re := by
  obtain ⟨b, hb_unit, hb : A + Aᴴ = star b * b⟩ :=
    isStrictlyPositive_iff_eq_star_mul_self.mp
      (isStrictlyAccretive_iff_posDef.mp hA).isStrictlyPositive
  lift b to GL ι ℂ using hb_unit with B
  set H : Matrix ι ι ℂ := star (B : Matrix ι ι ℂ)⁻¹ * imaginaryPart A * (B : Matrix ι ι ℂ)⁻¹
  have hH : H.IsHermitian := ((imaginaryPart A).prop.conjugate' B⁻¹).isHermitian
  set U : Matrix ι ι ℂ := ↑hH.eigenvectorUnitary
  have h_spectral : U * diagonal (ofReal ∘ hH.eigenvalues) * star U = H := by
    simpa using hH.spectral_theorem.symm
  let d : ι → ℂ := fun i ↦ I * hH.eigenvalues i + 2⁻¹
  have hd : diagonal d = I • diagonal (ofReal ∘ hH.eigenvalues) + (2⁻¹ : ℂ) • 1 := by
    simp [smul_one_eq_diagonal, ← diagonal_smul, d]
  refine ⟨Unitary.toUnits hH.eigenvectorUnitary⁻¹ * B, d, ?_, by simp [d]⟩
  calc
    A = I • (imaginaryPart A : Matrix ι ι ℂ) + (2⁻¹ : ℂ) • (A + Aᴴ) := by
      rw [imaginaryPart_apply_coe, smul_smul, mul_neg, I_mul_I, neg_neg, star_eq_conjTranspose]
      module
    _ = star (B : Matrix ι ι ℂ) * (I • H + (2⁻¹ : ℂ) • 1) * B := by
      simp [mul_add, add_mul, hb, H, ← mul_assoc, ← star_mul]
    _ = star (B : Matrix ι ι ℂ) * (U * diagonal d * star U) * B := by
      simp [hd, mul_add, add_mul, h_spectral, U]
    _ = _ := by simp [U, star_eq_conjTranspose, mul_assoc]

/-- Every eigenvalue of a strictly accretive matrix has strictly positive real part: an
eigenvector `v` with eigenvalue `μ` gives `v* (A + Aᴴ) v = 2 Re μ ‖v‖ ^ 2`. -/
theorem IsStrictlyAccretive.re_pos_of_mem_spectrum [Fintype ι] [DecidableEq ι]
    (hA : A.IsStrictlyAccretive) {μ : ℂ} (hμ : μ ∈ spectrum ℂ A) : 0 < μ.re := by
  rw [← spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hAv : A *ᵥ v = μ • v := by simpa using hv.apply_eq_smul
  have hpos : 0 < star v ⬝ᵥ (A + Aᴴ) *ᵥ v :=
    (isStrictlyAccretive_iff_posDef.mp hA).dotProduct_mulVec_pos hv.2
  rw [star_dotProduct_add_conjTranspose_mulVec, hAv, dotProduct_smul, smul_eq_mul] at hpos
  obtain ⟨hs_re, hs_im⟩ := Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv.2)
  have hre := (Complex.pos_iff.mp hpos).1
  rw [star_def, add_re, conj_re, mul_re, ← hs_im] at hre
  nlinarith

/-- The conjugate transpose of a strictly accretive matrix is strictly accretive. -/
theorem IsStrictlyAccretive.conjTranspose (hA : A.IsStrictlyAccretive) :
    Aᴴ.IsStrictlyAccretive := by
  simpa [isStrictlyAccretive_iff_posDef, add_comm] using hA

/-- A matrix is strictly accretive if and only if its conjugate transpose is strictly accretive. -/
@[simp]
theorem isStrictlyAccretive_conjTranspose_iff :
    Aᴴ.IsStrictlyAccretive ↔ A.IsStrictlyAccretive :=
  ⟨fun h ↦ by simpa only [conjTranspose_conjTranspose] using h.conjTranspose,
    IsStrictlyAccretive.conjTranspose⟩

/-- Any principal submatrix of a strictly accretive matrix along an injective index map is strictly
accretive. -/
theorem IsStrictlyAccretive.submatrix {κ : Type*} (hA : A.IsStrictlyAccretive) {e : κ → ι}
    (he : Function.Injective e) : (A.submatrix e e).IsStrictlyAccretive := by
  simpa [isStrictlyAccretive_iff_posDef, submatrix_add, conjTranspose_submatrix] using
    (isStrictlyAccretive_iff_posDef.mp hA).submatrix he

/-- Congruence by a matrix with injective `mulVec` preserves strict accretivity: if `A` is strictly
accretive and `k.mulVec` is injective, then `kᴴ * A * k` is strictly accretive. -/
theorem IsStrictlyAccretive.conjTranspose_mul_mul_same [Fintype ι] {κ : Type*} [Fintype κ]
    (hA : A.IsStrictlyAccretive) {k : Matrix ι κ ℂ} (hk : Function.Injective k.mulVec) :
    (kᴴ * A * k).IsStrictlyAccretive := by
  simpa [isStrictlyAccretive_iff_posDef, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul] using
    (isStrictlyAccretive_iff_posDef.mp hA).conjTranspose_mul_mul_same hk

/-- The inverse of a strictly accretive matrix is strictly accretive. -/
theorem IsStrictlyAccretive.inv [Fintype ι] [DecidableEq ι] (hA : A.IsStrictlyAccretive) :
    A⁻¹.IsStrictlyAccretive := by
  have hdet : A.det ≠ 0 := hA.det_ne_zero
  have hinv_det : A⁻¹.det ≠ 0 :=
    isUnit_iff_ne_zero.mp (A.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hdet))
  have h : A⁻¹ᴴ.IsStrictlyAccretive := by
    have hmul : A⁻¹ᴴ * A * A⁻¹ = A⁻¹ᴴ :=
      Matrix.mul_nonsing_inv_cancel_right A A⁻¹ᴴ (isUnit_iff_ne_zero.mpr hdet)
    rw [← hmul]
    exact hA.conjTranspose_mul_mul_same (mulVec_injective_of_det_ne_zero hinv_det)
  exact isStrictlyAccretive_conjTranspose_iff.mp h

/-- A matrix is strictly accretive if and only if its inverse is strictly accretive. -/
@[simp]
theorem isStrictlyAccretive_inv_iff [Fintype ι] [DecidableEq ι] :
    A⁻¹.IsStrictlyAccretive ↔ A.IsStrictlyAccretive := by
  refine ⟨fun h ↦ ?_, IsStrictlyAccretive.inv⟩
  have hdet : A.det ≠ 0 := by
    intro h0
    have := h.det_ne_zero
    simp [det_nonsing_inv, h0] at this
  simpa only [nonsing_inv_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)] using h.inv

/-- A complex square matrix `A` is strictly accretive if and only if the real spectrum of
`A + Aᴴ` is strictly positive. -/
theorem isStrictlyAccretive_iff_spectrum_pos [Fintype ι] [DecidableEq ι] :
    A.IsStrictlyAccretive ↔ ∀ t ∈ spectrum ℝ (A + Aᴴ), 0 < t := by
  have hH := isHermitian_add_transpose_self A
  rw [isStrictlyAccretive_iff_posDef, hH.posDef_iff_eigenvalues_pos,
    hH.spectrum_real_eq_range_eigenvalues, Set.forall_mem_range]

open scoped Matrix.Norms.L2Operator in
/-- Any complex square matrix at `ℓ²` operator-norm distance less than `1` from the identity is
strictly accretive. -/
theorem isStrictlyAccretive_of_l2_opNorm_sub_one_lt [Fintype ι] [DecidableEq ι]
    (hA : ‖A - 1‖ < 1) : A.IsStrictlyAccretive :=
  isStrictlyAccretive_iff_spectrum_pos.2 fun _ ht ↦
    spectrum.pos_of_mem_add_star_of_norm_sub_one_lt hA (by rwa [star_eq_conjTranspose])

open scoped Matrix.Norms.Frobenius in
/-- Any complex square matrix at Frobenius-norm distance less than `1` from the identity is
strictly accretive. -/
theorem isStrictlyAccretive_of_frobenius_norm_sub_one_lt [Fintype ι] [DecidableEq ι]
    (hA : ‖A - 1‖ < 1) : A.IsStrictlyAccretive :=
  isStrictlyAccretive_iff_spectrum_pos.2 fun _ ht ↦
    spectrum.pos_of_mem_add_star_of_norm_sub_one_lt hA (by rwa [star_eq_conjTranspose])

end Matrix

namespace TauCeti

open scoped Matrix

/-- For a finite index type `ι`, the set of strictly accretive `ι × ι` complex matrices is open. -/
theorem isOpen_setOfPred_isStrictlyAccretive {ι : Type*} [Finite ι] :
    IsOpen {M : Matrix ι ι ℂ | M.IsStrictlyAccretive} := by
  let f : Matrix ι ι ℂ → selfAdjoint (Matrix ι ι ℂ) :=
    fun M ↦ ⟨M + Mᴴ, by
      rw [← Matrix.star_eq_conjTranspose]
      exact IsSelfAdjoint.add_star_self M⟩
  have hcont : Continuous f :=
    (continuous_id.add continuous_id.matrix_conjTranspose).subtype_mk _
  have hset : {M : Matrix ι ι ℂ | M.IsStrictlyAccretive} =
      f ⁻¹' {A : selfAdjoint (Matrix ι ι ℂ) | (A : Matrix ι ι ℂ).PosDef} := by
    ext M
    exact Matrix.isStrictlyAccretive_iff_posDef
  rw [hset]
  exact Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage hcont

end TauCeti

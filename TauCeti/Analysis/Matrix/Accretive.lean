/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.Module
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Normed.Algebra.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Lyapunov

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
Strict accretivity of `k⁻¹ * A` is equivalent to that of `A⁻¹ * k`, and the products of principal
minors `Matrix.principalMinorProd A w` of a strictly accretive matrix are nonzero. The strictly
accretive matrices form a convex set, and so do the `k` with `k⁻¹ * A` strictly accretive.

## Main results

* `Matrix.IsStrictlyAccretive`: `A + Aᴴ` is positive definite.
* `Matrix.IsStrictlyAccretive.det_ne_zero` and
  `Matrix.IsStrictlyAccretive.exists_eq_conjTranspose_mul_diagonal_mul`: invertibility and
  congruence to a diagonal matrix in the open right half-plane.
* `Matrix.IsStrictlyAccretive.re_pos_of_mem_spectrum`: every eigenvalue has positive real part.
* `Matrix.isStrictlyAccretive_conjTranspose_iff`, `Matrix.IsStrictlyAccretive.submatrix`,
  `Matrix.IsStrictlyAccretive.conjTranspose_mul_mul_same`,
  `Matrix.IsStrictlyAccretive.conjTranspose_mul_mul_of_isUnit`, and
  `Matrix.isStrictlyAccretive_inv_iff`: closure under adjoint, principal submatrices, congruence
  (by a matrix with injective `mulVec`, in particular an invertible one), and inversion.
* `Matrix.isStrictlyAccretive_iff_spectrum_pos`: characterization via positivity of
  `spectrum ℝ (A + Aᴴ)`.
* `Matrix.isStrictlyAccretive_of_l2_opNorm_sub_one_lt` and
  `Matrix.isStrictlyAccretive_of_frobenius_norm_sub_one_lt`: strict accretivity for matrices with
  `‖A - 1‖ < 1` in the `ℓ²` operator norm or Frobenius norm.
* `Matrix.isStrictlyAccretive_inv_mul_comm`: `k⁻¹ * A` is strictly accretive if and only if
  `A⁻¹ * k` is; then `k` is invertible (`Matrix.IsStrictlyAccretive.det_ne_zero_of_inv_mul`).
* `Matrix.convex_setOf_isStrictlyAccretive` and `Matrix.convex_setOf_isStrictlyAccretive_inv_mul`:
  the strictly accretive matrices, and the `k` with `k⁻¹ * A` strictly accretive for a fixed `A`,
  form convex sets over `ℝ`.
* `Matrix.IsStrictlyAccretive.principalMinorProd_ne_zero`: nonvanishing of the products of
  principal minors.
* `TauCeti.isOpen_setOfPred_isStrictlyAccretive`, `Matrix.IsStrictlyAccretive.eventually_nhds`,
  and `Matrix.IsStrictlyAccretive.eventually_nhds_mul_left`: openness of strictly accretive
  matrices.

## Provenance

The definition, invertibility and congruence arguments adapt the formalization in `grh-lean`,
`src/Lib/General/Analysis/GaussianIntegral.lean` (see
`TauCeti.Analysis.SpecialFunctions.Gaussian.Accretive.Basic` for provenance); the openness
(including `Matrix.IsStrictlyAccretive.eventually_nhds`), congruence, and inversion (including
`Matrix.isStrictlyAccretive_inv_mul_comm` and `Matrix.IsStrictlyAccretive.det_ne_zero_of_inv_mul`)
lemmas adapt `Matrix.IsAccretive.setOf_mem_nhds`,
`Matrix.IsAccretive.conjTranspose_mul_mul`, and `Matrix.IsAccretive.det_ne_zero_and_inv_mul`, and
`Matrix.IsStrictlyAccretive.principalMinorProd_ne_zero` adapts
`Matrix.IsAccretive.weightMinors_ne_zero`, from
`grh/src/Lib/General/LinearAlgebra/PolarDecomposition.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/LinearAlgebra/PolarDecomposition.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC);
`Matrix.IsStrictlyAccretive.eventually_nhds_mul_left` adapts `New.eventually_isAccretive_inv_mul`
from `grh/src/Lib/DiscreteSeries/FlenstedJensen/CasimirEigenfunction.lean` of the same
repository; and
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

/-- The strictly accretive matrices form a convex set over `ℝ`. -/
theorem convex_setOf_isStrictlyAccretive : Convex ℝ {A : Matrix ι ι ℂ | A.IsStrictlyAccretive} :=
  (TauCeti.convex_setOfPred_posDef (𝕜 := ℝ) (R := ℂ) (n := ι)).is_linear_preimage
    (f := fun A : Matrix ι ι ℂ ↦ A + Aᴴ)
    ⟨fun A B ↦ by simp only [conjTranspose_add]; abel,
      fun c A ↦ by simp only [conjTranspose_smul, star_trivial, smul_add]⟩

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
  obtain ⟨v, hv, hAv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hpos : 0 < star v ⬝ᵥ (A + Aᴴ) *ᵥ v :=
    (isStrictlyAccretive_iff_posDef.mp hA).dotProduct_mulVec_pos hv
  have he : (star v ⬝ᵥ (A + Aᴴ) *ᵥ v).re = 2 * μ.re * (star v ⬝ᵥ v).re := by
    simpa only [Matrix.mul_one, Matrix.one_mul, one_mulVec, add_comm Aᴴ A,
      RCLike.re_eq_complex_re] using re_star_dotProduct_lyapunov_mulVec (1 : Matrix ι ι ℂ) hAv
  have hre := (Complex.pos_iff.mp hpos).1
  rw [he] at hre
  have hvpos := (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv)).1
  exact pos_of_mul_pos_right (pos_of_mul_pos_left hre hvpos.le) zero_le_two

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

/-- Congruence by an invertible matrix preserves strict accretivity: if `A` is strictly accretive
and `u` is a unit, then `uᴴ * A * u` is strictly accretive. -/
theorem IsStrictlyAccretive.conjTranspose_mul_mul_of_isUnit [Fintype ι] [DecidableEq ι]
    (hA : A.IsStrictlyAccretive) {u : Matrix ι ι ℂ} (hu : IsUnit u) :
    (uᴴ * A * u).IsStrictlyAccretive :=
  hA.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hu)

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

/-- If `k⁻¹ * A` is strictly accretive, then `k` has nonzero determinant. -/
theorem IsStrictlyAccretive.det_ne_zero_of_inv_mul [Fintype ι] [DecidableEq ι] {k : Matrix ι ι ℂ}
    (h : (k⁻¹ * A).IsStrictlyAccretive) : k.det ≠ 0 :=
  fun hk ↦ h.det_ne_zero (by simp [det_nonsing_inv, hk])

/-- `k⁻¹ * A` is strictly accretive if and only if `A⁻¹ * k` is: when either holds, `k` and `A`
are invertible and the two products are inverse to each other. -/
theorem isStrictlyAccretive_inv_mul_comm [Fintype ι] [DecidableEq ι] {k : Matrix ι ι ℂ} :
    (k⁻¹ * A).IsStrictlyAccretive ↔ (A⁻¹ * k).IsStrictlyAccretive := by
  suffices h : ∀ k z : Matrix ι ι ℂ,
      (k⁻¹ * z).IsStrictlyAccretive → (z⁻¹ * k).IsStrictlyAccretive from ⟨h k A, h A k⟩
  intro k z hkz
  have hk : IsUnit k.det := hkz.det_ne_zero_of_inv_mul.isUnit
  simpa only [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv k hk] using hkz.inv

/-- For every matrix `A`, the matrices `k` with `k⁻¹ * A` strictly accretive form a convex set over
`ℝ`, since the condition says that `A⁻¹ * k` is strictly accretive. -/
theorem convex_setOf_isStrictlyAccretive_inv_mul [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    Convex ℝ {k : Matrix ι ι ℂ | (k⁻¹ * A).IsStrictlyAccretive} := by
  have h : {k : Matrix ι ι ℂ | (k⁻¹ * A).IsStrictlyAccretive} =
      LinearMap.mulLeft ℝ A⁻¹ ⁻¹' {B | B.IsStrictlyAccretive} := by
    ext k
    simpa only [Set.mem_ofPred_eq, Set.mem_preimage, LinearMap.mulLeft_apply] using
      isStrictlyAccretive_inv_mul_comm (A := A) (k := k)
  rw [h]
  exact convex_setOf_isStrictlyAccretive.linear_preimage _

/-- The products of principal minors `Matrix.principalMinorProd A w` of a strictly accretive
matrix `A` are nonzero, since every principal submatrix of `A` is strictly accretive. -/
theorem IsStrictlyAccretive.principalMinorProd_ne_zero [Fintype ι] [DecidableEq ι]
    (hA : A.IsStrictlyAccretive) (w : ι → ℤ) : A.principalMinorProd w ≠ 0 := by
  rw [principalMinorProd_def]
  refine Finset.prod_ne_zero_iff.mpr fun t _ ↦ div_ne_zero ?_ ?_
  · rw [principalMinor_def]
    exact (hA.submatrix Subtype.val_injective).det_ne_zero
  · split_ifs
    exacts [hA.det_ne_zero, one_ne_zero]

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

namespace Matrix

open Filter Topology

variable {ι : Type*} {A : Matrix ι ι ℂ}

/-- Every matrix close enough to a strictly accretive matrix is strictly accretive. -/
protected theorem IsStrictlyAccretive.eventually_nhds [Finite ι] (hA : A.IsStrictlyAccretive) :
    ∀ᶠ B in 𝓝 A, B.IsStrictlyAccretive :=
  TauCeti.isOpen_setOfPred_isStrictlyAccretive.eventually_mem hA

/-- If `b * g` is strictly accretive, then so is `b * x` for every `x` close enough to `g`. The
factors `b` and `g` may be rectangular; only their product is square. -/
theorem IsStrictlyAccretive.eventually_nhds_mul_left [Finite ι] {κ : Type*} [Fintype κ]
    {b : Matrix ι κ ℂ} {g : Matrix κ ι ℂ} (h : (b * g).IsStrictlyAccretive) :
    ∀ᶠ x in 𝓝 g, (b * x).IsStrictlyAccretive :=
  ((continuous_const.matrix_mul continuous_id).tendsto g).eventually h.eventually_nhds

end Matrix

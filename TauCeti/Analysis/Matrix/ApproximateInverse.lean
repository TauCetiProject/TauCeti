/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.FiniteDimensional

/-!
# Approximate inverses and verified error bounds for linear systems

An *approximate inverse* `R` of a matrix or operator `A` is one whose defect `I - R A` is small.
The tests below turn a computable smallness condition on the defect into a proof that `A` and
`R` are invertible, and bound the error of an approximate solution `x` of `A y = b` by its
preconditioned residual `R (b - A x)`.

* **Spectral test.** If the spectral radius of `I - R A` is less than `1`, then `A` and `R` are
  nonsingular: otherwise `R A` is singular and `1` is an eigenvalue of `I - R A`.
* **Residual bound.** If `‖I - R A‖ < 1` in an operator norm, then every solution `y` of
  `A y = b` satisfies `‖y - x‖ ≤ ‖R (b - A x)‖ / (1 - ‖I - R A‖)`. On a finite-dimensional space
  `A` and `R` are then invertible, so the bound applies to `y = A⁻¹ b`. Finite dimension is
  needed: on `ℓ²` the right shift `A` and the left shift `R` satisfy `R A = I` while `A` is not
  invertible.

The residual bound is proved for continuous linear maps with their operator norm and for matrices
with the `∞`-operator norm (the largest absolute row sum, `Matrix.Norms.Operator`), in which it
gives componentwise error bars.

## Main results

* `ContinuousLinearMap.norm_sub_le_of_norm_one_sub_comp_lt_one`,
  `Matrix.norm_sub_le_of_norm_one_sub_mul_lt_one`: the residual bound for any solution, with no
  invertibility or completeness assumption.
* `Matrix.det_ne_zero_of_spectralRadius_lt_one`: the spectral test.
* `ContinuousLinearMap.isUnit_and_norm_inverse_sub_le`: the residual bound in an operator norm on
  a finite-dimensional normed space, with the invertibility of `A` and `R`.
* `Matrix.det_ne_zero_and_norm_inv_mulVec_sub_le`: the same for matrices in the `∞`-norm.

## References

* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica **19** (2010), 287–449, Theorem 1.1, pp. 299–300, and Theorem 10.2, p. 339.
* The residual bound for continuous linear maps is adapted from
  `norm_sub_le_of_norm_one_sub_comp_lt_one` in `NASC/VerifiedComputation/Enclosures.lean` of
  https://github.com/bjbraams/lean-NASC.
-/

public section

open scoped Matrix

namespace ContinuousLinearMap

/-- **Residual bound for an approximate inverse.** If `R ∘ A` differs from the identity by an
operator of norm less than `1`, then every solution `y` of `A y = b` lies within
`‖R (b - A x)‖ / (1 - ‖1 - R ∘ A‖)` of any `x`. No completeness or invertibility is needed. -/
theorem norm_sub_le_of_norm_one_sub_comp_lt_one {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (A : E →L[𝕜] F) (R : F →L[𝕜] E) {b : F} {x y : E} (hy : A y = b)
    (h : ‖(1 : E →L[𝕜] E) - R ∘L A‖ < 1) :
    ‖y - x‖ ≤ ‖R (b - A x)‖ / (1 - ‖(1 : E →L[𝕜] E) - R ∘L A‖) := by
  have hsplit : y - x = R (b - A x) + ((1 : E →L[𝕜] E) - R ∘L A) (y - x) := by
    rw [← hy, ← map_sub, sub_apply, comp_apply, one_apply_eq_self, add_sub_cancel]
  have hbound := ((1 : E →L[𝕜] E) - R ∘L A).le_opNorm (y - x)
  have htri := norm_add_le (R (b - A x)) (((1 : E →L[𝕜] E) - R ∘L A) (y - x))
  rw [← hsplit] at htri
  rw [le_div_iff₀ (sub_pos.mpr h)]
  nlinarith only [htri, hbound]

/-- **Residual bound in an induced norm.** Let `A` and `R` be continuous linear maps on a
finite-dimensional normed space with `‖1 - R A‖ < 1`. Then `A` and `R` are invertible, and for
all `b` and `x`, `‖A⁻¹ b - x‖ ≤ ‖R (b - A x)‖ / (1 - ‖1 - R A‖)`. -/
theorem isUnit_and_norm_inverse_sub_le {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] (A R : E →L[𝕜] E)
    (h : ‖1 - R * A‖ < 1) :
    IsUnit A ∧ IsUnit R ∧
      ∀ b x : E, ‖Ring.inverse A b - x‖ ≤ ‖R (b - A x)‖ / (1 - ‖1 - R * A‖) := by
  -- `R A` is injective: the residual bound for `R A` with the approximate inverse `1`.
  have hinj (v : E) (hv : (R * A) v = 0) : v = 0 := by
    have hv' := norm_sub_le_of_norm_one_sub_comp_lt_one (R * A) 1 (x := 0) hv
      (by rwa [one_def, id_comp, ← one_def])
    simpa only [sub_zero, map_zero, norm_zero, zero_div, norm_le_zero_iff] using hv'
  have hRA : IsUnit (R * A) := isUnit_of_isUnit_toLinearMap_of_finiteDimensional
    ((LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot'.2 hinj))
  -- The continuous endomorphisms form a finite-dimensional, hence Dedekind-finite, algebra.
  have := IsArtinianRing.of_finite 𝕜 (E →L[𝕜] E)
  have hA := isUnit_of_mul_isUnit_right hRA
  refine ⟨hA, isUnit_of_mul_isUnit_left hRA, fun b x ↦ ?_⟩
  refine norm_sub_le_of_norm_one_sub_comp_lt_one A R ?_ h
  rw [← comp_apply, ← mul_def, Ring.mul_inverse_cancel A hA, one_apply_eq_self]

end ContinuousLinearMap

namespace Matrix

/-- **Spectral test.** Let `A`, `R` be square matrices over a commutative ring `K`, and let the
spectral radius of `I - R A`, mapped into a normed field `𝕜`, be less than `1` (for instance
`K = ℝ`, `𝕜 = ℂ`). Then `A` and `R` are nonsingular. -/
theorem det_ne_zero_of_spectralRadius_lt_one {K 𝕜 n : Type*} [CommRing K] [NormedField 𝕜]
    [Algebra K 𝕜] [Fintype n] [DecidableEq n] (A R : Matrix n n K)
    (h : spectralRadius 𝕜 ((1 - R * A).map (algebraMap K 𝕜)) < 1) :
    A.det ≠ 0 ∧ R.det ≠ 0 := by
  -- `1` is not in the spectrum of `I - R A`, so `R A` is invertible after the change of scalars.
  have h1 : (1 : 𝕜) ∈ resolventSet 𝕜 ((1 - R * A).map (algebraMap K 𝕜)) :=
    spectrum.mem_resolventSet_of_spectralRadius_lt (by rwa [eNorm_one])
  rw [spectrum.mem_resolventSet_iff, map_one, ← RingHom.mapMatrix_apply, map_sub, map_one,
    sub_sub_cancel, isUnit_iff_isUnit_det, ← RingHom.map_det, det_mul] at h1
  have hdet : R.det * A.det ≠ 0 := fun h0 ↦ by simp [h0] at h1
  exact ⟨right_ne_zero_of_mul hdet, left_ne_zero_of_mul hdet⟩

open scoped Matrix.Norms.Operator

/-- **Residual bound for an approximate inverse, matrix form.** In the `∞`-operator norm, if
`‖1 - R A‖ < 1`, then every solution `y` of `A y = b` lies within
`‖R (b - A x)‖ / (1 - ‖1 - R A‖)` of any `x`. -/
theorem norm_sub_le_of_norm_one_sub_mul_lt_one {α m n : Type*} [SeminormedRing α] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n α) (R : Matrix n m α) {b : m → α}
    {x y : n → α} (hy : A *ᵥ y = b) (h : ‖1 - R * A‖ < 1) :
    ‖y - x‖ ≤ ‖R *ᵥ (b - A *ᵥ x)‖ / (1 - ‖1 - R * A‖) := by
  have hsplit : y - x = R *ᵥ (b - A *ᵥ x) + (1 - R * A) *ᵥ (y - x) := by
    rw [← hy, ← mulVec_sub, sub_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_sub, mulVec_sub]
    abel
  have hbound := linfty_opNorm_mulVec (1 - R * A) (y - x)
  have htri := norm_add_le (R *ᵥ (b - A *ᵥ x)) ((1 - R * A) *ᵥ (y - x))
  rw [← hsplit] at htri
  rw [le_div_iff₀ (sub_pos.mpr h)]
  nlinarith only [htri, hbound]

/-- **Residual bound in the `∞`-norm.** Let `A`, `R` be square matrices over a normed field with
`‖1 - R A‖ < 1` in the `∞`-operator norm (largest absolute row sum). Then `A` and `R` are
nonsingular, and `‖A⁻¹ b - x‖ ≤ ‖R (b - A x)‖ / (1 - ‖1 - R A‖)` in the sup norm. -/
theorem det_ne_zero_and_norm_inv_mulVec_sub_le {𝕜 n : Type*} [NormedField 𝕜] [Fintype n]
    [DecidableEq n] (A R : Matrix n n 𝕜) (h : ‖1 - R * A‖ < 1) (b x : n → 𝕜) :
    A.det ≠ 0 ∧ R.det ≠ 0 ∧ ‖A⁻¹ *ᵥ b - x‖ ≤ ‖R *ᵥ (b - A *ᵥ x)‖ / (1 - ‖1 - R * A‖) := by
  -- `R A` is injective: the residual bound for `R A` with the approximate inverse `1`.
  have hinj : Function.Injective ((R * A) *ᵥ ·) := by
    refine (injective_iff_map_eq_zero (mulVecLin (R * A))).2 fun v hv ↦ ?_
    have hv' := norm_sub_le_of_norm_one_sub_mul_lt_one (R * A) 1 (x := 0) hv
      (by rwa [one_mul])
    simpa only [sub_zero, mulVec_zero, norm_zero, zero_div, norm_le_zero_iff] using hv'
  have hdet : R.det * A.det ≠ 0 := by
    rw [← det_mul]
    exact ((isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 hinj)).ne_zero
  have hA := right_ne_zero_of_mul hdet
  refine ⟨hA, left_ne_zero_of_mul hdet, norm_sub_le_of_norm_one_sub_mul_lt_one A R ?_ h⟩
  rw [mulVec_mulVec, mul_nonsing_inv A (isUnit_iff_ne_zero.2 hA), one_mulVec]

end Matrix

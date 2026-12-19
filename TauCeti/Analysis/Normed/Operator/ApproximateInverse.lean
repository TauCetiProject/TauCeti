/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.FiniteDimensional
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Approximate inverses and residual bounds for continuous linear maps

An *approximate inverse* `R` of an operator `A` has a small defect `1 - R ∘L A`.
If `‖1 - R ∘L A‖ < 1`, every solution `y` of `A y = b` satisfies
`‖y - x‖ ≤ ‖R (b - A x)‖ / (1 - ‖1 - R ∘L A‖)` for any approximate solution `x`.
No completeness or invertibility is needed for this residual bound.

The same norm bound implies invertibility of `A` if `R` is a continuous linear equivalence
and geometric series of endomorphisms of norm less than one converge on the domain.

On a finite-dimensional normed space, the norm condition also makes `A` and `R` invertible,
so the bound applies to `y = A⁻¹ b`. For arbitrary `R`, finite dimension matters. On `ℓ²` the
right shift `A` and the left shift `R` satisfy `R A = I` while `A` is not invertible.

Applied to a vector `x`, the defect is controlled by a bound on `A x` alone:
`‖x - R (A x)‖ ≤ (1 + C b) ‖x‖` when `‖R‖ ≤ C` and `‖A x‖ ≤ b ‖x‖`. Gluing theorems use this
for the component `ξ - Q (D ξ)` of `ξ` along the kernel of `D`, with `Q` a right inverse of `D`.

## Main results

* `ContinuousLinearMap.norm_sub_le_of_norm_one_sub_comp_lt_one`: the residual bound for any
  solution, between seminormed spaces.
* `ContinuousLinearMap.norm_sub_apply_le_of_opNorm_le_of_norm_le`: the bound on the defect at a
  vector.
* `ContinuousLinearMap.isInvertible_of_norm_symm_comp_sub_id_lt_one` gives invertibility
  when the approximate inverse is an equivalence and the Neumann series converges.
* `ContinuousLinearMap.isUnit_and_norm_inverse_sub_le`: invertibility and the residual bound
  on a finite-dimensional normed space.

The matrix forms are in `TauCeti.Analysis.Matrix.ApproximateInverse`.

## References

* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica **19** (2010), 287–449, Theorem 10.2, p. 339.
* The residual bound is adapted from `NASC.norm_sub_le_of_norm_one_sub_comp_lt_one` in
  `NASC/VerifiedComputation.lean` of https://github.com/bjbraams/lean-NASC at commit
  `92a6dbabd2a62bc8ba107c8959ee0b90a54f70e0`.
-/

public section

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
    subst b
    simp only [map_sub, sub_apply, comp_apply, one_apply_eq_self]
    abel
  have hbound := ((1 : E →L[𝕜] E) - R ∘L A).le_opNorm (y - x)
  have htri := norm_add_le (R (b - A x)) (((1 : E →L[𝕜] E) - R ∘L A) (y - x))
  rw [← hsplit] at htri
  rw [le_div_iff₀ (sub_pos.mpr h)]
  nlinarith only [htri, hbound]

/-- **The defect at a vector.** If `‖R‖ ≤ C` and `‖y‖ ≤ b ‖x‖`, then
`‖x - R y‖ ≤ (1 + C b) ‖x‖`. For `y = A x` this bounds `(1 - R ∘ A) x` through a bound on `A x`
alone; for a right inverse `R` of `A`, `x - R (A x)` is the component of `x` along the kernel of
`A`. -/
theorem norm_sub_apply_le_of_opNorm_le_of_norm_le {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (R : F →L[𝕜] E) {b C : ℝ} (hR : ‖R‖ ≤ C) {x : E} {y : F} (hy : ‖y‖ ≤ b * ‖x‖) :
    ‖x - R y‖ ≤ (1 + C * b) * ‖x‖ := by
  calc _ ≤ ‖x‖ + C * (b * ‖x‖) :=
        (norm_sub_le _ _).trans (add_le_add_right (R.le_of_opNorm_le_of_le hR hy) _)
    _ = (1 + C * b) * ‖x‖ := by ring

/-- Suppose geometric series of endomorphisms of norm less than one converge on `E`.
If `A` is a continuous linear equivalence and `A⁻¹ ∘ T` differs from the identity by an
operator of norm less than one, then `T` is invertible. The codomain needs no norm. -/
theorem isInvertible_of_norm_symm_comp_sub_id_lt_one {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [HasSummableGeomSeries (E →L[𝕜] E)]
    [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F] {A : E ≃L[𝕜] F} {T : E →L[𝕜] F}
    (h : ‖(A.symm : F →L[𝕜] E) ∘L T - .id 𝕜 E‖ < 1) : T.IsInvertible := by
  rw [← isInvertible_equiv_comp (e := A.symm), isInvertible_iff_isUnit]
  rw [← ContinuousLinearMap.one_def, norm_sub_rev] at h
  simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one h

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
      (by simpa only [← mul_def, one_mul] using h)
    simpa only [sub_zero, map_zero, norm_zero, zero_div, norm_le_zero_iff] using hv'
  have hRA : IsUnit (R * A) := isUnit_of_isUnit_toLinearMap_of_finiteDimensional
    ((LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot'.2 hinj))
  -- The continuous endomorphisms form a finite-dimensional, hence Dedekind-finite, algebra.
  have := IsArtinianRing.of_finite 𝕜 (E →L[𝕜] E)
  have hA := isUnit_of_mul_isUnit_right hRA
  refine ⟨hA, isUnit_of_mul_isUnit_left hRA, fun b x ↦ ?_⟩
  refine norm_sub_le_of_norm_one_sub_comp_lt_one A R ?_ h
  rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel A hA, one_apply_eq_self]

end ContinuousLinearMap

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Power
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ContourIntegral
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Inverse

/-!
# Seeley's contour integral for the negative powers of a strictly positive operator

Let `A` be a self-adjoint operator with compact resolvent on a complex Hilbert space which is
strictly positive (`0 ≤ re ⟪A u, u⟫` on its domain and `ker A = 0`), with Green operator
`G = A⁻¹`. Then `A` is the inverse of `G` (`LinearPMap.eq_inverse_toPMap_top_greenOperator`), so
its resolvent at every `z` with `1 - z G` invertible is

`(z - A)⁻¹ = -G (1 - z G)⁻¹`

(`LinearPMap.resolvent_eq_neg_greenOperator_mul_ringInverse`). This applies in particular to
every `z` with `|z| ‖G‖ < 1`, for which `1 - z G` is invertible by the Neumann series.

The negative powers `A^{-σ} = G ^ σ` (`LinearPMap.negPow`) for `0 < σ < 1` are Seeley's contour
integrals of the resolvent,

`A^{-σ} = (i / 2π) ∫_Γ λ ^ (-σ) (A - λ)⁻¹ dλ`,

over the contour `Γ` that comes in from `-∞` along the upper edge of the negative real axis,
goes clockwise around the circle `|λ| = r` and returns along the lower edge, for any
`0 ≤ r` with `r ‖G‖ < 1`, so that the circle stays below the spectrum of `A`. Written with the
two edges of the cut combined and Mathlib's counterclockwise circle integral, this is

`A^{-σ} = (sin (π σ) / π) ∫_r^∞ t ^ (-σ) (A + t)⁻¹ dt + (i / 2π) ∮_{|z| = r} z ^ (-σ) (z - A)⁻¹ dz`

(`LinearPMap.negPow_eq_integral_Ioi_add_circleIntegral_resolvent`), where
`(A + t)⁻¹ = -LinearPMap.resolvent A (-t)` and `(z - A)⁻¹ = LinearPMap.resolvent A z`. For
`r = 0` it is Balakrishnan's real-axis formula `LinearPMap.negPow_eq_integral_resolvent`; the
identity for `r > 0` is its deformation by Cauchy's theorem on the cut annulus
(`CFC.rpow_eq_integral_Ioi_sub_circleIntegral`). The other negative powers follow from the
semigroup law `LinearPMap.negPow_add`.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Chapter II, §10.
-/

public section

noncomputable section

open MeasureTheory Set Metric Complex
open scoped InnerProductSpace NNReal Real

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (h : A.HasCompactResolvent)

include hA h in
/-- An operator with trivial kernel is the inverse of its Green operator. -/
theorem eq_inverse_toPMap_top_greenOperator (hker : A.ker = ⊥) :
    A = ((A.greenOperator hA h : H →ₗ[ℂ] H).toPMap ⊤).inverse := by
  refine LinearPMap.ext ?_ fun x hx hy ↦ ?_
  · ext x
    rw [ContinuousLinearMap.mem_domain_inverse_toPMap_top_iff,
      ← range_greenOperator_of_ker_eq_bot hA h hker]
    exact LinearMap.mem_range
  · obtain ⟨w, rfl⟩ := (ContinuousLinearMap.mem_domain_inverse_toPMap_top_iff _).1 hy
    rw [apply_greenOperator_of_ker_eq_bot hA h hker,
      ContinuousLinearMap.inverse_toPMap_top_apply _ (greenOperator_injective hA h hker)]

include hA h in
/-- **The resolvent through the Green operator.** For an operator with trivial kernel and Green
operator `G`, every `z` with `1 - z G` invertible is a resolvent point, and
`(z - A)⁻¹ = -G (1 - z G)⁻¹`. -/
theorem resolvent_eq_neg_greenOperator_mul_ringInverse (hker : A.ker = ⊥) {z : ℂ}
    (hz : IsUnit (1 - z • A.greenOperator hA h)) :
    A.resolvent z = -(A.greenOperator hA h * Ring.inverse (1 - z • A.greenOperator hA h)) := by
  have := ContinuousLinearMap.resolvent_inverse_toPMap_top _
    (greenOperator_injective hA h hker) hz
  rw [← eq_inverse_toPMap_top_greenOperator hA h hker] at this
  rw [this]
  conv_rhs => rw [← hz.unit_spec, Ring.inverse_unit]

variable {hA h} (hpos : ∀ u : A.domain, 0 ≤ RCLike.re ⟪A u, (u : H)⟫_ℂ) (hker : A.ker = ⊥)
include hpos hker

/-- **Seeley's contour integral for the negative powers.** For a strictly positive operator `A`
with compact resolvent, `0 < σ < 1` and `0 ≤ r` with `r ‖G‖ < 1` for the Green operator `G`,

`A^{-σ} = (sin (π σ) / π) ∫_r^∞ t ^ (-σ) (A + t)⁻¹ dt + (i / 2π) ∮_{|z| = r} z ^ (-σ) (z - A)⁻¹ dz`.

Here `(A + t)⁻¹ = -LinearPMap.resolvent A (-t)` and `(z - A)⁻¹ = LinearPMap.resolvent A z`. The
right side is `(i / 2π) ∫_Γ λ ^ (-σ) (A - λ)⁻¹ dλ` over the contour `Γ` that runs in along the
upper edge of `(-∞, -r]`, clockwise around `|λ| = r` and out along the lower edge. -/
theorem negPow_eq_integral_Ioi_add_circleIntegral_resolvent {σ : ℝ≥0} (hσ : 0 < σ)
    (hσ1 : σ < 1) {r : ℝ} (hr : 0 ≤ r) (hrG : r * ‖A.greenOperator hA h‖ < 1) :
    A.negPow hA h σ = (Real.sin (π * σ) / π) •
        (∫ t in Ioi r, t ^ (-(σ : ℝ)) • -A.resolvent (-(t : ℂ))) +
      (I / (2 * π)) • ∮ z in C(0, r), z ^ (-((σ : ℝ) : ℂ)) • A.resolvent z := by
  set G := A.greenOperator hA h
  have hG : 0 ≤ G := greenOperator_nonneg hA h hpos
  have hunit {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) r) : IsUnit (1 - z • G) := by
    refine isUnit_one_sub_of_norm_lt_one ((norm_smul_le z G).trans_lt ?_)
    exact (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.1 hz) (norm_nonneg G)).trans_lt hrG
  have hneg (t : ℝ) : (1 : H →L[ℂ] H) - (-(t : ℂ)) • G = 1 + t • G := by
    rw [_root_.neg_smul, sub_neg_eq_add, Complex.coe_smul]
  have hray : ∫ t in Ioi r, t ^ (-(σ : ℝ)) • (G * Ring.inverse (1 + t • G)) =
      ∫ t in Ioi r, t ^ (-(σ : ℝ)) • -A.resolvent (-(t : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : r < t) ↦ ?_
    have hu : IsUnit (1 - (-(t : ℂ)) • G) := by
      rw [hneg]
      exact spectrum.isUnit_one_add_smul_of_nonneg hG (hr.trans ht.le)
    rw [resolvent_eq_neg_greenOperator_mul_ringInverse hA h hker hu, neg_neg, hneg]
  have hcirc : (∮ z in C(0, r), z ^ (-((σ : ℝ) : ℂ)) • (G * Ring.inverse (1 - z • G))) =
      -∮ z in C(0, r), z ^ (-((σ : ℝ) : ℂ)) • A.resolvent z := by
    rw [circleIntegral.integral_congr hr
      (g := fun z ↦ -(z ^ (-((σ : ℝ) : ℂ)) • A.resolvent z)) fun z hz ↦ ?_]
    · simp only [circleIntegral, _root_.smul_neg, intervalIntegral.integral_neg]
    · dsimp only
      rw [resolvent_eq_neg_greenOperator_mul_ringInverse hA h hker
        (hunit (sphere_subset_closedBall hz)), _root_.smul_neg, neg_neg]
  rw [negPow_def, CFC.rpow_eq_integral_Ioi_sub_circleIntegral hG (NNReal.coe_pos.2 hσ)
    (NNReal.coe_lt_one.2 hσ1) hr fun z hz ↦ hunit hz, hray, hcirc, _root_.smul_neg, sub_neg_eq_add]

end LinearPMap

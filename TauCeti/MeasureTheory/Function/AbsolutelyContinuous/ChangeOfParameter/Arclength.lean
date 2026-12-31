/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.ChangeOfParameter
public import TauCeti.MeasureTheory.Function.MetricDerivative.Basic
public import TauCeti.Topology.MetricSpace.Arclength.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Function.MetricDerivative.ConstantSpeed

/-!
# Arc-length normalization of absolutely continuous curves

Let `γ` be an absolutely continuous curve on `[a, b]` in a metric space that has a nonzero metric
derivative at almost every parameter. Its cumulative arc length `σ` is an oriented change of
parameter from `[a, b]` onto `[0, L]`, where `L` is the length of `γ`. In particular the inverse of
`σ` is absolutely continuous. If `γ` takes values in a real normed space and has a nonzero
derivative at almost every parameter, then the arc-length parametrization `c`, with `γ = c ∘ σ`, is
differentiable with a derivative of norm `1` at almost every point of `[0, L]`.

The normed space need not be complete or finite-dimensional. In a Banach space without the
Radon–Nikodým property an absolutely continuous curve can be nowhere differentiable, so
differentiability almost everywhere is part of the hypothesis `deriv γ t ≠ 0`.

## Main results

* `AbsolutelyContinuousOnInterval.isOrientedChangeOfParameter_variationOnFromTo`: the arc length is
  an oriented change of parameter, and
  `AbsolutelyContinuousOnInterval.isOrientedChangeOfParameter_variationOnFromTo_of_deriv_ne_zero`:
  the case of a nonzero derivative in a normed space.
* `AbsolutelyContinuousOnInterval.ae_norm_deriv_naturalParameterization_eq_one`: the arc-length
  parametrization has unit speed almost everywhere.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal Topology

namespace AbsolutelyContinuousOnInterval

variable {a b : ℝ}

/-- **Arc length is an oriented change of parameter.** If an absolutely continuous curve on `[a, b]`
in a metric space has a nonzero metric derivative at almost every parameter, then its cumulative arc
length is an oriented change of parameter from `[a, b]` onto `[0, L]`, with `L` the length. -/
theorem isOrientedChangeOfParameter_variationOnFromTo {X : Type*} [MetricSpace X] {γ : ℝ → X}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hab : a ≤ b)
    (h0 : ∀ᵐ t, t ∈ Icc a b → metricDerivative γ t ≠ 0) :
    IsOrientedChangeOfParameter (variationOnFromTo γ (Icc a b) a) (Icc a b)
      (Icc 0 (eVariationOn γ (Icc a b)).toReal) := by
  have hBV : BoundedVariationOn γ (Icc a b) := uIcc_of_le hab ▸ hγ.boundedVariationOn'
  have hcont : ContinuousOn γ (Icc a b) := uIcc_of_le hab ▸ hγ.continuousOn'
  have hmono : MonotoneOn (variationOnFromTo γ (Icc a b) a) (Icc a b) :=
    variationOnFromTo.monotoneOn hBV.locallyBoundedVariationOn (left_mem_Icc.2 hab)
  have hac : LocallyAbsolutelyContinuousOn (variationOnFromTo γ (Icc a b) a) (Icc a b) := by
    have := locallyAbsolutelyContinuousOn_uIcc_iff.2
      hγ.absolutelyContinuousOnInterval_variationOnFromTo_Icc
    rwa [uIcc_of_le hab] at this
  rw [← hBV.image_variationOnFromTo_Icc hcont hab]
  refine .of_monotoneOn ordConnected_Icc hmono hac ?_
  -- The arc length grows at least as fast as the distance travelled.
  have hle := hγ.boundedVariationOn'.ae_metricDerivative_le_enorm_deriv_variationOnFromTo
  rw [uIcc_of_le hab] at hle
  filter_upwards [hle, h0, (convex_Icc a b).ae_mem_interior] with t ht ht0 hti hmem
  have hnn : 0 ≤ deriv (variationOnFromTo γ (Icc a b) a) t := by
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hti hmem))]
    exact hmono.derivWithin_nonneg
  exact hnn.lt_of_ne' fun h ↦ ht0 hmem (by simpa [h] using ht hmem)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E}

/-- If an absolutely continuous curve on `[a, b]` in a real normed space has a nonzero derivative at
almost every parameter, then its cumulative arc length is an oriented change of parameter from
`[a, b]` onto `[0, L]`, with `L` the length. -/
theorem isOrientedChangeOfParameter_variationOnFromTo_of_deriv_ne_zero
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hab : a ≤ b)
    (h0 : ∀ᵐ t, t ∈ Icc a b → deriv γ t ≠ 0) :
    IsOrientedChangeOfParameter (variationOnFromTo γ (Icc a b) a) (Icc a b)
      (Icc 0 (eVariationOn γ (Icc a b)).toReal) :=
  hγ.isOrientedChangeOfParameter_variationOnFromTo hab <| h0.mono fun t ht hmem ↦ by
    rw [(differentiableAt_of_deriv_ne_zero (ht hmem)).hasDerivAt.metricDerivative_eq]
    simpa using ht hmem

/-- **Arc-length normalization.** If an absolutely continuous curve on `[a, b]` in a real normed
space has a nonzero derivative at almost every parameter, then its arc-length parametrization is
differentiable with a derivative of norm `1` at almost every arc length. -/
theorem ae_norm_deriv_naturalParameterization_eq_one (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hab : a ≤ b) (h0 : ∀ᵐ t, t ∈ Icc a b → deriv γ t ≠ 0) :
    ∀ᵐ r, r ∈ Icc 0 (eVariationOn γ (Icc a b)).toReal →
      DifferentiableAt ℝ (naturalParameterization γ (Icc a b) a) r ∧
        ‖deriv (naturalParameterization γ (Icc a b) a) r‖ = 1 := by
  have hσ := hγ.isOrientedChangeOfParameter_variationOnFromTo_of_deriv_ne_zero hab h0
  have hBV : BoundedVariationOn γ (Icc a b) := uIcc_of_le hab ▸ hγ.boundedVariationOn'
  have hcont : ContinuousOn γ (Icc a b) := uIcc_of_le hab ▸ hγ.continuousOn'
  obtain ⟨τ, hτ, -, hr⟩ := hσ.exists_inverse
  have hL : (0 : ℝ) ≤ (eVariationOn γ (Icc a b)).toReal := ENNReal.toReal_nonneg
  have hspeed := hBV.hasUnitSpeedOn_naturalParameterization hcont hab
  rw [HasUnitSpeedOn, ← uIcc_of_le hL] at hspeed
  have hmd := (ae_restrict_iff' measurableSet_uIcc).1 hspeed.ae_metricDerivative_eq
  rw [uIcc_of_le hL] at hmd
  filter_upwards [hmd, hτ.ae_hasDerivAt, hτ.ae_comp h0,
    hτ.ordConnected.convex.ae_mem_interior] with r hr1 hτr hγr hri hmem
  -- Near `r` the arc-length parametrization is `γ ∘ τ`, with `τ` the inverse of the arc length.
  have heq : γ ∘ τ =ᶠ[𝓝 r] naturalParameterization γ (Icc a b) a := by
    filter_upwards [mem_interior_iff_mem_nhds.1 (hri hmem)] with q hq
    rw [Function.comp_apply,
      ← hBV.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
      (left_mem_Icc.2 hab) (hτ.mapsTo hq), hr hq]
  have hd := (((differentiableAt_of_deriv_ne_zero (hγr hmem)).hasDerivAt.scomp r
    (hτr hmem).1).congr_of_eventuallyEq heq.symm).differentiableAt
  refine ⟨hd, ?_⟩
  have := hr1 hmem
  rw [hd.hasDerivAt.metricDerivative_eq] at this
  simpa [← ofReal_norm] using this

end AbsolutelyContinuousOnInterval

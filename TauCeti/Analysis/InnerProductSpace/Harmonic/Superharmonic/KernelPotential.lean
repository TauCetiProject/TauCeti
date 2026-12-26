/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic
public import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Integral.Lebesgue.Semicontinuity

/-!
# Potentials of nonnegative superharmonic kernels are superharmonic

Let `K : E → Y → [0, ∞]` be a jointly measurable kernel on a proper metric space `E` with a
measure `μ`, and let `ν` be a measure on `Y`. If `K(·, y)` is lower semicontinuous and satisfies
the super-mean-value inequality on balls for `ν`-almost every `y`, the potential

`x ↦ ∫ K(x, y) dν(y)`

inherits both properties, by Fatou's lemma and Tonelli's theorem. It is superharmonic
(`TauCeti.IsSuperharmonicOn`) as soon as it is not identically `⊤` on any component, which is
checked by integrating it over a set of positive measure in the component.

Newtonian potentials of measures (`TauCeti.isSuperharmonicOn_newtonianPotential`) and Green
potentials on balls (`TauCeti.isSuperharmonicOn_setLIntegral_greenFunction_ball`,
`TauCeti.isSuperharmonicOn_setLIntegral_greenFunction_ball_two`) are the main examples.

## Main statements

* `TauCeti.lowerSemicontinuousAt_coe_lintegral`: lower semicontinuity of the potential, for every
  measure `ν`.
* `TauCeti.ballMean_coe_lintegral_le`: the super-mean-value inequality of the potential on a ball.
* `TauCeti.isSuperharmonicOn_coe_lintegral`: superharmonicity of the potential.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

variable {E Y : Type*} [MeasurableSpace Y] {K : E → Y → ℝ≥0∞} {ν : Measure Y}

/-- **Potentials are lower semicontinuous**, by Fatou's lemma: if `K(·, y)` is lower semicontinuous
at `x₀` for almost every `y`, then so is `x ↦ ∫ K(x, y) dν(y)`, read in `EReal`. -/
theorem lowerSemicontinuousAt_coe_lintegral [TopologicalSpace E] {x₀ : E}
    [IsCountablyGenerated (𝓝 x₀)] (hK : ∀ x, AEMeasurable (K x) ν)
    (hlsc : ∀ᵐ y ∂ν, LowerSemicontinuousAt (K · y) x₀) :
    LowerSemicontinuousAt (fun x ↦ ((∫⁻ y, K x y ∂ν : ℝ≥0∞) : EReal)) x₀ :=
  continuous_coe_ennreal_ereal.continuousAt.comp_lowerSemicontinuousAt
    (lowerSemicontinuousAt_lintegral hK hlsc) fun _ _ h ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2 h

variable [MetricSpace E] [ProperSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ] [SFinite ν]

/-- **The super-mean-value inequality of potentials**, by Tonelli's theorem: if
`∫_{B(x, r)} K(z, y) dμ(z) ≤ μ(B(x, r)) K(x, y)` for almost every `y`, then the ball mean of
`z ↦ ∫ K(z, y) dν(y)` over `B(x, r)` is at most its value at `x`. -/
theorem ballMean_coe_lintegral_le (hK : Measurable (Function.uncurry K)) {x : E} {r : ℝ}
    (hmean : ∀ᵐ y ∂ν, ∫⁻ z in ball x r, K z y ∂μ ≤ μ (ball x r) * K x y) :
    ballMean (fun z ↦ ((∫⁻ y, K z y ∂ν : ℝ≥0∞) : EReal)) x r μ ≤
      ((∫⁻ y, K x y ∂ν : ℝ≥0∞) : EReal) := by
  refine (ballMean_coe_ennreal_le_setLAverage _).trans (EReal.coe_ennreal_le_coe_ennreal_iff.2 ?_)
  rw [setLAverage_eq]
  refine ENNReal.div_le_of_le_mul' ?_
  rw [lintegral_lintegral_swap hK.aemeasurable, ← lintegral_const_mul' _ _ measure_ball_lt_top.ne]
  exact lintegral_mono_ae hmean

/-- **Potentials of superharmonic kernels are superharmonic.** Let `K ≥ 0` be a jointly measurable
kernel such that, for `ν`-almost every `y`, `K(·, y)` is lower semicontinuous at each point of `Ω`
and satisfies the super-mean-value inequality on each closed ball in `Ω`. If every component of `Ω`
contains a set of nonzero measure over which `x ↦ ∫ K(x, y) dν(y)` has finite integral, then this
potential is superharmonic on `Ω`. -/
theorem isSuperharmonicOn_coe_lintegral (hK : Measurable (Function.uncurry K)) {Ω : Set E}
    (hlsc : ∀ x ∈ Ω, ∀ᵐ y ∂ν, LowerSemicontinuousAt (K · y) x)
    (hmean : ∀ ⦃x : E⦄ ⦃r : ℝ⦄, 0 < r → closedBall x r ⊆ Ω →
      ∀ᵐ y ∂ν, ∫⁻ z in ball x r, K z y ∂μ ≤ μ (ball x r) * K x y)
    (hfin : ∀ x ∈ Ω, ∃ s ⊆ connectedComponentIn Ω x, μ s ≠ 0 ∧
      ∫⁻ z in s, ∫⁻ y, K z y ∂ν ∂μ ≠ ∞) :
    IsSuperharmonicOn (fun x ↦ ((∫⁻ y, K x y ∂ν : ℝ≥0∞) : EReal)) Ω μ where
  lowerSemicontinuousOn x hx := (lowerSemicontinuousAt_coe_lintegral
    (fun _ ↦ hK.of_uncurry_left.aemeasurable) (hlsc x hx)).lowerSemicontinuousWithinAt _
  ne_bot _ _ := EReal.coe_ennreal_ne_bot _
  ballMean_le _ _ hr hsub := ballMean_coe_lintegral_le hK (hmean hr hsub)
  exists_ne_top x hx := by
    obtain ⟨s, hs, hs0, hsfin⟩ := hfin x hx
    obtain ⟨z, hz, hzfin⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hs0
      (ae_lt_top hK.lintegral_prod_right' hsfin)
    exact ⟨z, hs hz, EReal.coe_ennreal_eq_top_iff.not.2 hzfin.ne⟩

end TauCeti

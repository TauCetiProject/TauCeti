/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.Moments.Basic

/-!
# An exponential variable and an independent variable

Let `X` have the exponential law `expMeasure δ` of positive rate. Memorylessness says that the
excess of `X` over a nonnegative constant threshold, given that `X` exceeds it, again has the law
`expMeasure δ`. This file extends it to a random threshold independent of `X`: the threshold is
`θ (V ω)` for a random variable `V` independent of `X`, restricted to an event `V ω ∈ B` on which
it is almost surely nonnegative. Integrating against the law of `V` reduces this to the constant
case, `TauCeti.Probability.setLIntegral_Ioi_comp_sub_expMeasure`.

The random-threshold form computes the overshoot of a random walk with exponential upward jumps
over a level, as in the ruin problem with exponential claims, where the threshold depends on the
earlier steps.

The file also bounds the exponential moments of the difference of an exponential variable and an
independent variable: the moment-generating function of the difference vanishes at every
argument that is at least the rate, since the exponential factor is not integrable there.

## Main results

* `ProbabilityTheory.HasLaw.setLIntegral_comp_sub_expMeasure_of_indepFun`: the overshoot of an
  exponential variable over an independent nonnegative threshold is exponential, in integral
  form.
* `ProbabilityTheory.HasLaw.measure_setOf_lt_expMeasure_of_indepFun`: the probability that an
  exponential variable exceeds an independent nonnegative variable is the Laplace transform of the
  latter.
* `ProbabilityTheory.HasLaw.lt_of_mgf_sub_ne_zero_of_expMeasure`: if the moment-generating
  function of the difference of an exponential variable and an independent variable is nonzero
  at `t`, then `t` is less than the rate.
* `ProbabilityTheory.HasLaw.integral_max_expMeasure_of_indepFun`: the expected maximum of two
  independent exponential variables, possibly of different rates.
-/

public section

open MeasureTheory Real Set TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory.HasLaw

variable {Ω β : Type*} {mΩ : MeasurableSpace Ω} {mβ : MeasurableSpace β} {P : Measure Ω}
  {X : Ω → ℝ} {δ : ℝ}

/-- **An exponential variable outlasts an independent one.** Let `X` have the exponential law of
rate `δ` and be independent of an almost surely nonnegative `V`. The probability that `X` exceeds
`V` is the Laplace transform of `V` at `δ`. For a nonpositive rate the law of `X` is zero, so `P` is
zero and so are both sides. -/
theorem measure_setOf_lt_expMeasure_of_indepFun {V : Ω → ℝ} (hX : HasLaw X (expMeasure δ) P)
    (hV : AEMeasurable V P) (hVX : IndepFun V X P) (hpos : ∀ᵐ ω ∂P, 0 ≤ V ω) :
    P {ω | V ω < X ω} = ∫⁻ ω, ENNReal.ofReal (exp (-(δ * V ω))) ∂P := by
  rcases le_or_gt δ 0 with hδ | hδ
  · simp [hX.eq_zero_of_expMeasure_of_nonpos hδ]
  have := isProbabilityMeasure_expMeasure hδ
  have := hX.isProbabilityMeasure
  have hlt : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  calc P {ω | V ω < X ω} = P.map (fun ω ↦ (V ω, X ω)) {p | p.1 < p.2} :=
        (Measure.map_apply_of_aemeasurable (hV.prodMk hX.aemeasurable) hlt).symm
    _ = ∫⁻ v, expMeasure δ (Ioi v) ∂P.map V := by
        rw [hVX.map_prod_eq_prod_map_map hV hX.aemeasurable, hX.map_eq, Measure.prod_apply hlt]
        simp only [preimage_ofPred_eq, Ioi_def]
    _ = ∫⁻ ω, expMeasure δ (Ioi (V ω)) ∂P :=
        lintegral_map' (measurable_measure_prodMk_left hlt).aemeasurable hV
    _ = _ := lintegral_congr_ae <| hpos.mono fun ω hω ↦ by simp [measure_Ioi_expMeasure hδ, hω]

/-- **The memoryless overshoot.** Let `X` have the exponential law of rate `δ` and be independent
of `V`, and let `θ (V ω)` be a threshold that is almost surely nonnegative on the event
`V ω ∈ B`. On the event that `V ω ∈ B` and `X` exceeds the threshold, the integral of a measurable
function `g : ℝ → ℝ≥0∞` of the excess `X - θ V` is the probability of that event times the
integral of `g` under the exponential law. -/
theorem setLIntegral_comp_sub_expMeasure_of_indepFun {V : Ω → β} {θ : β → ℝ} {B : Set β}
    {g : ℝ → ℝ≥0∞} (hX : HasLaw X (expMeasure δ) P) (hV : AEMeasurable V P)
    (hθ : Measurable θ) (hB : MeasurableSet B) (hg : Measurable g) (hVX : IndepFun V X P)
    (hpos : ∀ᵐ ω ∂P, V ω ∈ B → 0 ≤ θ (V ω)) :
    ∫⁻ ω in V ⁻¹' B ∩ {ω | θ (V ω) < X ω}, g (X ω - θ (V ω)) ∂P =
      P (V ⁻¹' B ∩ {ω | θ (V ω) < X ω}) * ∫⁻ x, g x ∂expMeasure δ := by
  -- For a nonpositive rate the law is zero, so `P` is zero.
  rcases le_or_gt δ 0 with hδ | hδ
  · simp [hX.eq_zero_of_expMeasure_of_nonpos hδ]
  have := isProbabilityMeasure_expMeasure hδ
  have := hX.isProbabilityMeasure
  set E : Set (β × ℝ) := B ×ˢ univ ∩ {p | θ p.1 < p.2}
  set G : β × ℝ → ℝ≥0∞ := fun p ↦ g (p.2 - θ p.1)
  have hE : MeasurableSet E :=
    (hB.prod MeasurableSet.univ).inter (measurableSet_lt (hθ.comp measurable_fst) measurable_snd)
  have hpre : V ⁻¹' B ∩ {ω | θ (V ω) < X ω} = (fun ω ↦ (V ω, X ω)) ⁻¹' E := by
    ext ω
    simp [E]
  have hVXm : AEMeasurable (fun ω ↦ (V ω, X ω)) P := hV.prodMk hX.aemeasurable
  -- For almost every value `v`, the section of `E` at `v` is a half-line, on which the inner
  -- integral is memoryless.
  have hinner : ∀ᵐ v ∂P.map V, ∫⁻ x, E.indicator G (v, x) ∂expMeasure δ =
      expMeasure δ (Prod.mk v ⁻¹' E) * ∫⁻ x, g x ∂expMeasure δ := by
    have hmeas : MeasurableSet {v | v ∈ B → 0 ≤ θ v} :=
      measurableSet_setOfPred.2 (hB.mem.imp (measurableSet_le measurable_const hθ).mem)
    filter_upwards [(ae_map_iff hV hmeas).2 hpos] with v hv
    rw [lintegral_congr fun x ↦ (indicator_comp_right (Prod.mk v) (g := G) (x := x)).symm,
      lintegral_indicator (measurable_prodMk_left hE)]
    by_cases hvB : v ∈ B
    · have hsec : Prod.mk v ⁻¹' E = Ioi (θ v) := by
        ext x
        simp [E, hvB]
      rw [hsec]
      exact setLIntegral_Ioi_comp_sub_expMeasure (hv hvB) g
    · have hsec : Prod.mk v ⁻¹' E = ∅ := by
        ext x
        simp [E, hvB]
      simp [hsec]
  calc ∫⁻ ω in V ⁻¹' B ∩ {ω | θ (V ω) < X ω}, g (X ω - θ (V ω)) ∂P
      = ∫⁻ ω, E.indicator G (V ω, X ω) ∂P := by
        rw [hpre, ← lintegral_indicator₀ (hVXm.nullMeasurable hE)]
        exact lintegral_congr fun ω ↦ indicator_comp_right (g := G) _
    _ = (∫⁻ v, expMeasure δ (Prod.mk v ⁻¹' E) ∂P.map V) * ∫⁻ x, g x ∂expMeasure δ := by
        have hG : Measurable (E.indicator G) :=
          (hg.comp (measurable_snd.sub (hθ.comp measurable_fst))).indicator hE
        rw [hVX.lintegral_comp_prodMk_eq_lintegral_lintegral hV hX.aemeasurable hG, hX.map_eq,
          lintegral_congr_ae hinner, lintegral_mul_const _ (measurable_measure_prodMk_left hE)]
    _ = P (V ⁻¹' B ∩ {ω | θ (V ω) < X ω}) * ∫⁻ x, g x ∂expMeasure δ := by
        -- The section integral is the mass of `E` under the joint law of `(V, X)`.
        rw [← Measure.prod_apply hE, ← hX.map_eq, ← hVX.map_prod_eq_prod_map_map hV
          hX.aemeasurable, Measure.map_apply_of_aemeasurable hVXm hE, hpre]

/-- If `X` has the exponential law of rate `δ` and is independent of `Y`, then the
moment-generating function of `X - Y` is zero at every `t ≥ δ`, where `exp (t X)` is not
integrable. So a nonzero value at `t` forces `t < δ`. -/
theorem lt_of_mgf_sub_ne_zero_of_expMeasure {Y : Ω → ℝ} {t : ℝ} (hX : HasLaw X (expMeasure δ) P)
    (hY : AEMeasurable Y P) (hXY : IndepFun X Y P) (hmgf : mgf (fun ω ↦ X ω - Y ω) P t ≠ 0) :
    t < δ := by
  -- For a nonpositive rate the law is zero, so `P` is zero.
  rcases le_or_gt δ 0 with hδ | hδ
  · simp [hX.eq_zero_of_expMeasure_of_nonpos hδ] at hmgf
  by_contra hle
  rw [hXY.mgf_sub hX.aemeasurable.aestronglyMeasurable hY.aestronglyMeasurable,
    mgf_undef (mt (hX.integrable_exp_mul_expMeasure_iff hδ t).1 hle), zero_mul] at hmgf
  exact hmgf rfl

/-- The expected maximum of two independent exponential variables is the sum of their
means minus the reciprocal of the sum of their rates. -/
theorem integral_max_expMeasure_of_indepFun [IsProbabilityMeasure P] {Y : Ω → ℝ} {r : ℝ}
    (hX : HasLaw X (expMeasure δ) P) (hY : HasLaw Y (expMeasure r) P) (hi : IndepFun X Y P) :
    ∫ ω, max (X ω) (Y ω) ∂P = δ⁻¹ + r⁻¹ - (δ + r)⁻¹ := by
  have hδ := pos_of_hasLaw_expMeasure hX
  have hr := pos_of_hasLaw_expMeasure hY
  have hmin := hasLaw_min_expMeasure_of_indepFun hδ hr hi hX hY
  have hx : Integrable X P := by simpa using hX.integrable_pow_expMeasure 1
  have hy : Integrable Y P := by simpa using hY.integrable_pow_expMeasure 1
  rw [← hX.integral_expMeasure hδ, ← hY.integral_expMeasure hr,
    ← hmin.integral_expMeasure (add_pos hδ hr), ← integral_add hx hy,
    ← integral_sub (f := fun ω ↦ X ω + Y ω) (g := fun ω ↦ min (X ω) (Y ω)) (hx.add hy)
      (hx.inf hy)]
  exact integral_congr_ae (.of_forall fun ω ↦ eq_sub_of_add_eq (max_add_min _ _))

end ProbabilityTheory.HasLaw

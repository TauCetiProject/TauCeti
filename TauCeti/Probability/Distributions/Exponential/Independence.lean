/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Exponential.Basic
import Mathlib.Probability.Independence.ZeroOne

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

The file also shows that an exponential variable is not almost surely equal to a variable
independent of it: a random variable independent of itself is almost surely constant.

## Main results

* `ProbabilityTheory.HasLaw.setLIntegral_comp_sub_expMeasure_of_indepFun`: the overshoot of an
  exponential variable over an independent nonnegative threshold is exponential, in integral
  form.
* `ProbabilityTheory.HasLaw.not_ae_eq_of_indepFun_expMeasure`: an exponential variable is not
  almost surely equal to a variable independent of it.
-/

public section

open MeasureTheory Real Set TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory.HasLaw

variable {Ω β : Type*} {mΩ : MeasurableSpace Ω} {mβ : MeasurableSpace β} {P : Measure Ω}
  {X : Ω → ℝ} {δ : ℝ}

/-- **The memoryless overshoot.** Let `X` have the exponential law of rate `δ` and be independent
of `V`, and let `θ (V ω)` be a threshold that is almost surely nonnegative on the event
`V ω ∈ B`. On the event that `V ω ∈ B` and `X` exceeds the threshold, the integral of a function
`g` of the excess `X - θ V` is the probability of that event times the integral of `g` under the
exponential law. -/
theorem setLIntegral_comp_sub_expMeasure_of_indepFun {V : Ω → β} {θ : β → ℝ} {B : Set β}
    {g : ℝ → ℝ≥0∞} (hX : HasLaw X (expMeasure δ) P) (hV : AEMeasurable V P)
    (hθ : Measurable θ) (hB : MeasurableSet B) (hg : Measurable g) (hVX : IndepFun V X P)
    (hpos : ∀ᵐ ω ∂P, V ω ∈ B → 0 ≤ θ (V ω)) :
    ∫⁻ ω in V ⁻¹' B ∩ {ω | θ (V ω) < X ω}, g (X ω - θ (V ω)) ∂P =
      P (V ⁻¹' B ∩ {ω | θ (V ω) < X ω}) * ∫⁻ x, g x ∂expMeasure δ := by
  -- For a nonpositive rate the law is zero, so `P` is zero.
  rcases le_or_gt δ 0 with hδ | hδ
  · have hP : P = 0 := (Measure.map_eq_zero_iff hX.aemeasurable).1 (by
      rw [hX.map_eq, expMeasure_of_nonpos hδ])
    simp [hP]
  have := isProbabilityMeasure_expMeasure hδ
  have := hX.isProbabilityMeasure
  set E : Set (β × ℝ) := B ×ˢ univ ∩ {p | θ p.1 < p.2}
  have hE : MeasurableSet E :=
    (hB.prod MeasurableSet.univ).inter (measurableSet_lt (hθ.comp measurable_fst) measurable_snd)
  have hpre : V ⁻¹' B ∩ {ω | θ (V ω) < X ω} = (fun ω ↦ (V ω, X ω)) ⁻¹' E := by
    ext ω
    simp [E]
  have hVXm : AEMeasurable (fun ω ↦ (V ω, X ω)) P := hV.prodMk hX.aemeasurable
  -- Integrals of functions of `(V, X)` are iterated integrals against the law of `V` and the
  -- exponential law.
  have hiter (G : β × ℝ → ℝ≥0∞) (hG : Measurable G) :
      ∫⁻ ω, G (V ω, X ω) ∂P = ∫⁻ v, ∫⁻ x, G (v, x) ∂expMeasure δ ∂P.map V := by
    rw [← lintegral_map' hG.aemeasurable hVXm, (indepFun_iff_map_prod_eq_prod_map_map hV
      hX.aemeasurable).1 hVX, hX.map_eq, lintegral_prod _ hG.aemeasurable]
  -- For almost every value `v`, the inner integral is memoryless.
  have hinner : ∀ᵐ v ∂P.map V, ∫⁻ x, E.indicator (fun p ↦ g (p.2 - θ p.1)) (v, x) ∂expMeasure δ =
      (∫⁻ x, E.indicator 1 (v, x) ∂expMeasure δ) * ∫⁻ x, g x ∂expMeasure δ := by
    have hmeas : MeasurableSet {v | v ∈ B → 0 ≤ θ v} :=
      measurableSet_setOfPred.2 (hB.mem.imp (measurableSet_le measurable_const hθ).mem)
    filter_upwards [(ae_map_iff hV hmeas).2 hpos] with v hv
    by_cases hvB : v ∈ B
    · have h1 : (fun x ↦ E.indicator (fun p ↦ g (p.2 - θ p.1)) (v, x)) =
          (Ioi (θ v)).indicator fun x ↦ g (x - θ v) :=
        funext fun x ↦ by by_cases hx : θ v < x <;> simp [E, hvB, hx]
      have h2 : (fun x ↦ E.indicator (1 : β × ℝ → ℝ≥0∞) (v, x)) = (Ioi (θ v)).indicator 1 :=
        funext fun x ↦ by by_cases hx : θ v < x <;> simp [E, hvB, hx]
      rw [h1, h2, lintegral_indicator measurableSet_Ioi, lintegral_indicator_one measurableSet_Ioi,
        setLIntegral_Ioi_comp_sub_expMeasure hδ (hv hvB)]
    · simp [E, hvB]
  calc ∫⁻ ω in V ⁻¹' B ∩ {ω | θ (V ω) < X ω}, g (X ω - θ (V ω)) ∂P
      = ∫⁻ ω, E.indicator (fun p ↦ g (p.2 - θ p.1)) (V ω, X ω) ∂P := by
        rw [hpre, ← lintegral_indicator₀ (hVXm.nullMeasurable hE)]
        exact lintegral_congr fun ω ↦ indicator_comp_right (g := fun p : β × ℝ ↦ g (p.2 - θ p.1)) _
    _ = (∫⁻ v, ∫⁻ x, E.indicator 1 (v, x) ∂expMeasure δ ∂P.map V) * ∫⁻ x, g x ∂expMeasure δ := by
        have hG : Measurable (E.indicator fun p : β × ℝ ↦ g (p.2 - θ p.1)) :=
          (hg.comp (measurable_snd.sub (hθ.comp measurable_fst))).indicator hE
        rw [hiter _ hG,
          lintegral_congr_ae hinner, lintegral_mul_const _
            (measurable_one.indicator hE).lintegral_prod_right']
    _ = P (V ⁻¹' B ∩ {ω | θ (V ω) < X ω}) * ∫⁻ x, g x ∂expMeasure δ := by
        rw [← hiter _ (measurable_one.indicator hE), hpre, ← lintegral_indicator_one₀
          (hVXm.nullMeasurable hE)]
        exact congrArg (· * _) (lintegral_congr fun ω ↦ (indicator_comp_right _).symm)

/-- An exponential random variable of positive rate is not almost surely equal to a random
variable independent of it, since a random variable independent of itself is almost surely
constant. -/
theorem not_ae_eq_of_indepFun_expMeasure {Y : Ω → ℝ} (hX : HasLaw X (expMeasure δ) P)
    (hδ : 0 < δ) (hXY : IndepFun X Y P) : ¬ X =ᵐ[P] Y := by
  have := hX.isProbabilityMeasure_iff.2 (isProbabilityMeasure_expMeasure hδ)
  intro h
  have htail : P (X ⁻¹' Ioi 1) = ENNReal.ofReal (exp (-δ)) := by
    rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ioi, hX.map_eq,
      measure_Ioi_expMeasure hδ, ite_eq_left zero_le_one, mul_one]
  rcases measure_eq_zero_or_one_of_indep_self ((IndepFun_iff_Indep _ _ _).1
    (hXY.congr (ae_eq_refl _) h.symm)) ⟨Ioi 1, measurableSet_Ioi, rfl⟩ with h | h <;>
    rw [htail] at h
  · exact (exp_pos _).not_ge (ENNReal.ofReal_eq_zero.1 h)
  · exact (exp_lt_one_iff.2 (neg_lt_zero.2 hδ)).ne (ENNReal.ofReal_eq_one.1 h)

end ProbabilityTheory.HasLaw

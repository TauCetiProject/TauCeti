/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.Distributions.Gibbs.Potential

import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Translates of Gibbs laws

Let `π = gibbsMeasure V` be the Gibbs law of a potential `V` on a group whose reference measure is
invariant under right translations. Its translate by `a` is again a Gibbs law, with potential
`x ↦ V (x - a)`, and its density against `π` is `exp (V x - V (x - a))`: the normalising constants
of the two laws agree. Consequently the relative entropy of the translate is the mean increment of
the potential,

`KL(π.map (· + a) ‖ π) = ∫ (V (x + a) - V x) dπ(x)`.

## Main results

* `TauCeti.map_add_right_gibbsMeasure`: the translate of a Gibbs law is the Gibbs law of the
  translated potential.
* `TauCeti.withDensity_exp_sub_gibbsMeasure`: the density of the translate against the original
  law.
* `TauCeti.klDiv_map_add_right_gibbsMeasure`: the relative entropy of the translate.
-/

public section

open InformationTheory MeasureTheory

namespace TauCeti

variable {E : Type*} [AddGroup E] [MeasureSpace E] [MeasurableAdd E]
  [(volume : Measure E).IsAddRightInvariant] {V : E → ℝ}

omit [AddGroup E] [MeasurableAdd E] [(volume : Measure E).IsAddRightInvariant] in
/-- A nonzero Gibbs law has a nonzero reference measure and an integrable weight. -/
private theorem neZero_volume_and_integrable_of_neZero_gibbsMeasure [NeZero (gibbsMeasure V)] :
    NeZero (volume : Measure E) ∧ Integrable fun x ↦ Real.exp (-V x) := by
  have h := NeZero.ne (gibbsMeasure V)
  refine ⟨⟨fun h0 ↦ h ?_⟩, by_contra fun hV ↦ h (gibbsMeasure_of_not_integrable hV)⟩
  rw [gibbsMeasure_def, h0, tilted_zero_measure]

/-- Translating a potential does not change the normalising constant of its Gibbs law. -/
private theorem integral_exp_neg_sub (V : E → ℝ) (a : E) :
    ∫ x, Real.exp (-V (x - a)) = ∫ x, Real.exp (-V x) :=
  integral_sub_right_eq_self (fun x ↦ Real.exp (-V x)) a

/-- The translate by `a` of the Gibbs law of `V` is the Gibbs law of `x ↦ V (x - a)`. -/
theorem map_add_right_gibbsMeasure (V : E → ℝ) (a : E) :
    (gibbsMeasure V).map (· + a) = gibbsMeasure fun x ↦ V (x - a) := by
  rw [gibbsMeasure_def, gibbsMeasure_def, Measure.tilted, Measure.tilted,
    Measure.map_add_right_withDensity, integral_exp_neg_sub]

/-- The translate by `a` of the Gibbs law `π` of `V` is the exponential tilt of `π` by
`x ↦ V x - V (x - a)`. -/
private theorem map_add_right_gibbsMeasure_eq_tilted (hV : Integrable fun x ↦ Real.exp (-V x))
    (a : E) :
    (gibbsMeasure V).map (· + a) = (gibbsMeasure V).tilted fun x ↦ V x - V (x - a) := by
  rw [map_add_right_gibbsMeasure, gibbsMeasure_def V, tilted_tilted hV, gibbsMeasure_def]
  congr 1
  funext x
  rw [Pi.add_apply]
  ring

/-- The weight `exp (V x - V (x - a))` has mean one under the Gibbs law of `V`. -/
private theorem integral_exp_sub_gibbsMeasure [NeZero (volume : Measure E)]
    (hV : Integrable fun x ↦ Real.exp (-V x)) (a : E) :
    ∫ x, Real.exp (V x - V (x - a)) ∂gibbsMeasure V = 1 := by
  have hZ := (integral_exp_pos hV).ne'
  have h (x : E) : (Real.exp (-V x) / ∫ y, Real.exp (-V y)) • Real.exp (V x - V (x - a)) =
      Real.exp (-V (x - a)) / ∫ y, Real.exp (-V y) := by
    rw [smul_eq_mul, div_mul_eq_mul_div, ← Real.exp_add]
    ring_nf
  simp_rw [integral_gibbsMeasure, h]
  rw [integral_div, integral_exp_neg_sub, div_self hZ]

/-- **The density of a translated Gibbs law.** Against the Gibbs law `π` of `V`, the translate of
`π` by `a` has density `exp (V x - V (x - a))`. -/
theorem withDensity_exp_sub_gibbsMeasure (V : E → ℝ) (a : E) :
    ((gibbsMeasure V).withDensity fun x ↦ ENNReal.ofReal (Real.exp (V x - V (x - a)))) =
      (gibbsMeasure V).map (· + a) := by
  rcases eq_zero_or_neZero (gibbsMeasure V) with h | h
  · simp [h]
  · obtain ⟨hvol, hV⟩ := neZero_volume_and_integrable_of_neZero_gibbsMeasure (V := V)
    rw [map_add_right_gibbsMeasure_eq_tilted hV, Measure.tilted, integral_exp_sub_gibbsMeasure hV]
    simp_rw [div_one]

/-- **The relative entropy of a translated Gibbs law.** The relative entropy of the translate by
`a` of the Gibbs law `π` of `V`, with respect to `π`, is the mean increment
`∫ (V (x + a) - V x) dπ` of the potential. -/
theorem klDiv_map_add_right_gibbsMeasure {a : E}
    (ha : Integrable (fun x ↦ V (x + a) - V x) (gibbsMeasure V)) :
    klDiv ((gibbsMeasure V).map (· + a)) (gibbsMeasure V) =
      ENNReal.ofReal (∫ x, (V (x + a) - V x) ∂gibbsMeasure V) := by
  rcases eq_zero_or_neZero (gibbsMeasure V) with h | h
  · simp [h]
  obtain ⟨hvol, hV⟩ := neZero_volume_and_integrable_of_neZero_gibbsMeasure (V := V)
  have : IsProbabilityMeasure (gibbsMeasure V) := isProbabilityMeasure_gibbsMeasure hV
  have he := (MeasurableEquiv.addRight a).measurableEmbedding
  have : IsProbabilityMeasure ((gibbsMeasure V).map (· + a)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_add_const a).aemeasurable).2 inferInstance
  have hexp : Integrable (fun x ↦ Real.exp (V x - V (x - a))) (gibbsMeasure V) :=
    .of_integral_ne_zero (by rw [integral_exp_sub_gibbsMeasure hV]; exact one_ne_zero)
  have hac : (gibbsMeasure V).map (· + a) ≪ gibbsMeasure V := by
    rw [map_add_right_gibbsMeasure_eq_tilted hV]
    exact tilted_absolutelyContinuous _ _
  -- The log-likelihood ratio is the increment `V x - V (x - a)`.
  have hllr : llr ((gibbsMeasure V).map (· + a)) (gibbsMeasure V)
      =ᵐ[(gibbsMeasure V).map (· + a)] fun x ↦ V x - V (x - a) := by
    refine hac.ae_le ?_
    rw [map_add_right_gibbsMeasure_eq_tilted hV]
    filter_upwards [log_rnDeriv_tilted_left_self hexp] with x hx
    rw [llr_def]
    exact hx.trans (by rw [integral_exp_sub_gibbsMeasure hV, Real.log_one, sub_zero])
  have hint : Integrable (fun x ↦ V x - V (x - a)) ((gibbsMeasure V).map (· + a)) := by
    refine (he.integrable_map_iff (g := fun x ↦ V x - V (x - a))).2 ?_
    simpa [Function.comp_def] using ha
  rw [klDiv_of_ac_of_integrable hac ((integrable_congr hllr).2 hint), integral_congr_ae hllr]
  have hmap := he.integral_map (μ := gibbsMeasure V) fun x ↦ V x - V (x - a)
  simp only [MeasurableEquiv.coe_addRight, add_sub_cancel_right] at hmap
  simp [hmap]

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Relative entropy and exponential tilting

Let `ν` be a probability measure and `f ≥ 0` a measurable potential. The tilted measure
`ν.tilted (-f)` is the Gibbs probability measure `Z⁻¹ e^{-f} ν`, where `Z = ∫ e^{-f} dν` lies in
`(0, 1]`. Changing the reference measure of a relative entropy from `ν` to this Gibbs measure
trades the potential energy `∫ f dμ` against the free energy `-log Z`:
`klDiv μ (ν.tilted (-f)) - log Z = ∫ f dμ + klDiv μ ν` for every probability measure `μ`.

Mathlib's `MeasureTheory.integral_llr_tilted_right` gives the real-valued form of this identity,
under the hypotheses that `f` is `μ`-integrable and both log-likelihood ratios are integrable.
The statement here is the one in `ℝ≥0∞`, with no integrability hypothesis: each side is infinite
exactly when the other is. Its two genuinely new cases are a measure `μ` that is not absolutely
continuous with respect to `ν`, and a potential that is not `μ`-integrable, where the relative
entropy against the Gibbs measure has to be shown infinite. The latter rests on
`TauCeti.integrable_llr_of_ae_le`: the negative part of a log-likelihood ratio between finite
measures is always integrable, so an integrable upper bound makes the ratio integrable.

This is the change-of-reference step behind entropic optimal transport, where `f` is the cost
divided by the temperature and `ν` is the product of the two marginals.

The relative entropy of the tilt itself is also computed: for an integrable exponential
and a potential integrable under the tilt, it is the tilted mean of the potential minus the
logarithm of the normalizing constant. Mathlib's `log_rnDeriv_tilted_left_self` supplies the
logarithmic density identity.

## Main statements

* `TauCeti.klDiv_tilted_self`: relative entropy of a tilt with respect to its base measure.
* `TauCeti.klDiv_tilted_neg_add_ofReal_neg_log`: the change-of-reference identity
  `klDiv μ (ν.tilted (-f)) + ENNReal.ofReal (-log Z) = ∫⁻ x, ENNReal.ofReal (f x) ∂μ + klDiv μ ν`.

## References

* M. Nutz, *Introduction to Entropic Optimal Transport*, lecture notes, Columbia University, 2021,
  for the Gibbs reformulation of entropically regularised transport.
-/

public section

open MeasureTheory Real InformationTheory
open scoped ENNReal

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {f : α → ℝ}

/-- The relative entropy of an exponential tilt with respect to its base probability measure.
The potential must be integrable under the tilted measure, and its exponential under the base
measure. -/
theorem klDiv_tilted_self [IsProbabilityMeasure μ]
    (hf : Integrable (fun x ↦ exp (f x)) μ) (hft : Integrable f (μ.tilted f)) :
    klDiv (μ.tilted f) μ =
      ENNReal.ofReal (∫ x, f x ∂(μ.tilted f) - log (∫ x, exp (f x) ∂μ)) := by
  have := isProbabilityMeasure_tilted hf
  have hac := tilted_absolutelyContinuous μ f
  have hllr : llr (μ.tilted f) μ =ᵐ[μ.tilted f]
      fun x ↦ f x - log (∫ x, exp (f x) ∂μ) :=
    hac.ae_le (log_rnDeriv_tilted_left_self hf)
  have hi : Integrable (llr (μ.tilted f) μ) (μ.tilted f) :=
    (hft.sub (integrable_const _)).congr hllr.symm
  rw [klDiv_of_ac_of_integrable hac hi, integral_congr_ae hllr,
    integral_sub hft (integrable_const _)]
  simp

/-- **Change of reference to a Gibbs measure.** For probability measures `μ` and `ν` and a
nonnegative potential `f`, the relative entropy of `μ` against the Gibbs measure
`ν.tilted (-f) = Z⁻¹ e^{-f} ν`, with `Z = ∫ e^{-f} dν`, satisfies
`klDiv μ (ν.tilted (-f)) - log Z = ∫ f dμ + klDiv μ ν`. Since `0 < Z ≤ 1`, every term is
nonnegative, and the identity holds in `ℝ≥0∞` with no integrability hypothesis. -/
theorem klDiv_tilted_neg_add_ofReal_neg_log [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hf : AEMeasurable f ν) (hf0 : 0 ≤ᵐ[ν] f) :
    klDiv μ (ν.tilted fun x ↦ -f x) + ENNReal.ofReal (-log (∫ x, exp (-f x) ∂ν)) =
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ + klDiv μ ν := by
  set Z := ∫ x, exp (-f x) ∂ν
  have hle : ∀ᵐ x ∂ν, exp (-f x) ≤ 1 := by
    filter_upwards [hf0] with x hx
    simpa using hx
  have hexp : Integrable (fun x ↦ exp (-f x)) ν :=
    (integrable_const 1).mono' hf.neg.exp.aestronglyMeasurable (by simpa [abs_exp] using hle)
  have hZ : 0 < Z := integral_exp_pos hexp
  have hZ1 : Z ≤ 1 := (integral_mono_ae hexp (integrable_const 1) hle).trans_eq (by simp)
  have : IsProbabilityMeasure (ν.tilted fun x ↦ -f x) := isProbabilityMeasure_tilted hexp
  -- If `μ` is not absolutely continuous with respect to `ν`, both sides are infinite.
  by_cases hμν : μ ≪ ν
  swap
  · have hμG : ¬ μ ≪ ν.tilted fun x ↦ -f x :=
      fun h ↦ hμν (h.trans (tilted_absolutelyContinuous ν _))
    simp [klDiv_of_not_ac hμG, klDiv_of_not_ac hμν]
  have hμG : μ ≪ ν.tilted fun x ↦ -f x := hμν.trans (absolutelyContinuous_tilted hexp)
  have hllr : llr μ (ν.tilted fun x ↦ -f x) =ᵐ[μ] fun x ↦ (f x + log Z) + llr μ ν x := by
    filter_upwards [llr_tilted_right hμν hexp] with x hx
    simpa using hx
  have hf0μ : 0 ≤ᵐ[μ] f := hμν.ae_le hf0
  -- The relative entropy against the Gibbs measure is finite exactly when both the energy and
  -- `klDiv μ ν` are. Were it finite, `llr μ ν` would be bounded above by the integrable
  -- `llr μ (ν.tilted _) - log Z`, hence integrable, and so would be `f`, as the difference of
  -- the two log-likelihood ratios. So if either is infinite, both sides are infinite.
  have hiff : Integrable (llr μ (ν.tilted fun x ↦ -f x)) μ ↔
      Integrable f μ ∧ Integrable (llr μ ν) μ := by
    refine ⟨fun hintG ↦ ?_, fun h ↦ integrable_llr_tilted_right hμν h.1.neg h.2 hexp⟩
    have hint : Integrable (llr μ ν) μ := by
      refine integrable_llr_of_ae_le hμν (hintG.sub (integrable_const (log Z))) ?_
      filter_upwards [hllr, hf0μ] with x hx hx0
      simp only [Pi.sub_apply, hx]
      linarith [show 0 ≤ f x from hx0]
    refine ⟨(integrable_add_iff_integrable_left' (integrable_const (log Z))).1 ?_, hint⟩
    exact (integrable_add_iff_integrable_left' hint).1 ((integrable_congr hllr).1 hintG)
  by_cases h : Integrable f μ ∧ Integrable (llr μ ν) μ
  swap
  · rw [klDiv_of_not_integrable (mt hiff.1 h), top_add, eq_comm, ENNReal.add_eq_top]
    refine (not_and_or.1 h).imp (fun hfi ↦ ?_) klDiv_of_not_integrable
    by_contra hne
    exact hfi ((lintegral_ofReal_ne_top_iff_integrable
      (hf.mono_ac hμν).aestronglyMeasurable hf0μ).1 hne)
  -- Otherwise this is Mathlib's real-valued identity `integral_llr_tilted_right`.
  obtain ⟨hfi, hint⟩ := h
  have hintG := hiff.2 ⟨hfi, hint⟩
  have hP := integral_llr_add_sub_measure_univ_nonneg hμν hint
  have hG := integral_llr_add_sub_measure_univ_nonneg hμG hintG
  rw [klDiv_of_ac_of_integrable hμG hintG, klDiv_of_ac_of_integrable hμν hint,
    ← ofReal_integral_eq_lintegral_ofReal hfi hf0μ]
  simp only [probReal_univ, add_sub_cancel_right] at hP hG ⊢
  rw [← ENNReal.ofReal_add hG (neg_nonneg.2 (log_nonpos hZ.le hZ1)),
    ← ENNReal.ofReal_add (integral_nonneg_of_ae hf0μ) hP,
    integral_llr_tilted_right (f := fun x ↦ -f x) hμν hfi.neg hexp hint, integral_neg]
  congr 1
  ring

end TauCeti

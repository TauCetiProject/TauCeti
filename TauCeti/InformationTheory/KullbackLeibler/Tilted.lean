/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

/-!
# Relative entropy against an exponentially tilted reference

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

## Main statements

* `TauCeti.integrable_llr_of_ae_le`: for finite measures `μ ≪ ν`, the log-likelihood ratio
  `llr μ ν` is `μ`-integrable as soon as it is bounded above by a `μ`-integrable function.
* `TauCeti.ae_llr_le_log_of_le_smul`, `TauCeti.klDiv_ne_top_of_le_smul`: for `μ ≤ c • ν` with
  `1 ≤ c`, the log-likelihood ratio is at most `log c`, and for finite measures the relative
  entropy `klDiv μ ν` is finite.
* `TauCeti.klDiv_le_ofReal_log_of_le_smul`: for probability measures with `μ ≤ c • ν`, the
  relative entropy `klDiv μ ν` is at most `log c`.
* `TauCeti.klDiv_tilted_neg_add_ofReal_neg_log`: the change-of-reference identity
  `klDiv μ (ν.tilted (-f)) + ENNReal.ofReal (-log Z) = ∫⁻ x, ENNReal.ofReal (f x) ∂μ + klDiv μ ν`.

## References

* M. Nutz, *Introduction to Entropic Optimal Transport*, lecture notes, Columbia University, 2021,
  for the Gibbs reformulation of entropically regularised transport.
-/

public section

open MeasureTheory Real InformationTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {f g : α → ℝ}

/-- For finite measures `μ ≪ ν`, an integrable upper bound on the log-likelihood ratio
`llr μ ν` makes it integrable. Its negative part needs no hypothesis: `log t ≥ 1 - t⁻¹` bounds it
below by `1 - dν/dμ`, which is `μ`-integrable since `ν` is finite. -/
theorem integrable_llr_of_ae_le [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (hg : Integrable g μ) (h : ∀ᵐ x ∂μ, llr μ ν x ≤ g x) : Integrable (llr μ ν) μ := by
  refine integrable_of_le_of_le (measurable_llr μ ν).aestronglyMeasurable ?_ h
    ((integrable_const 1).sub (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := μ))) hg
  filter_upwards [Measure.inv_rnDeriv hμν, Measure.rnDeriv_pos hμν,
    hμν.ae_le (Measure.rnDeriv_lt_top μ ν)] with x hx hpos hlt
  rw [Pi.sub_apply, ← hx, Pi.inv_apply, ENNReal.toReal_inv]
  exact one_sub_inv_le_log_of_pos (ENNReal.toReal_pos hpos.ne' hlt.ne)

/-- If `μ ≤ c • ν` with `1 ≤ c`, then `dμ/dν ≤ c`, so the log-likelihood ratio `llr μ ν` is at
most `log c` almost everywhere for `μ`. -/
theorem ae_llr_le_log_of_le_smul [IsFiniteMeasure μ] [SigmaFinite ν] {c : ℝ≥0} (hc : 1 ≤ c)
    (h : μ ≤ c • ν) : ∀ᵐ x ∂μ, llr μ ν x ≤ log c := by
  have hle (s : Set α) : μ s ≤ c * ν s := by simpa using h s
  have hac : μ ≪ ν := fun s hs ↦ by simpa [hs] using hle s
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hc).ne'
  have hinv : ((c : ℝ≥0∞)⁻¹ • μ) ≤ ν := fun s ↦ by
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_le_iff hc0 ENNReal.coe_ne_top]
    exact hle s
  have hrn : ∀ᵐ x ∂μ, μ.rnDeriv ν x ≤ c := by
    refine hac.ae_le ?_
    filter_upwards [Measure.rnDeriv_le_one_of_le hinv,
      Measure.rnDeriv_smul_left_of_ne_top μ ν (ENNReal.inv_ne_top.2 hc0)] with x h1 h2
    rw [h2, Pi.smul_apply, smul_eq_mul, ENNReal.inv_mul_le_iff hc0 ENNReal.coe_ne_top] at h1
    simpa using h1
  filter_upwards [hrn] with x hx
  simp only [llr_def]
  rcases (ENNReal.toReal_nonneg (a := μ.rnDeriv ν x)).eq_or_lt with h0 | h0
  · rw [← h0, log_zero]
    exact log_nonneg (by exact_mod_cast hc)
  · exact log_le_log h0 (by simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hx)

/-- **Finiteness of the relative entropy of a dominated law.** If the finite measure `μ` is at
most `c • ν` for a finite measure `ν` and some `c ≥ 1`, then `klDiv μ ν` is finite. -/
theorem klDiv_ne_top_of_le_smul [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ≥0} (hc : 1 ≤ c)
    (h : μ ≤ c • ν) : klDiv μ ν ≠ ∞ := by
  have hac : μ ≪ ν := fun s hs ↦ by simpa [hs] using h s
  exact klDiv_ne_top hac
    (integrable_llr_of_ae_le hac (integrable_const (log c)) (ae_llr_le_log_of_le_smul hc h))

/-- **Relative entropy of a dominated law.** If the probability measure `μ` is at most `c • ν`
for a probability measure `ν`, then `dμ/dν ≤ c`, so `klDiv μ ν ≤ log c`. For instance each
component of a uniform mixture of `M` laws has divergence at most `log M` from the mixture. -/
theorem klDiv_le_ofReal_log_of_le_smul [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ≥0} (h : μ ≤ c • ν) : klDiv μ ν ≤ ENNReal.ofReal (log c) := by
  have hac : μ ≪ ν := fun s hs ↦ by simpa [hs] using h s
  have hc : 1 ≤ c := by
    have h1 := h Set.univ
    simp only [measure_univ, smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
    exact_mod_cast h1
  have hllr := ae_llr_le_log_of_le_smul hc h
  have hint := integrable_llr_of_ae_le hac (integrable_const (log c)) hllr
  rw [klDiv_of_ac_of_integrable hac hint]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa using integral_mono_ae hint (integrable_const (log c)) hllr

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

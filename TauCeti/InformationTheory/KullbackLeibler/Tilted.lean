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
# Relative entropy against an exponentially tilted reference

Let `ν` be a probability measure and `f ≥ 0` a measurable potential. The tilted measure
`ν.tilted (-f)` is the Gibbs probability measure `Z⁻¹ e^{-f} ν`, where `Z = ∫ e^{-f} dν` lies in
`(0, 1]`. Changing the reference measure of a relative entropy from `ν` to this Gibbs measure
trades the potential energy `∫ f dμ` against the free energy `-log Z`:
`klDiv μ (ν.tilted (-f)) - log Z = ∫ f dμ + klDiv μ ν` for every probability measure `μ`.

Mathlib's `MeasureTheory.integral_llr_tilted_right` gives the real-valued form of this identity,
under the hypotheses that `f` is `μ`-integrable and both log-likelihood ratios are integrable.
The statement `TauCeti.klDiv_tilted_neg_add_ofReal_neg_log` is the one in `ℝ≥0∞`, for `f ≥ 0`
and with no integrability hypothesis: each side is infinite exactly when the other is. Its two
genuinely new cases are a measure `μ` that is not absolutely continuous with respect to `ν`, and a
potential that is not `μ`-integrable, where the relative entropy against the Gibbs measure has to
be shown infinite. The latter rests on `TauCeti.integrable_llr_of_ae_le`: the negative part of a
log-likelihood ratio between finite measures is always integrable, so an integrable upper bound
makes the ratio integrable.

This is the change-of-reference step behind entropic optimal transport, where `f` is the cost
divided by the temperature and `ν` is the product of the two marginals.

The file also restates Mathlib's `MeasureTheory.integral_llr_tilted_right` and
`MeasureTheory.log_rnDeriv_tilted_left_self` as facts about `klDiv`, for a real-valued potential
of any sign tilting `ν` to `ν.tilted f`: the Gibbs variational identity in `ℝ`, under
integrability hypotheses and finite relative entropy `klDiv μ ν`, and the finiteness of the
relative entropies to and from the tilted measure. These are the facts behind the PAC-Bayesian
Gibbs posterior, the prior tilted by minus the scaled empirical risk.

## Main statements

* `TauCeti.klDiv_tilted_neg_add_ofReal_neg_log`: the change-of-reference identity
  `klDiv μ (ν.tilted (-f)) + ENNReal.ofReal (-log Z) = ∫⁻ x, ENNReal.ofReal (f x) ∂μ + klDiv μ ν`.
* `TauCeti.toReal_klDiv_tilted_right`: the real form
  `(klDiv μ (ν.tilted f)).toReal = (klDiv μ ν).toReal - ∫ f dμ + log ∫ e^f dν`, for a potential
  of any sign that is `μ`-integrable and has `e^f` `ν`-integrable, when `klDiv μ ν ≠ ∞`; then
  `klDiv μ (ν.tilted f)` is finite too (`TauCeti.klDiv_tilted_right_ne_top`). It writes the free
  energy `klDiv μ ν - ∫ f dμ` as `-log Z` plus a relative entropy to the tilted measure, which
  therefore minimises it.
* `TauCeti.klDiv_tilted_left_ne_top`: the tilted measure has finite relative entropy to `ν` when
  the potential is integrable against it.
* `TauCeti.eventually_klDiv_tilted_log_one_add_mul_lt`: reweighting `ν` by a density proportional
  to `1 + t u`, for a bounded `u` with `∫ u dν < ∫ u dμ`, strictly decreases `klDiv μ ν` for every
  small enough `t > 0`; `TauCeti.klDiv_tilted_log_one_add_mul_lt` gives an explicit range of `t`.

The last statement is the first-order step in the proof that one more hidden unit improves a
restricted Boltzmann machine (Le Roux–Bengio): the Gibbs variational identity turns the change of
relative entropy into `log (1 + t ∫ u dν) - ∫ log (1 + t u) dμ`, which is
`t (∫ u dν - ∫ u dμ) + O(t²)`.

## References

* M. Nutz, *Introduction to Entropic Optimal Transport*, lecture notes, Columbia University, 2021,
  for the Gibbs reformulation of entropically regularised transport.
* N. Le Roux and Y. Bengio, *Representational power of restricted Boltzmann machines and deep
  belief networks*, Neural Computation **20** (2008), 1631–1649, Appendix 5.2, for the first-order
  decrease of relative entropy under the reweighting `1 + t u`.
-/

public section

open MeasureTheory Real InformationTheory Filter
open scoped ENNReal Topology

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {f : α → ℝ}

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

/-- Tilting the reference measure `ν` by a potential `f` that is `μ`-integrable, with `exp ∘ f`
`ν`-integrable, keeps the relative entropy of `μ` finite. -/
theorem klDiv_tilted_right_ne_top [IsFiniteMeasure μ] [SigmaFinite ν] (hfμ : Integrable f μ)
    (hfν : Integrable (fun x ↦ exp (f x)) ν) (hμν : klDiv μ ν ≠ ∞) :
    klDiv μ (ν.tilted f) ≠ ∞ := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 hμν
  exact klDiv_ne_top (hac.trans (absolutelyContinuous_tilted hfν))
    (integrable_llr_tilted_right hac hfμ hint hfν)

/-- **The Gibbs variational identity.** For probability measures `μ` and `ν` with
`klDiv μ ν ≠ ∞` and a potential `f` that is `μ`-integrable, with `exp ∘ f` `ν`-integrable, the
relative entropy of `μ` against the tilted measure `ν.tilted f = Z⁻¹ e^f ν`, with
`Z = ∫ e^f dν`, is `klDiv μ ν - ∫ f dμ + log Z`. -/
theorem toReal_klDiv_tilted_right [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfμ : Integrable f μ) (hfν : Integrable (fun x ↦ exp (f x)) ν) (hμν : klDiv μ ν ≠ ∞) :
    (klDiv μ (ν.tilted f)).toReal =
      (klDiv μ ν).toReal - ∫ x, f x ∂μ + log (∫ x, exp (f x) ∂ν) := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 hμν
  have := isProbabilityMeasure_tilted hfν
  rw [toReal_klDiv (hac.trans (absolutelyContinuous_tilted hfν))
    (integrable_llr_tilted_right hac hfμ hint hfν), toReal_klDiv hac hint,
    integral_llr_tilted_right hac hfμ hfν hint]
  simp

/-- The tilted measure `ν.tilted f` has finite relative entropy to `ν` as soon as the potential `f`
is integrable against it. -/
theorem klDiv_tilted_left_ne_top [SigmaFinite ν] (hf : Integrable f (ν.tilted f)) :
    klDiv (ν.tilted f) ν ≠ ∞ := by
  by_cases hfν : Integrable (fun x ↦ exp (f x)) ν
  swap
  · rw [tilted_of_not_integrable hfν]
    exact klDiv_ne_top (Measure.AbsolutelyContinuous.zero ν) integrable_zero_measure
  refine klDiv_ne_top (tilted_absolutelyContinuous ν f)
    ((hf.sub (integrable_const (log (∫ x, exp (f x) ∂ν)))).congr ?_)
  filter_upwards [(tilted_absolutelyContinuous ν f).ae_le (log_rnDeriv_tilted_left_self hfν)]
    with x hx
  rw [llr, hx, Pi.sub_apply]

/-- **Relative entropy decreases under a small reweighting towards a larger mean**, with an
explicit step. Let `μ` and `ν` be probability measures with `klDiv μ ν` finite, and `u` a
`ν`-measurable function with `|u| ≤ C` almost everywhere. Reweighting `ν` by a density
proportional to `1 + t u`, that is tilting it by `log (1 + t u)`, strictly decreases the relative
entropy of `μ` as soon as `0 < t`, `2 t C ≤ 1` and `2 t ∫ u² dμ < ∫ u dμ - ∫ u dν`. -/
theorem klDiv_tilted_log_one_add_mul_lt [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {u : α → ℝ} {C t : ℝ} (hu : AEMeasurable u ν) (huC : ∀ᵐ x ∂ν, |u x| ≤ C)
    (hμν : klDiv μ ν ≠ ∞) (ht : 0 < t) (htC : 2 * t * C ≤ 1)
    (htR : 2 * t * ∫ x, u x ^ 2 ∂μ < ∫ x, u x ∂μ - ∫ x, u x ∂ν) :
    klDiv μ (ν.tilted fun x ↦ log (1 + t * u x)) < klDiv μ ν := by
  obtain ⟨hac, -⟩ := klDiv_ne_top_iff.1 hμν
  have huμ : AEMeasurable u μ := hu.mono_ac hac
  have huCμ : ∀ᵐ x ∂μ, |u x| ≤ C := hac.ae_le huC
  have hiν : Integrable u ν := .of_bound hu.aestronglyMeasurable C huC
  have hiμ : Integrable u μ := .of_bound huμ.aestronglyMeasurable C huCμ
  have hi2μ : Integrable (fun x ↦ u x ^ 2) μ := by
    refine .of_bound (huμ.pow_const 2).aestronglyMeasurable (C ^ 2) ?_
    filter_upwards [huCμ] with x hx
    rw [norm_pow, norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  -- For `|y| ≤ C`, the perturbation `t y` lies in `[-1/2, 1/2]`, where
  -- `t y - 2 (t y)² ≤ log (1 + t y) ≤ t y`.
  have hsmall {y : ℝ} (hy : |y| ≤ C) : |t * y| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos ht]
    nlinarith [mul_le_mul_of_nonneg_left hy ht.le]
  have hlog {y : ℝ} (hy : |y| ≤ C) :
      t * y - 2 * (t * y) ^ 2 ≤ log (1 + t * y) ∧ log (1 + t * y) ≤ t * y := by
    obtain ⟨hy₁, -⟩ := abs_le.1 (hsmall hy)
    have h1 : 0 < 1 + t * y := by linarith
    refine ⟨le_trans ?_ (one_sub_inv_le_log_of_pos h1), log_one_add_le_self (by linarith)⟩
    have : (1 + t * y)⁻¹ ≤ 1 - t * y + 2 * (t * y) ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ h1]
      nlinarith [mul_nonneg (sq_nonneg (t * y)) (by linarith : (0 : ℝ) ≤ 1 + 2 * (t * y))]
    linarith
  have hexp : (fun x ↦ exp (log (1 + t * u x))) =ᵐ[ν] fun x ↦ 1 + t * u x := by
    filter_upwards [huC] with x hx using exp_log (by linarith [(abs_le.1 (hsmall hx)).1])
  have hexpint : Integrable (fun x ↦ exp (log (1 + t * u x))) ν :=
    ((integrable_const 1).add (hiν.const_mul t)).congr hexp.symm
  have hfμ : Integrable (fun x ↦ log (1 + t * u x)) μ := by
    refine .of_bound (aemeasurable_const.add (huμ.const_mul t)).log.aestronglyMeasurable 1 ?_
    filter_upwards [huCμ] with x hx
    obtain ⟨h₁, h₂⟩ := hlog hx
    obtain ⟨h₃, h₄⟩ := abs_le.1 (hsmall hx)
    rw [norm_eq_abs, abs_le]
    constructor <;> nlinarith
  -- By the Gibbs variational identity, the change of relative entropy is
  -- `log (1 + t ∫ u dν) - ∫ log (1 + t u) dμ ≤ t ∫ u dν - t ∫ u dμ + 2 t² ∫ u² dμ < 0`.
  have hupper := (hlog (by simpa using norm_integral_le_of_norm_le_const (μ := ν) (f := u) huC)).2
  have hlower : t * ∫ x, u x ∂μ - 2 * t ^ 2 * ∫ x, u x ^ 2 ∂μ ≤ ∫ x, log (1 + t * u x) ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hiμ.const_mul t) (hi2μ.const_mul _)]
    refine integral_mono_ae ((hiμ.const_mul t).sub (hi2μ.const_mul _)) hfμ ?_
    filter_upwards [huCμ] with x hx
    nlinarith [(hlog hx).1]
  rw [← ENNReal.toReal_lt_toReal (klDiv_tilted_right_ne_top hfμ hexpint hμν) hμν,
    toReal_klDiv_tilted_right hfμ hexpint hμν, integral_congr_ae hexp,
    integral_add (integrable_const 1) (hiν.const_mul t), integral_const, integral_const_mul,
    probReal_univ, one_smul]
  nlinarith

/-- **Relative entropy decreases under a small reweighting towards a larger mean.** Let `μ` and
`ν` be probability measures with `klDiv μ ν` finite, and let `u` be an essentially bounded
function whose mean under `ν` is smaller than its mean under `μ`. Then reweighting `ν` by a
density proportional to `1 + t u`, that is tilting it by `log (1 + t u)`, strictly decreases the
relative entropy of `μ` for every small enough `t > 0`. -/
theorem eventually_klDiv_tilted_log_one_add_mul_lt [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {u : α → ℝ} {C : ℝ} (hu : AEMeasurable u ν)
    (huC : ∀ᵐ x ∂ν, |u x| ≤ C) (hμν : klDiv μ ν ≠ ∞) (h : ∫ x, u x ∂ν < ∫ x, u x ∂μ) :
    ∀ᶠ t in 𝓝[>] 0, klDiv μ (ν.tilted fun x ↦ log (1 + t * u x)) < klDiv μ ν := by
  have hC : 0 ≤ C := by
    obtain ⟨x, hx⟩ := huC.exists
    exact (abs_nonneg _).trans hx
  set R := ∫ x, u x ^ 2 ∂μ
  have ht₀ : 0 < min (1 / (2 * C + 1)) ((∫ x, u x ∂μ - ∫ x, u x ∂ν) / (2 * R + 1)) :=
    lt_min (by positivity) (div_pos (sub_pos.2 h) (by positivity))
  filter_upwards [Ioo_mem_nhdsGT ht₀] with t ⟨ht, htt₀⟩
  have ht₁ : t * (2 * C + 1) < 1 := (lt_div_iff₀ (by positivity)).1 (lt_min_iff.1 htt₀).1
  have ht₂ : t * (2 * R + 1) < ∫ x, u x ∂μ - ∫ x, u x ∂ν :=
    (lt_div_iff₀ (by positivity)).1 (lt_min_iff.1 htt₀).2
  exact klDiv_tilted_log_one_add_mul_lt hu huC hμν ht (by nlinarith) (by nlinarith)

end TauCeti

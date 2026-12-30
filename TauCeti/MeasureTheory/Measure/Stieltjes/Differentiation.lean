/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.Tendsto
import TauCeti.MeasureTheory.Measure.Stieltjes.InverseClock
import TauCeti.Probability.Process.HittingTime.InverseClock

/-!
# Differentiation from the left for Stieltjes measures

Let `f` be a Stieltjes function on a time axis with a least element, and let `h` be locally
integrable for the Stieltjes measure `df`. For `df`-almost every time `t`, the averages of `h` over
the intervals `(s, t]` converge to `h t` as `s` increases to `t`. The intervals lie on one side of
`t` and `df` need not be doubling, so this is not an instance of the differentiation theorem for a
Vitali family given by balls.

The time axis may have gaps. If `p` is the immediate predecessor of `t` then no times increase
strictly to `t`, and the statement is replaced by its discrete form, which holds for every σ-finite
measure (`MeasureTheory.ae_setAverage_Ioc_eq_of_covBy`): for almost every `t` with an immediate
predecessor `p`, the average over `(p, t] = {t}` is `h t`.

It follows that a density for `df` is determined, almost everywhere up to a time `b`, by its
integrals over the intervals `(s, t]` with `t ≤ b`. Let `v` be nondecreasing and right-continuous,
and let `g` have the locally integrable density `h` for `dv`, that is
`g t - g s = ∫ u in (s, t], h u dv` for `s ≤ t`. Then for `dv`-almost every `t` the quotients
`(v t - v s)⁻¹ • (g t - g s)` converge to `h t` as `s` increases to `t`, and the quotient at the
immediate predecessor of `t`, if there is one, equals `h t`.

The proof has two parts. At an atom of `df` the averages converge by continuity of measures. The
other times are reached through the inverse `T x = inf {t | x < f t}` of the clock `f`. It maps
Lebesgue measure, restricted to the levels `x ≥ f ⊥` that `f` exceeds at some time, to `df`. There
the average of `h` over `(s, t]` is a difference quotient of the primitive of `h ∘ T` between `f s`
and `f t`, and Lebesgue's differentiation theorem on the real line applies.

## Main results

* `StieltjesFunction.ae_tendsto_setAverage_Ioc_nhdsLT`: convergence of the averages over `(s, t]`.
* `StieltjesFunction.ae_eq_on_Iic_of_forall_setIntegral_Ioc_eq`: uniqueness of densities.
* `Monotone.ae_tendsto_inv_smul_sub_nhdsLT`, `Monotone.ae_inv_smul_sub_eq_of_covBy`: a function with
  a density `h` for `dv` has the derivative `h` from the left, almost everywhere.

## References

* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter 0, §4, for the inverse of an increasing right-continuous function.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace StieltjesFunction

variable {R : Type*} [ConditionallyCompleteLinearOrder R] [OrderBot R] [TopologicalSpace R]
  [OrderTopology R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The averages over `(s, t]` are difference quotients of a primitive of `h ∘ T` between the levels
`f s` and `f t`. Here `H` is `h ∘ T` on the levels that `f` exceeds. -/
private theorem setAverage_Ioc_eq_slope (f : StieltjesFunction R) {h : R → E}
    (hh : AEStronglyMeasurable h f.toMeasure) {H : ℝ → E}
    (hH : ∀ a b, IntervalIntegrable H volume a b)
    (hHh : ∀ x, f ⊥ ≤ x → hittingAfter f (Ioi x) ⊥ ≠ ⊤ → H x = h (hittingAfter f (Ioi x) ⊥).untopA)
    {s t : R} (hst : s ≤ t) :
    ⨍ u in Ioc s t, h u ∂f.toMeasure = slope (fun x ↦ ∫ y in (0 : ℝ)..x, H y) (f t) (f s) := by
  have hcongr : ∫ x in Ioo (f s) (f t), h (hittingAfter f (Ioi x) ⊥).untopA =
      ∫ x in Ioo (f s) (f t), H x := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ (hHh x ?_ ?_).symm
    · exact (f.mono bot_le).trans hx.1.le
    · exact ne_top_of_le_ne_top WithTop.coe_ne_top (hittingAfter_le_of_mem bot_le hx.2)
  have hint : ∫ u in Ioc s t, h u ∂f.toMeasure =
      (∫ y in (0 : ℝ)..f t, H y) - ∫ y in (0 : ℝ)..f s, H y := calc
    ∫ u in Ioc s t, h u ∂f.toMeasure
      = ∫ x in Ioc (f s) (f t), h (hittingAfter f (Ioi x) ⊥).untopA :=
        f.setIntegral_Ioc_toMeasure_eq_setIntegral_hittingAfter_Ioi hh.restrict
    _ = ∫ x in Ioc (f s) (f t), H x := by
        rw [integral_Ioc_eq_integral_Ioo, hcongr, ← integral_Ioc_eq_integral_Ioo]
    _ = ∫ x in (f s)..(f t), H x := (intervalIntegral.integral_of_le (f.mono hst)).symm
    _ = _ := (intervalIntegral.integral_interval_sub_left (hH _ _) (hH _ _)).symm
  have hmass : f.toMeasure.real (Ioc s t) = f t - f s := by
    rw [measureReal_def, f.toMeasure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 (f.mono hst))]
  rw [setAverage_eq, hint, hmass, slope_comm, slope_def_module]

variable [CompleteSpace E]

/-- Differentiation from the left for a globally integrable function. -/
private theorem ae_tendsto_setAverage_Ioc_nhdsLT_of_integrable (f : StieltjesFunction R) {h : R → E}
    (hh : Integrable h f.toMeasure) :
    ∀ᵐ t ∂f.toMeasure,
      Tendsto (fun s ↦ ⨍ u in Ioc s t, h u ∂f.toMeasure) (𝓝[<] t) (𝓝 (h t)) := by
  have hm := measurable_untopA_hittingAfter_Ioi f ⊥
  set S : Set ℝ := {s | f ⊥ ≤ s ∧ hittingAfter f (Ioi s) ⊥ ≠ ⊤} with hS
  have hSm : MeasurableSet S := measurableSet_Ici.inter
    ((monotone_hittingAfter_Ioi f ⊥).measurable (measurableSet_singleton ⊤)).compl
  set H : ℝ → E := S.indicator fun x ↦ h (hittingAfter f (Ioi x) ⊥).untopA
  have hH : Integrable H := by
    rw [← f.map_hittingAfter_Ioi] at hh
    exact (integrable_indicator_iff hSm).2 ((integrable_map_measure hh.1 hm.aemeasurable).1 hh)
  have hHh (x : ℝ) (h1 : f ⊥ ≤ x) (h2 : hittingAfter f (Ioi x) ⊥ ≠ ⊤) :
      H x = h (hittingAfter f (Ioi x) ⊥).untopA := indicator_of_mem (show x ∈ S from ⟨h1, h2⟩) _
  -- Outside countably many levels, `f` takes its value only once.
  have hC : ∀ᵐ x, ¬ ∃ s t, s ∈ univ ∧ t ∈ univ ∧ s < t ∧ f s = x ∧ f t = x :=
    measure_eq_zero_iff_ae_notMem.1
      ((f.mono.monotoneOn univ).countable_setOfPred_two_preimages.measure_zero volume)
  have hD := LocallyIntegrable.ae_hasDerivAt_integral hH.locallyIntegrable
  filter_upwards [f.ae_apply_of_ae_volume (hD.and hC)] with t ht
  by_cases h0 : f.toMeasure {t} = 0
  · obtain ⟨⟨hd, hinj⟩, hT⟩ := ht h0
    by_cases hp : ∃ p, p ⋖ t
    · obtain ⟨p, hp⟩ := hp
      simp [hp.nhdsLT]
    have hlt {s : R} (hs : s < t) : f s < f t :=
      (f.mono hs.le).lt_of_ne fun he ↦ hinj ⟨s, t, mem_univ _, mem_univ _, hs, he, rfl⟩
    have hlim : Tendsto f (𝓝[<] t) (𝓝[≠] f t) := tendsto_nhdsWithin_iff.2
      ⟨f.tendsto_nhdsLT_of_toMeasure_singleton_eq_zero (not_exists.1 hp) h0,
        eventually_mem_nhdsWithin.mono fun s hs ↦ (hlt hs).ne⟩
    simp only [hHh _ (f.mono bot_le) (hT.trans_ne WithTop.coe_ne_top), hT, WithTop.untopD_coe] at hd
    refine ((hasDerivAt_iff_tendsto_slope.1 (hd 0)).comp hlim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (f.setAverage_Ioc_eq_slope hh.1 (fun a b ↦ hH.intervalIntegrable) hHh (le_of_lt hs)).symm
  · rw [← setAverage_singleton h h0 measure_singleton_lt_top.ne]
    obtain rfl | hbt := eq_bot_or_bot_lt t
    · simp
    · exact hh.integrableOn.tendsto_setAverage_Ioc_nhdsLT hbt (by simp) h0

/-- **Differentiation from the left for Stieltjes measures.** If `h` is locally integrable for the
Stieltjes measure of `f`, then for almost every time `t` the averages of `h` over the intervals
`(s, t]` converge to `h t` as `s` increases to `t`. At a time without earlier times arbitrarily
close to it the statement is void; see `MeasureTheory.ae_setAverage_Ioc_eq_of_covBy`. -/
theorem ae_tendsto_setAverage_Ioc_nhdsLT (f : StieltjesFunction R) {h : R → E}
    (hh : LocallyIntegrable h f.toMeasure) :
    ∀ᵐ t ∂f.toMeasure,
      Tendsto (fun s ↦ ⨍ u in Ioc s t, h u ∂f.toMeasure) (𝓝[<] t) (𝓝 (h t)) := by
  obtain ⟨b, -, hb⟩ := exists_seq_monotone_tendsto_atTop_atTop R
  have key (n : ℕ) := f.ae_tendsto_setAverage_Ioc_nhdsLT_of_integrable
    ((integrable_indicator_iff measurableSet_Icc).2
      (hh.integrableOn_isCompact (isCompact_Icc (a := ⊥) (b := b n))))
  filter_upwards [ae_all_iff.2 key] with t ht
  obtain ⟨n, hn⟩ := (hb.eventually_ge_atTop t).exists
  have h1 : (Icc ⊥ (b n)).indicator h t = h t := indicator_of_mem (by exact ⟨bot_le, hn⟩) _
  refine h1 ▸ (ht n).congr fun s ↦ ?_
  simp only [setAverage_eq]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦
    indicator_of_mem (by exact ⟨bot_le, hu.2.trans hn⟩) _

/-- **Uniqueness of Stieltjes densities.** If two functions are locally integrable for the Stieltjes
measure of `f`, and have the same integral over every interval `(s, t]` with `t ≤ b`, then they are
equal at almost every time `t ≤ b`. -/
theorem ae_eq_on_Iic_of_forall_setIntegral_Ioc_eq (f : StieltjesFunction R) {h h' : R → E} {b : R}
    (hh : LocallyIntegrable h f.toMeasure) (hh' : LocallyIntegrable h' f.toMeasure)
    (hint : ∀ s t, s ≤ t → t ≤ b → ∫ u in Ioc s t, h u ∂f.toMeasure =
      ∫ u in Ioc s t, h' u ∂f.toMeasure) :
    ∀ᵐ t ∂f.toMeasure, t ≤ b → h t = h' t := by
  filter_upwards [f.ae_tendsto_setAverage_Ioc_nhdsLT hh, f.ae_tendsto_setAverage_Ioc_nhdsLT hh',
    ae_setAverage_Ioc_eq_of_covBy (μ := f.toMeasure) h,
    ae_setAverage_Ioc_eq_of_covBy (μ := f.toMeasure) h',
    measure_eq_zero_iff_ae_notMem.1 f.toMeasure_singleton_bot] with t ht ht' hp hp' hbot htb
  by_cases hcov : ∃ p, p ⋖ t
  · obtain ⟨p, hpt⟩ := hcov
    rw [← hp p hpt, ← hp' p hpt, setAverage_eq, setAverage_eq, hint p t hpt.le htb]
  · have : (𝓝[<] t).NeBot := ⟨fun h0 ↦ (nhdsLT_eq_bot_iff.1 h0).elim
      (fun h ↦ hbot (isBot_iff_eq_bot.1 h)) hcov⟩
    refine tendsto_nhds_unique ht (ht'.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [setAverage_eq, setAverage_eq, hint s t (le_of_lt hs) htb]

end StieltjesFunction

namespace Monotone

open TauCeti

variable {ι F : Type*} [ConditionallyCompleteLinearOrder ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f h : ι → F} {v : ι → ℝ}

/-- Let `v` be nondecreasing and right-continuous. If `f` has a density `h` for the Stieltjes
measure of `v`, then at almost every time `t` with an immediate predecessor `p`, the quotient
`(v t - v p)⁻¹ • (f t - f p)` is `h t`. Closed intervals need not be compact. -/
theorem ae_inv_smul_sub_eq_of_covBy {ι : Type*} [LinearOrder ι] [TopologicalSpace ι]
    [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
    [CompleteSpace F] {f h : ι → F} {v : ι → ℝ} (hv : Monotone v) (hv_rc : IsRightContinuous v)
    (hf : ∀ s t, s ≤ t → ∫ u in Ioc s t, h u ∂stieltjesMeasureOfMono v = f t - f s) :
    ∀ᵐ t ∂stieltjesMeasureOfMono v, ∀ p, p ⋖ t → (v t - v p)⁻¹ • (f t - f p) = h t := by
  filter_upwards [ae_setAverage_Ioc_eq_of_covBy (μ := stieltjesMeasureOfMono v) h] with t ht p hp
  have hmass : (stieltjesMeasureOfMono v).real (Ioc p t) = v t - v p := by
    rw [hp.Ioc_eq, measureReal_def, hv.stieltjesMeasureOfMono_singleton_of_covBy hv_rc hp,
      ENNReal.toReal_ofReal (sub_nonneg.2 (hv hp.le))]
  rw [← ht p hp, setAverage_eq, hf p t hp.le, hmass]

/-- If `f` has a density for the Stieltjes measure of `v`, its difference quotients are averages. -/
private theorem setAverage_Ioc_eq_inv_smul_sub (hv : Monotone v) (hv_rc : IsRightContinuous v)
    (hf : ∀ s t, s ≤ t → ∫ u in Ioc s t, h u ∂stieltjesMeasureOfMono v = f t - f s) {s t : ι}
    (hst : s ≤ t) :
    ⨍ u in Ioc s t, h u ∂stieltjesMeasureOfMono v = (v t - v s)⁻¹ • (f t - f s) := by
  rw [setAverage_eq, hf s t hst, hv.measureReal_stieltjesMeasureOfMono_Ioc hv_rc hst]

/-- **Derivative from the left with respect to a clock.** Let `v` be nondecreasing and
right-continuous. If `f` has a locally integrable density `h` for the Stieltjes measure of `v`, then
at almost every time `t` the quotients `(v t - v s)⁻¹ • (f t - f s)` converge to `h t` as `s`
increases to `t`. -/
theorem ae_tendsto_inv_smul_sub_nhdsLT [OrderBot ι] [CompleteSpace F] (hv : Monotone v)
    (hv_rc : IsRightContinuous v) (hh : LocallyIntegrable h (stieltjesMeasureOfMono v))
    (hf : ∀ s t, s ≤ t → ∫ u in Ioc s t, h u ∂stieltjesMeasureOfMono v = f t - f s) :
    ∀ᵐ t ∂stieltjesMeasureOfMono v,
      Tendsto (fun s ↦ (v t - v s)⁻¹ • (f t - f s)) (𝓝[<] t) (𝓝 (h t)) := by
  have h1 := hv.stieltjesMeasureOfMono_eq_toMeasure hv_rc
  have h2 := (StieltjesFunction.ofMonotone hv hv_rc).ae_tendsto_setAverage_Ioc_nhdsLT (h1 ▸ hh)
  rw [← h1] at h2
  filter_upwards [h2] with t ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hv.setAverage_Ioc_eq_inv_smul_sub hv_rc hf (le_of_lt hs)

end Monotone

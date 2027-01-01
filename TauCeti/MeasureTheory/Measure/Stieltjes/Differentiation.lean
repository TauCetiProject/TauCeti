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

Let `f` be a Stieltjes function on a time axis which is a conditionally complete linear order with a
second-countable order topology, for instance `ℝ` or `ℝ≥0`, and let `h` have values in a Banach
space and be locally integrable for the Stieltjes measure `df`. For `df`-almost every time `t`, the
averages of `h` over the intervals `(s, t]` converge to `h t` as `s` increases to `t`. The intervals
lie on one side of `t` and `df` need not be doubling, so this is not an instance of the
differentiation theorem for a Vitali family given by balls.

The time axis may have gaps. If `p` is the immediate predecessor of `t` then no times increase
strictly to `t`, and the statement is replaced by its discrete form, which holds for every σ-finite
measure (`MeasureTheory.ae_setAverage_Ioc_eq_of_covBy`): for almost every `t` with an immediate
predecessor `p`, the average over `(p, t] = {t}` is `h t`.

It follows that a density is a derivative from the left. Let `v` be nondecreasing and
right-continuous, and let `g` have the locally integrable density `h` for `dv`, that is
`g t - g s = ∫ u in (s, t], h u dv` for `s ≤ t`. Then for `dv`-almost every `t` the quotients
`(v t - v s)⁻¹ • (g t - g s)` converge to `h t` as `s` increases to `t`, and the quotient at the
immediate predecessor of `t`, if there is one, equals `h t`. So `h` can be computed from `g` and `v`
along any times which approximate `t` from the left, and equal its predecessor if there is one.

The proof has two parts. At an atom of `df` the averages converge by continuity of measures. The
other times are considered in an interval `(a, b]`, and reached through the inverse `T x = inf {t ≥
a | x < f t}` of the clock `f`. It maps Lebesgue measure on the levels in `(f a, f b]` to the
restriction of `df` to `(a, b]`. There the average of `h` over `(s, t]` is a difference quotient of
the primitive of `h ∘ T` between `f s` and `f t`, and Lebesgue's differentiation theorem on the real
line applies.

## Main results

* `StieltjesFunction.ae_tendsto_setAverage_Ioc_nhdsLT`: convergence of the averages over `(s, t]`.
* `StieltjesFunction.ae_tendsto_setAverage_Ioc_nhdsLT_of_integrableOn`: the same convergence at the
  times of an interval `(a, b]`, for a function which is only integrable on this interval.
* `Monotone.ae_tendsto_inv_smul_sub_nhdsLT`, `Monotone.ae_inv_smul_sub_eq_of_covBy`: a function with
  a density `h` for `dv` has the derivative `h` from the left, almost everywhere.
* `Monotone.ae_tendsto_inv_smul_sub_of_tendsto_nhdsLT`: at almost every time, the density is the
  limit of the difference quotients along given approximating times. These approximate every
  non-minimal time from the left, and are eventually equal to its immediate predecessor if there is
  one.

## References

* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter 0, §4, for the inverse of an increasing right-continuous function.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace StieltjesFunction

variable {R : Type*} [ConditionallyCompleteLinearOrder R] [TopologicalSpace R]
  [OrderTopology R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For `a ≤ s ≤ t ≤ b`, the average over `(s, t]` is the difference quotient of a primitive of
`h ∘ T` between the levels `f s` and `f t`. Here `T` is the inverse of `f` started at `a`, and `H`
is `h ∘ T` on the levels in `(f a, f b]`. -/
private theorem setAverage_Ioc_eq_slope [Nonempty R] (f : StieltjesFunction R) {h : R → E}
    {a b : R} (hh : IntegrableOn h (Ioc a b) f.toMeasure) {H : ℝ → E} (hH : Integrable H)
    (hHh : ∀ x ∈ Ioc (f a) (f b), H x = h (hittingAfter f (Ioi x) a).untopA)
    {s t : R} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    ⨍ u in Ioc s t, h u ∂f.toMeasure = slope (fun x ↦ ∫ y in (0 : ℝ)..x, H y) (f t) (f s) := by
  have hint : ∫ u in Ioc s t, h u ∂f.toMeasure =
      (∫ y in (0 : ℝ)..f t, H y) - ∫ y in (0 : ℝ)..f s, H y := calc
    ∫ u in Ioc s t, h u ∂f.toMeasure
      = ∫ x in Ioc (f s) (f t), h (hittingAfter f (Ioi x) a).untopA :=
        f.setIntegral_Ioc_toMeasure_eq_setIntegral_hittingAfter_Ioi has
          (hh.mono_set (Ioc_subset_Ioc has htb)).1
    _ = ∫ x in Ioc (f s) (f t), H x := setIntegral_congr_fun measurableSet_Ioc fun x hx ↦
        (hHh x (Ioc_subset_Ioc (f.mono has) (f.mono htb) hx)).symm
    _ = ∫ x in (f s)..(f t), H x := (intervalIntegral.integral_of_le (f.mono hst)).symm
    _ = _ := (intervalIntegral.integral_interval_sub_left hH.intervalIntegrable
        hH.intervalIntegrable).symm
  have hmass : f.toMeasure.real (Ioc s t) = f t - f s := by
    rw [measureReal_def, f.toMeasure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 (f.mono hst))]
  rw [setAverage_eq, hint, hmass, slope_comm, slope_def_module]

variable [CompleteSpace E]

/-- **Differentiation from the left on an interval.** If `h` has values in a Banach space and is
integrable on `(a, b]` for the Stieltjes measure of `f`, then for almost every time `t` in `(a, b]`
the averages of `h` over the intervals `(s, t]` converge to `h t` as `s` increases to `t`. Nothing
is assumed on `h` outside `(a, b]`. -/
theorem ae_tendsto_setAverage_Ioc_nhdsLT_of_integrableOn (f : StieltjesFunction R)
    {h : R → E} {a b : R} (hh : IntegrableOn h (Ioc a b) f.toMeasure) :
    ∀ᵐ t ∂f.toMeasure, t ∈ Ioc a b →
      Tendsto (fun s ↦ ⨍ u in Ioc s t, h u ∂f.toMeasure) (𝓝[<] t) (𝓝 (h t)) := by
  have : Nonempty R := ⟨a⟩
  have hm := measurable_untopA_hittingAfter_Ioi f a
  set H : ℝ → E := (Ioc (f a) (f b)).indicator fun x ↦ h (hittingAfter f (Ioi x) a).untopA
  have hH : Integrable H := by
    have hh' := hh
    rw [IntegrableOn, ← f.map_restrict_Ioc_hittingAfter_Ioi le_rfl] at hh'
    exact (integrable_indicator_iff measurableSet_Ioc).2
      ((integrable_map_measure hh'.1 hm.aemeasurable).1 hh')
  have hHh (x : ℝ) (hx : x ∈ Ioc (f a) (f b)) : H x = h (hittingAfter f (Ioi x) a).untopA :=
    indicator_of_mem hx _
  -- Outside countably many levels, `f` takes its value only once.
  have hC : ∀ᵐ x, ¬ ∃ s t, s ∈ univ ∧ t ∈ univ ∧ s < t ∧ f s = x ∧ f t = x :=
    measure_eq_zero_iff_ae_notMem.1
      ((f.mono.monotoneOn univ).countable_setOfPred_two_preimages.measure_zero volume)
  have hD := LocallyIntegrable.ae_hasDerivAt_integral hH.locallyIntegrable
  filter_upwards [f.ae_apply_of_ae_volume a (hD.and hC)] with t ht hab
  by_cases h0 : f.toMeasure {t} = 0
  · obtain ⟨⟨hd, hinj⟩, hT⟩ := ht hab.1 h0
    have hlt {s : R} (hs : s < t) : f s < f t :=
      (f.mono hs.le).lt_of_ne fun he ↦ hinj ⟨s, t, mem_univ _, mem_univ _, hs, he, rfl⟩
    have hlim : Tendsto f (𝓝[<] t) (𝓝[≠] f t) := tendsto_nhdsWithin_iff.2
      ⟨f.tendsto_nhdsLT_of_toMeasure_singleton_eq_zero h0,
        eventually_mem_nhdsWithin.mono fun s hs ↦ (hlt hs).ne⟩
    simp only [hHh _ ⟨hlt hab.1, f.mono hab.2⟩, hT, WithTop.untopD_coe] at hd
    refine ((hasDerivAt_iff_tendsto_slope.1 (hd 0)).comp hlim).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hab.1] with s hs
    exact (f.setAverage_Ioc_eq_slope hh hH hHh hs.1.le hs.2.le hab.2).symm
  · rw [← setAverage_singleton h h0 measure_singleton_lt_top.ne]
    exact (hh.mono_set (Ioc_subset_Ioc_right hab.2)).tendsto_setAverage_Ioc_nhdsLT hab.1
      (by simp) h0

/-- **Differentiation from the left for Stieltjes measures.** If `h` has values in a Banach space
and is locally integrable for the Stieltjes measure of `f`, then for almost every time `t` the
averages of `h` over the intervals `(s, t]` converge to `h t` as `s` increases to `t`. The time axis
need not have a least element. At a time without earlier times arbitrarily close to it the statement
is void; see `MeasureTheory.ae_setAverage_Ioc_eq_of_covBy`. -/
theorem ae_tendsto_setAverage_Ioc_nhdsLT (f : StieltjesFunction R) {h : R → E}
    (hh : LocallyIntegrable h f.toMeasure) :
    ∀ᵐ t ∂f.toMeasure,
      Tendsto (fun s ↦ ⨍ u in Ioc s t, h u ∂f.toMeasure) (𝓝[<] t) (𝓝 (h t)) := by
  cases isEmpty_or_nonempty R
  · exact .of_forall isEmptyElim
  obtain ⟨a, b, -, hab⟩ := TauCeti.exists_monotone_Ioc_iUnion_eq_compl_botSet (R := R)
  filter_upwards [ae_all_iff.2 fun n ↦ f.ae_tendsto_setAverage_Ioc_nhdsLT_of_integrableOn
      ((hh.integrableOn_isCompact (isCompact_Icc (a := a n) (b := b n))).mono_set
        Ioc_subset_Icc_self),
    measure_eq_zero_iff_ae_notMem.1 f.toMeasure_botSet] with t ht hbot
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hab.ge hbot)
  exact ht n hn

end StieltjesFunction

namespace Monotone

open TauCeti

variable {ι F : Type*} [ConditionallyCompleteLinearOrder ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f h : ι → F} {v : ι → ℝ}

/-- Let `v` be nondecreasing and right-continuous, and let `f` and `h` have values in a Banach
space. If the jumps of `f` over the gaps `(p, t] = {t}` of the time axis are the integrals of `h`
for the Stieltjes measure of `v`, as when `h` is a density of `f`, then at almost every time `t`
with an immediate predecessor `p`, the quotient `(v t - v p)⁻¹ • (f t - f p)` is `h t`. Closed
intervals need not be compact. -/
theorem ae_inv_smul_sub_eq_of_covBy {ι : Type*} [LinearOrder ι] [TopologicalSpace ι]
    [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
    [CompleteSpace F] {f h : ι → F} {v : ι → ℝ} (hv : Monotone v) (hv_rc : IsRightContinuous v)
    (hf : ∀ p t, p ⋖ t → ∫ u in Ioc p t, h u ∂stieltjesMeasureOfMono v = f t - f p) :
    ∀ᵐ t ∂stieltjesMeasureOfMono v, ∀ p, p ⋖ t → (v t - v p)⁻¹ • (f t - f p) = h t := by
  filter_upwards [ae_setAverage_Ioc_eq_of_covBy (μ := stieltjesMeasureOfMono v) h] with t ht p hp
  have hmass : (stieltjesMeasureOfMono v).real (Ioc p t) = v t - v p := by
    rw [hp.Ioc_eq, measureReal_def, hv.stieltjesMeasureOfMono_singleton_of_covBy hv_rc hp,
      ENNReal.toReal_ofReal (sub_nonneg.2 (hv hp.le))]
  rw [← ht p hp, setAverage_eq, hf p t hp, hmass]

/-- If `f` has a density for the Stieltjes measure of `v`, its difference quotients are averages. -/
private theorem setAverage_Ioc_eq_inv_smul_sub (hv : Monotone v) (hv_rc : IsRightContinuous v)
    (hf : ∀ s t, s ≤ t → ∫ u in Ioc s t, h u ∂stieltjesMeasureOfMono v = f t - f s) {s t : ι}
    (hst : s ≤ t) :
    ⨍ u in Ioc s t, h u ∂stieltjesMeasureOfMono v = (v t - v s)⁻¹ • (f t - f s) := by
  rw [setAverage_eq, hf s t hst, hv.measureReal_stieltjesMeasureOfMono_Ioc hv_rc hst]

/-- **Derivative from the left with respect to a clock.** Let `v` be nondecreasing and
right-continuous, and let `f` have values in a Banach space. If `f` has a locally integrable density
`h` for the Stieltjes measure of `v`, then at almost every time `t` the quotients
`(v t - v s)⁻¹ • (f t - f s)` converge to `h t` as `s` increases to `t`. -/
theorem ae_tendsto_inv_smul_sub_nhdsLT [CompleteSpace F] (hv : Monotone v)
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

/-- **A density as a limit of difference quotients along approximating times.** Let `v` be
nondecreasing and right-continuous, and let `f` have values in a Banach space and a locally
integrable density `h` for the Stieltjes measure of `v`. Let `p n t` be times approximating `t`
along a filter: `p n t` is eventually the immediate predecessor of `t` if there is one, and it
converges to `t` strictly from the left if `t` is not minimal and has no predecessor. Then at almost
every time `t` the quotients `(v t - v (p n t))⁻¹ • (f t - f (p n t))` converge to `h t`. Nothing is
assumed at the initial time, if there is one: it has no mass. -/
theorem ae_tendsto_inv_smul_sub_of_tendsto_nhdsLT [CompleteSpace F] (hv : Monotone v)
    (hv_rc : IsRightContinuous v) (hh : LocallyIntegrable h (stieltjesMeasureOfMono v))
    (hf : ∀ s t, s ≤ t → ∫ u in Ioc s t, h u ∂stieltjesMeasureOfMono v = f t - f s)
    {α : Type*} {l : Filter α} {p : α → ι → ι} (hp : ∀ q t, q ⋖ t → ∀ᶠ n in l, p n t = q)
    (hp' : ∀ t, ¬ IsMin t → (∀ q, ¬ q ⋖ t) → Tendsto (p · t) l (𝓝[<] t)) :
    ∀ᵐ t ∂stieltjesMeasureOfMono v,
      Tendsto (fun n ↦ (v t - v (p n t))⁻¹ • (f t - f (p n t))) l (𝓝 (h t)) := by
  filter_upwards [hv.ae_tendsto_inv_smul_sub_nhdsLT hv_rc hh hf,
    hv.ae_inv_smul_sub_eq_of_covBy hv_rc fun q t hq ↦ hf q t hq.le,
    measure_eq_zero_iff_ae_notMem.1 (stieltjesMeasureOfMono_botSet v)] with t ht htp hbot
  by_cases hcov : ∃ q, q ⋖ t
  · obtain ⟨q, hq⟩ := hcov
    refine tendsto_const_nhds.congr' ((hp q t hq).mono fun n hn ↦ ?_)
    simp only [hn, htp q hq]
  · exact ht.comp (hp' t (fun hmin ↦ hbot hmin.isBot) (not_exists.1 hcov))

end Monotone

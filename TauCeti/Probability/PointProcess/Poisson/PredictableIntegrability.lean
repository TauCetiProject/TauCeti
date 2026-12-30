/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Filtered
import TauCeti.MeasureTheory.Function.L1Space.TruncatedNorm
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.Process.Predictable.Field

/-!
# Integrability of predictable integrands against a Poisson random measure

Let `N` be a Poisson random measure on `ℝ≥0 × E` of intensity `ds ⊗ ν` relative to a filtration
`ℱ`, with `ν` σ-finite, and let `h` be a predictable integrand with values in a normed group. By the
compensation formula, `h` is almost surely integrable against `N` if `𝔼 ∫ ‖h‖ ds dν < ∞`. This
assumption is too strong for the integrands of stochastic calculus: a solution of a stochastic
differential equation need not have moments, and finitely many large jumps can always be summed.

This file proves the criterion without moments. Almost surely, for all times `t` at once, `h` is
integrable against `N` over `(0, t] × U` as soon as

`∫_{(0,t] × U} min (‖h‖, 1) ds dν < ∞`.

For a deterministic integrand this is one half of the integrability dichotomy
`TauCeti.Probability.IsPoissonRandomMeasure.integrable_dichotomy`. For a predictable one the
condition depends on the sample point, and it is imposed on the sample points one by one. In
particular every predictable integrand is almost surely integrable over `(0, t] × U` if `ν U < ∞`.

If the truncated integral has a finite mean, then the part of `h` of norm at most `1` is integrable
by the compensation formula, and `N` gives a finite mass to the set where `‖h‖ > 1`. The masses of
the sets where `‖h‖ > n + 1` are then natural numbers which decrease to `0`, so one of them is `0`,
and `h` is bounded almost everywhere for `N`. In general, `h` is switched off when its truncated
integral exceeds a level, which can be done without looking into the future.

## Main results

The following are in the namespace `TauCeti.Probability.IsFilteredPoissonRandomMeasure`.

* `ae_integrable_of_lintegral_min_ne_top`: if `𝔼 ∫ min (‖h‖, 1) ds dν < ∞`, then `h` is almost
  surely integrable against `N`.
* `ae_forall_integrableOn_of_lintegral_min_lt_top`: almost surely, for every `t` with
  `∫_{(0,t] × U} min (‖h‖, 1) ds dν < ∞`, the integrand `h` is integrable over `(0, t] × U` against
  `N`.
* `ae_forall_integrableOn`: the case `ν U < ∞`.

## References

* J. Poisat, *Lecture notes on jump processes*, Université Paris-Dauphine, 2023, §5.
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Proposition 12.1, for deterministic integrands.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

/-- Let `min (‖f‖, 1)` be integrable. If the masses of the sets where `‖f‖ > n + 1` are natural
numbers, then `f` is integrable. -/
private theorem integrable_of_integrable_min_norm_one {X G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup G] {μ : Measure X} {f : X → G} (hf : StronglyMeasurable f)
    (hint : Integrable (fun x ↦ min ‖f x‖ 1) μ)
    (hnat : ∀ n : ℕ, μ {x | (n : ℝ) + 1 < ‖f x‖} < ∞ → ∃ m : ℕ, μ {x | (n : ℝ) + 1 < ‖f x‖} = m) :
    Integrable f μ := by
  let S (n : ℕ) : Set X := {x | (n : ℝ) + 1 < ‖f x‖}
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_lt measurable_const hf.norm.measurable
  have hanti : Antitone S := fun m n hmn x (hx : (n : ℝ) + 1 < ‖f x‖) ↦
    (add_le_add_left (Nat.cast_le.2 hmn) 1).trans_lt hx
  have hSfin (n : ℕ) : μ (S n) < ∞ := by
    have hsub : S n ⊆ {x | 1 ≤ min ‖f x‖ 1} := fun x (hx : (n : ℝ) + 1 < ‖f x‖) ↦ by
      have h1 : 1 ≤ ‖f x‖ := by linarith [n.cast_nonneg (α := ℝ)]
      exact le_min h1 le_rfl
    exact (measure_mono hsub).trans_lt (hint.measure_ge_lt_top one_pos)
  -- The masses of the sets `S n` decrease to `0`, so one of them is less than `1`, hence `0`.
  have hlim : Tendsto (μ ∘ S) atTop (𝓝 0) := by
    have hempty : ⋂ n, S n = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_ge ‖f x‖
      have hxn : (n : ℝ) + 1 < ‖f x‖ := mem_iInter.1 hx n
      linarith
    simpa only [hempty, measure_empty] using
      tendsto_measure_iInter_atTop (fun n ↦ (hS n).nullMeasurableSet) hanti ⟨0, (hSfin 0).ne⟩
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const one_pos).exists
  obtain ⟨m, hm⟩ := hnat n (hSfin n)
  have hSn : μ (S n) = 0 := by
    rw [Function.comp_apply, hm, Nat.cast_lt_one] at hn
    rw [hm, hn, Nat.cast_zero]
  -- So `‖f‖ ≤ n + 1` almost everywhere, and then `‖f‖ ≤ (n + 1) min (‖f‖, 1)`.
  refine (hint.const_mul ((n : ℝ) + 1)).mono' hf.aestronglyMeasurable ?_
  have hbdd : ∀ᵐ x ∂μ, ‖f x‖ ≤ (n : ℝ) + 1 := by simpa only [ae_iff, not_le] using hSn
  filter_upwards [hbdd] with x hx
  rcases le_total ‖f x‖ 1 with h1 | h1
  · rw [min_eq_left h1]
    nlinarith [norm_nonneg (f x), n.cast_nonneg (α := ℝ)]
  · rwa [min_eq_right h1, mul_one]

namespace IsFilteredPoissonRandomMeasure

variable {Ω E G : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] [NormedAddCommGroup G]
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}
  [SigmaFinite ν] {h : ℝ≥0 → Ω → E → G} {U : Set E}

/-- Let `N` be a Poisson random measure relative to `ℱ` whose mark measure `ν` is σ-finite, and let
`h` be predictable with `𝔼 ∫ min (‖h‖, 1) ds dν < ∞`. Then `h` is almost surely integrable against
`N`. -/
theorem ae_integrable_of_lintegral_min_ne_top (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hh : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ h p.1.1 p.1.2 p.2)
    (hfin : ∫⁻ ω, ∫⁻ p, min ‖h p.1 ω p.2‖ₑ 1 ∂(nnvolume.prod ν) ∂P ≠ ∞) :
    ∀ᵐ ω ∂P, Integrable (fun p ↦ h p.1 ω p.2) (N ω) := by
  have hm : StronglyMeasurable fun q : Ω × (ℝ≥0 × E) ↦ h q.2.1 q.1 q.2.2 :=
    hh.comp_measurable ℱ.measurable_prodMk_predictable_prod
  -- The truncated norm is integrable by the compensation formula.
  have hmin := hN.ae_integrableOn_of_stronglyMeasurable_predictable (K := univ)
    (h := fun s ω z ↦ min ‖h s ω z‖ 1)
    ((hh.norm.measurable.min measurable_const).stronglyMeasurable) .univ
    (by simpa only [Measure.restrict_univ, eNorm_min_norm_one] using hfin)
  have hnat (n : ℕ) := hN.isPoissonRandomMeasure.ae_exists_apply_prodMk_preimage_eq_natCast
    (C := {q : Ω × (ℝ≥0 × E) | (n : ℝ) + 1 < ‖h q.2.1 q.1 q.2.2‖})
    (measurableSet_lt measurable_const hm.norm.measurable)
  filter_upwards [hmin, ae_all_iff.2 hnat] with ω h1 h2
  exact integrable_of_integrable_min_norm_one (hm.comp_measurable measurable_prodMk_left)
    (integrableOn_univ.1 h1) h2

open Classical in
/-- Let `h` be predictable, and let `g` be a predictable field with `g² = min (‖h‖, 1)`. If `h` is
switched off after the time `n`, and when the energy of `g` exceeds `c`, then it is almost surely
integrable against `N`. -/
private theorem ae_integrable_ite_fieldEnergy_le (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hh : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ h p.1.1 p.1.2 p.2) {g : ℝ≥0 → E → Ω → ℝ}
    (hg : IsPredictableField ℱ g) (hgh : ∀ s z ω, ‖g s z ω‖ₑ ^ 2 = min ‖h s ω z‖ₑ 1) (c n : ℕ) :
    ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × E ↦
      if p.1 ∈ Ioc 0 (n : ℝ≥0) ∧ ν.fieldEnergy g p.1 ω ≤ c then h p.1 ω p.2 else 0) (N ω) := by
  have := hN.isProbabilityMeasure
  refine hN.ae_integrable_of_lintegral_min_ne_top (h := fun s ω z ↦
    if s ∈ Ioc 0 (n : ℝ≥0) ∧ ν.fieldEnergy g s ω ≤ c then h s ω z else 0) ?_ ?_
  · have hS : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω |
        p.1 ∈ Ioc 0 (n : ℝ≥0) ∧ ν.fieldEnergy g p.1 p.2 ≤ c} :=
      (ℱ.measurable_fst_predictable measurableSet_Ioc).inter
        (hg.measurable_uncurry_fieldEnergy measurableSet_Iic)
    exact hh.ite (measurable_fst hS) stronglyMeasurable_const
  · -- The truncated integral of the new integrand is at most the energy of the cutoff of `g`.
    refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top c)
      ((lintegral_mono fun ω ↦ ?_).trans_eq (by simp : ∫⁻ _, (c : ℝ≥0∞) ∂P = c))
    refine le_trans ?_ (Measure.fieldEnergy_fieldEnergyCutoff_le (ν := ν) (T := n)
      (hg.measurable_section ω).aemeasurable c)
    rw [Measure.fieldEnergy_def, timeMeasure_eq_nnvolume_restrict,
      Measure.restrict_prod_eq_prod_univ, ← lintegral_indicator (measurableSet_Ioc.prod .univ)]
    refine lintegral_mono fun p ↦ ?_
    by_cases h1 : p.1 ∈ Ioc 0 (n : ℝ≥0) <;> by_cases h2 : ν.fieldEnergy g p.1 ω ≤ c <;>
      simp [h1, h2, hgh, Measure.fieldEnergyCutoff_apply, -mem_Ioc]

/-- Let `N` be a Poisson random measure relative to `ℱ` whose mark measure `ν` is σ-finite, let `h`
be predictable and `U` a measurable set of marks. Almost surely, for every time `t` with
`∫_{(0,t] × U} min (‖h‖, 1) ds dν < ∞`, the integrand `h` is integrable over `(0, t] × U` against
`N`. Neither the truncated integral nor `h` needs to have a finite mean. -/
theorem ae_forall_integrableOn_of_lintegral_min_lt_top (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hh : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ h p.1.1 p.1.2 p.2) (hU : MeasurableSet U) :
    ∀ᵐ ω ∂P, ∀ t, ∫⁻ p in Ioc 0 t ×ˢ U, min ‖h p.1 ω p.2‖ₑ 1 ∂(nnvolume.prod ν) < ∞ →
      IntegrableOn (fun p ↦ h p.1 ω p.2) (Ioc 0 t ×ˢ U) (N ω) := by
  classical
  -- The energy of `g = √(min (‖1_U h‖, 1))` is the truncated integral of `h` over `(0, t] × U`.
  let g : ℝ≥0 → E → Ω → ℝ := fun s z ω ↦ √(min ‖U.indicator (h s ω) z‖ 1)
  have hUh : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ U.indicator (h p.1.1 p.1.2) p.2 :=
    hh.indicator (measurable_snd hU)
  have hg : IsPredictableField ℱ g :=
    isPredictableField_iff.2 (hUh.norm.measurable.min measurable_const).sqrt
  have hgsq (s : ℝ≥0) (z : E) (ω : Ω) :
      ‖g s z ω‖ₑ ^ 2 = min ‖U.indicator (h s ω) z‖ₑ 1 := by
    rw [← eNorm_pow, Real.sq_sqrt (by positivity), eNorm_min_norm_one]
  have hgE (t : ℝ≥0) (ω : Ω) : ν.fieldEnergy g t ω =
      ∫⁻ p in Ioc 0 t ×ˢ U, min ‖h p.1 ω p.2‖ₑ 1 ∂(nnvolume.prod ν) := by
    have hind (p : ℝ≥0 × E) : min ‖U.indicator (h p.1 ω) p.2‖ₑ 1 =
        (univ ×ˢ U).indicator (fun p ↦ min ‖h p.1 ω p.2‖ₑ 1) p := by
      by_cases hp : p.2 ∈ U <;> simp [hp]
    simp only [Measure.fieldEnergy_def, timeMeasure_eq_nnvolume_restrict,
      Measure.restrict_prod_eq_prod_univ, hgsq, hind]
    rw [setLIntegral_indicator (MeasurableSet.univ.prod hU), prod_inter_prod, univ_inter,
      inter_univ]
  -- Switch `1_U h` off after the time `n`, and when its truncated integral exceeds `c`.
  filter_upwards [ae_all_iff.2 fun c : ℕ ↦ ae_all_iff.2 fun n : ℕ ↦
    hN.ae_integrable_ite_fieldEnergy_le (h := fun s ω ↦ U.indicator (h s ω)) hUh hg hgsq c n]
    with ω hω t ht
  rw [← hgE] at ht
  obtain ⟨c, hc⟩ := ENNReal.exists_nat_gt ht.ne
  obtain ⟨n, hn⟩ := exists_nat_ge t
  refine (hω c n).integrableOn.congr_fun (fun p hp ↦ ?_) (measurableSet_Ioc.prod hU)
  have hp' : p.1 ∈ Ioc 0 (n : ℝ≥0) ∧ ν.fieldEnergy g p.1 ω ≤ c :=
    ⟨⟨hp.1.1, hp.1.2.trans hn⟩, (ν.monotone_fieldEnergy g ω hp.1.2).trans hc.le⟩
  simp only [ite_eq_left hp', indicator_of_mem hp.2]

/-- Let `N` be a Poisson random measure relative to `ℱ` whose mark measure `ν` is σ-finite, and let
`U` be a measurable set of marks with `ν U < ∞`. Then every predictable `h` is almost surely
integrable over `(0, t] × U` against `N`, for all times `t` at once. -/
theorem ae_forall_integrableOn (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hh : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ h p.1.1 p.1.2 p.2) (hU : MeasurableSet U) (hνU : ν U ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun p ↦ h p.1 ω p.2) (Ioc 0 t ×ˢ U) (N ω) := by
  filter_upwards [hN.ae_forall_integrableOn_of_lintegral_min_lt_top hh hU] with ω hω t
  refine hω t ((lintegral_mono fun p ↦ min_le_right _ _).trans_lt ?_)
  rw [setLIntegral_one, Measure.nnvolume_prod_Ioc]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hνU.lt_top

end IsFilteredPoissonRandomMeasure

end TauCeti.Probability

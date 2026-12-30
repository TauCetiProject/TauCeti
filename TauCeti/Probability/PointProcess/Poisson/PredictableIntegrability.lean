/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Filtered
import TauCeti.Analysis.Normed.Group.ENorm
import TauCeti.MeasureTheory.Function.L1Space.TruncatedNorm
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.Process.Predictable.Field

/-!
# Integrability of random integrands against a Poisson random measure

Let `N` be a Poisson random measure on `ℝ≥0 × E` of intensity `ds ⊗ ν` relative to a filtration
`ℱ`, with `ν` σ-finite, and let `h` be an integrand with values in a seminormed group. It is assumed
to be strongly predictable, that is, strongly measurable for the product of the predictable
σ-algebra on `ℝ≥0 × Ω` with the σ-algebra of `E`. By the compensation formula, `h` is almost surely
integrable against `N` if `𝔼 ∫ ‖h‖ ds dν < ∞`. This assumption is too strong for the integrands of
stochastic calculus: a solution of a stochastic differential equation need not have moments, and
finitely many large jumps can always be summed.

This file proves the criterion without moments. Almost surely, for all times `t` at once, `h` is
integrable against `N` over `(0, t] × U`, for a measurable set `U` of marks, as soon as

`∫_{(0,t] × U} min (‖h‖, 1) ds dν < ∞`.

For a deterministic integrand this is one half of the integrability dichotomy
`TauCeti.Probability.IsPoissonRandomMeasure.integrable_dichotomy`. For a random one the condition
depends on the sample point, and it is imposed on the sample points one by one. Only `1_U h` has to
be strongly predictable; nothing is assumed about `h` at the marks outside `U`.

If `ν U < ∞`, then neither the filtration nor the σ-finiteness of `ν` is needed: `h` is almost
surely integrable over `(0, t] × U` as soon as `1_U h` is jointly strongly measurable. The same
holds for a Poisson random measure on any measurable space and a set of finite intensity.

All of this rests on one observation. If `min (‖h‖, 1)` is almost surely integrable against `N`,
then almost surely `N` gives finite masses to the sets where `‖h‖ > n + 1`. These masses are almost
surely natural numbers, and they decrease to `0`, so one of them is `0`, and `h` is bounded almost
everywhere for `N`. On a set of finite intensity `min (‖h‖, 1)` is almost surely integrable since it
is bounded. If the truncated integral has a finite mean, then `min (‖h‖, 1)` is almost surely
integrable by the compensation formula. In general, `h` is switched off when its truncated integral
exceeds a level, which can be done without looking into the future.

## Main results

The following are in the namespace `TauCeti.Probability.IsPoissonRandomMeasure`. In them `h` is
jointly strongly measurable where it is used.

* `ae_integrable_of_ae_integrable_min_norm_one`: if `min (‖h‖, 1)` is almost surely integrable
  against `N`, then so is `h`.
* `ae_integrableOn_of_stronglyMeasurable_uncurry`: `h` is almost surely integrable against `N` over
  a set of finite intensity.
* `ae_forall_integrableOn_Ioc_prod_of_stronglyMeasurable`: if `ν U < ∞`, then almost surely `h` is
  integrable over `(0, t] × U` against `N`, for all `t` at once.

The following are in the namespace `TauCeti.Probability.IsFilteredPoissonRandomMeasure`. In them
`h`, or `1_U h`, is strongly predictable.

* `ae_integrable_of_lintegral_min_ne_top`: if `𝔼 ∫ min (‖h‖, 1) ds dν < ∞`, then `h` is almost
  surely integrable against `N`.
* `ae_forall_integrableOn_of_lintegral_min_lt_top`: almost surely, for every `t` with
  `∫_{(0,t] × U} min (‖h‖, 1) ds dν < ∞`, the integrand `h` is integrable over `(0, t] × U` against
  `N`.

## References

* J. Poisat, *Lecture notes on jump processes*, Université Paris-Dauphine, 2023, §5.
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Proposition 12.1, for deterministic integrands.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

namespace IsPoissonRandomMeasure

variable {Ω X G : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [SeminormedAddGroup G]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} {h : Ω → X → G}

/-- Let `N` be a Poisson random measure with σ-finite intensity, and let the random integrand `h` be
jointly strongly measurable. If `min (‖h‖, 1)` is almost surely integrable against `N`, then so is
`h`. -/
theorem ae_integrable_of_ae_integrable_min_norm_one [SigmaFinite Λ]
    (hN : IsPoissonRandomMeasure P N Λ) (hh : StronglyMeasurable (Function.uncurry h))
    (hmin : ∀ᵐ ω ∂P, Integrable (fun x ↦ min ‖h ω x‖ 1) (N ω)) :
    ∀ᵐ ω ∂P, Integrable (h ω) (N ω) := by
  have hnat (n : ℕ) := hN.ae_exists_apply_prodMk_preimage_eq_natCast
    (C := {q : Ω × X | (n : ℝ) + 1 < ‖h q.1 q.2‖})
    (measurableSet_lt measurable_const (continuous_norm.comp_stronglyMeasurable hh).measurable)
  filter_upwards [hmin, ae_all_iff.2 hnat] with ω h1 h2
  exact (hh.comp_measurable measurable_prodMk_left).aestronglyMeasurable
    |>.integrable_of_integrable_min_norm_one h1 h2

/-- A random integrand `h` is almost surely integrable against a Poisson random measure over a
measurable set `A` of finite intensity, if `1_A h` is jointly strongly measurable. The intensity
need not be σ-finite, and `h` need not be predictable. -/
theorem ae_integrableOn_of_stronglyMeasurable_uncurry (hN : IsPoissonRandomMeasure P N Λ)
    {A : Set X} (hA : MeasurableSet A) (hΛA : Λ A ≠ ∞)
    (hh : StronglyMeasurable (Function.uncurry fun ω ↦ A.indicator (h ω))) :
    ∀ᵐ ω ∂P, IntegrableOn (h ω) A (N ω) := by
  have : IsFiniteMeasure (Λ.restrict A) := isFiniteMeasure_restrict.2 hΛA
  have hmin : ∀ᵐ ω ∂P, Integrable (fun x ↦ min ‖A.indicator (h ω) x‖ 1) ((N ω).restrict A) := by
    filter_upwards [hN.ae_lt_top hA hΛA.lt_top] with ω hω
    exact (hh.comp_measurable measurable_prodMk_left).aestronglyMeasurable.integrable_min_norm_one
      (setLIntegral_lt_top_of_le_nnreal hω.ne ⟨1, fun _ _ ↦ by simp⟩)
  filter_upwards [(hN.restrict hA).ae_integrable_of_ae_integrable_min_norm_one hh hmin] with ω hω
  exact IntegrableOn.congr_fun hω (fun x hx ↦ indicator_of_mem hx _) hA

/-- Let `N` be a Poisson random measure of intensity `ds ⊗ ν`, and let `U` be a measurable set of
marks with `ν U < ∞`. If `1_U h` is jointly strongly measurable, then `h` is almost surely
integrable over `(0, t] × U` against `N`, for all times `t` at once. The measure `ν` need not be
σ-finite, and `h` need not be predictable. -/
theorem ae_forall_integrableOn_Ioc_prod_of_stronglyMeasurable {E : Type*} [MeasurableSpace E]
    {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} {h : ℝ≥0 → Ω → E → G} {U : Set E}
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hh : StronglyMeasurable fun p : (ℝ≥0 × Ω) × E ↦ U.indicator (h p.1.1 p.1.2) p.2)
    (hU : MeasurableSet U) (hνU : ν U ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun p ↦ h p.1 ω p.2) (Ioc 0 t ×ˢ U) (N ω) := by
  have hn (n : ℕ) : ∀ᵐ ω ∂P, IntegrableOn (fun p ↦ h p.1 ω p.2) (Ioc 0 (n : ℝ≥0) ×ˢ U) (N ω) := by
    refine hN.ae_integrableOn_of_stronglyMeasurable_uncurry (measurableSet_Ioc.prod hU)
      (nnvolume.prod_Ioc_prod_lt_top ν hνU 0 n).ne ?_
    have hm : Measurable fun q : Ω × (ℝ≥0 × E) ↦ ((q.2.1, q.1), q.2.2) := by fun_prop
    convert (hh.comp_measurable hm).indicator
      ((measurable_fst.comp measurable_snd) (measurableSet_Ioc (a := 0) (b := (n : ℝ≥0)))) using 1
    ext q
    by_cases h1 : q.2.1 ∈ Ioc 0 (n : ℝ≥0) <;> by_cases h2 : q.2.2 ∈ U <;>
      simp [Function.uncurry, indicator, h1, h2, -mem_Ioc]
  filter_upwards [ae_all_iff.2 hn] with ω hω t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact (hω n).mono_set (prod_mono (Ioc_subset_Ioc_right hn) subset_rfl)

end IsPoissonRandomMeasure

namespace IsFilteredPoissonRandomMeasure

variable {Ω E G : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] [SeminormedAddGroup G]
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}
  [SigmaFinite ν] {h : ℝ≥0 → Ω → E → G} {U : Set E}

/-- Let `N` be a Poisson random measure relative to `ℱ` whose mark measure `ν` is σ-finite, and let
`h` be strongly measurable for the product of the predictable σ-algebra with that of `E`, with
`𝔼 ∫ min (‖h‖, 1) ds dν < ∞`. Then `h` is almost surely integrable against `N`. -/
theorem ae_integrable_of_lintegral_min_ne_top (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hh : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ h p.1.1 p.1.2 p.2)
    (hfin : ∫⁻ ω, ∫⁻ p, min ‖h p.1 ω p.2‖ₑ 1 ∂(nnvolume.prod ν) ∂P ≠ ∞) :
    ∀ᵐ ω ∂P, Integrable (fun p ↦ h p.1 ω p.2) (N ω) := by
  have hm : StronglyMeasurable fun q : Ω × (ℝ≥0 × E) ↦ h q.2.1 q.1 q.2.2 :=
    hh.comp_measurable ℱ.measurable_prodMk_predictable_prod
  have hh' := continuous_norm.comp_stronglyMeasurable hh
  -- The truncated norm is integrable by the compensation formula.
  have hmin := hN.ae_integrableOn_of_stronglyMeasurable_predictable (K := univ)
    (h := fun s ω z ↦ min ‖h s ω z‖ 1)
    ((hh'.measurable.min measurable_const).stronglyMeasurable) .univ
    (by simpa only [Measure.restrict_univ, eNorm_min_norm_one] using hfin)
  exact hN.isPoissonRandomMeasure.ae_integrable_of_ae_integrable_min_norm_one hm
    (hmin.mono fun ω hω ↦ integrableOn_univ.1 hω)

open Classical in
/-- Let `h` be strongly predictable, and let `g` be a predictable field with `g² = min (‖h‖, 1)`. If
`h` is switched off after the time `n`, and when the energy of `g` exceeds `c`, then it is almost
surely integrable against `N`. -/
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

/-- Let `N` be a Poisson random measure relative to `ℱ` whose mark measure `ν` is σ-finite, let `U`
be a measurable set of marks, and let `1_U h` be strongly measurable for the product of the
predictable σ-algebra with that of `E`. Almost surely, for every time `t` with
`∫_{(0,t] × U} min (‖h‖, 1) ds dν < ∞`, the integrand `h` is integrable over `(0, t] × U` against
`N`. Neither the truncated integral nor `h` needs to have a finite mean. -/
theorem ae_forall_integrableOn_of_lintegral_min_lt_top (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hh : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ U.indicator (h p.1.1 p.1.2) p.2) (hU : MeasurableSet U) :
    ∀ᵐ ω ∂P, ∀ t, ∫⁻ p in Ioc 0 t ×ˢ U, min ‖h p.1 ω p.2‖ₑ 1 ∂(nnvolume.prod ν) < ∞ →
      IntegrableOn (fun p ↦ h p.1 ω p.2) (Ioc 0 t ×ˢ U) (N ω) := by
  classical
  -- The energy of `g = √(min (‖1_U h‖, 1))` is the truncated integral of `h` over `(0, t] × U`.
  let g : ℝ≥0 → E → Ω → ℝ := fun s z ω ↦ √(min ‖U.indicator (h s ω) z‖ 1)
  have hg : IsPredictableField ℱ g :=
    isPredictableField_iff.2
      ((continuous_norm.comp_stronglyMeasurable hh).measurable.min measurable_const).sqrt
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
    hN.ae_integrable_ite_fieldEnergy_le (h := fun s ω ↦ U.indicator (h s ω)) hh hg hgsq c n]
    with ω hω t ht
  rw [← hgE] at ht
  obtain ⟨c, hc⟩ := ENNReal.exists_nat_gt ht.ne
  obtain ⟨n, hn⟩ := exists_nat_ge t
  refine (hω c n).integrableOn.congr_fun (fun p hp ↦ ?_) (measurableSet_Ioc.prod hU)
  have hp' : p.1 ∈ Ioc 0 (n : ℝ≥0) ∧ ν.fieldEnergy g p.1 ω ≤ c :=
    ⟨⟨hp.1.1, hp.1.2.trans hn⟩, (ν.monotone_fieldEnergy g ω hp.1.2).trans hc.le⟩
  simp only [ite_eq_left hp', indicator_of_mem hp.2]

end IsFilteredPoissonRandomMeasure

end TauCeti.Probability

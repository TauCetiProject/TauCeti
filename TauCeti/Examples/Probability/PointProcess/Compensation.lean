/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.OccurrenceTime.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.Probability.PointProcess.Poisson.Filtered
public import TauCeti.Probability.Process.Filtration.Optional
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.Probability.PointProcess.OccurrenceTime.Stopping
import TauCeti.Probability.PointProcess.Poisson.Acceptance
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.OccurrenceTime
import TauCeti.Probability.PointProcess.Poisson.Simplicity
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Examples: the compensation formula of a Poisson random measure

Let `N` be a Poisson random measure on `ℝ≥0 × E` of intensity `ds ν(dz)`, relative to a filtration
`ℱ`. The compensation formula
`IsFilteredPoissonRandomMeasure.lintegral_lintegral_eq_of_measurable_predictable`
says that `E ∫ H dN = E ∫ H ds ν(dz)` for every predictable `H ≥ 0`.

* Every σ-finite `ν` occurs: a Poisson random measure of intensity `ds ν(dz)`, with its own history,
  satisfies the assumptions.
* For `H = 1_{(0, t] × A}` both sides are `t ν(A)`.
* The formula fails for optional integrands. Let `0 < ν(A) < ∞`, let `T` be the time of the first
  point of `N` with mark in `A`, and let `H((s, ω), z) = 1_{s = T(ω)} 1_A(z)`. Then almost surely
  `∫ H dN = 1`, while `∫ H ds ν(dz) = 0`. So `H` is not predictable, although it is optional as soon
  as `N` has finitely many points in `[0, t] × A` for every `t`.

## References

* J. Poisat, *Lecture notes on jump processes*, Université Paris-Dauphine, 2023, §5.1.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.Examples.PoissonCompensation

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E] {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}

/-- For every σ-finite `ν`, the Poisson random measure of intensity `ds ν(dz)` constructed on the
space of measures, with its own history, satisfies the assumptions of the compensation formula. -/
example (ν : Measure E) [SigmaFinite ν] :
    ∃ ℱ, IsFilteredPoissonRandomMeasure ℱ (nnvolume.prod ν).poissonLaw id ν :=
  ⟨_, (nnvolume.prod ν).isPoissonRandomMeasure_poissonLaw
    |>.isFilteredPoissonRandomMeasure_restrictFiltration⟩

/-- For the integrand `1_{(0, t] × A}`, both sides of the compensation formula are `t ν(A)`. -/
example [SigmaFinite ν] (h : IsFilteredPoissonRandomMeasure ℱ P N ν) (t : ℝ≥0) {A : Set E}
    (hA : MeasurableSet A) :
    ∫⁻ ω, ∫⁻ p, (Ioc 0 t ×ˢ A).indicator 1 p ∂N ω ∂P = t * ν A ∧
      ∫⁻ _, ∫⁻ p, (Ioc 0 t ×ˢ A).indicator 1 p ∂nnvolume.prod ν ∂P = t * ν A := by
  have := h.isProbabilityMeasure
  have hR : ∫⁻ _, ∫⁻ p, (Ioc 0 t ×ˢ A).indicator 1 p ∂nnvolume.prod ν ∂P = t * ν A := by
    rw [lintegral_const, measure_univ, mul_one,
      lintegral_indicator_one (measurableSet_Ioc.prod hA), Measure.nnvolume_prod_Ioc, tsub_zero]
  refine ⟨?_, hR⟩
  rw [← hR]
  exact h.lintegral_lintegral_eq_of_measurable_predictable
    (H := fun s _ z ↦ (Ioc 0 t ×ˢ A).indicator 1 (s, z))
    ((measurable_one.indicator (measurableSet_Ioc.prod hA)).comp
      ((ℱ.measurable_fst_predictable.comp measurable_fst).prodMk measurable_snd))

/-! ### The first point with a mark in a given set -/

/-- The times of the points of a measure on `ℝ≥0 × E` whose mark is in `A`. -/
noncomputable def times (μ : Measure (ℝ≥0 × E)) (A : Set E) : Measure ℝ≥0 :=
  (μ.restrict (univ ×ˢ A)).map Prod.fst

/-- The number of points of `μ` in `K × A`. -/
theorem times_apply (μ : Measure (ℝ≥0 × E)) {A : Set E} {K : Set ℝ≥0} (hK : MeasurableSet K) :
    times μ A K = μ (K ×ˢ A) := by
  rw [times, Measure.map_fst_restrict_prod_apply _ _ _ hK, inter_univ]

/-- The time of the first point of `N` whose mark is in `A`, infinite if there is none. -/
noncomputable def firstTime (N : Ω → Measure (ℝ≥0 × E)) (A : Set E) (ω : Ω) : ℝ≥0∞ :=
  (times (N ω) A).occurrenceTime 0

/-- The time of the first point of `N` whose mark is in `A` is the first occurrence time of the
points with mark in `A`. -/
theorem firstTime_def (N : Ω → Measure (ℝ≥0 × E)) (A : Set E) (ω : Ω) :
    firstTime N A ω = (times (N ω) A).occurrenceTime 0 := (rfl)

/-- The integrand `((s, ω), z) ↦ 1_{s = T(ω)} 1_A(z)`, for `T` the time of the first point of `N`
whose mark is in `A`. The graph of `T` is taken for times in `WithTop ℝ≥0`, which is `ℝ≥0∞` by
definition, with the same coercion from `ℝ≥0`. -/
noncomputable def firstPointIndicator (N : Ω → Measure (ℝ≥0 × E)) (A : Set E) :
    (ℝ≥0 × Ω) × E → ℝ≥0∞ :=
  (stochGraph (firstTime N A) ×ˢ A).indicator 1

open scoped Classical in
/-- The value of the integrand `1_{s = T(ω)} 1_A(z)`. -/
theorem firstPointIndicator_apply (N : Ω → Measure (ℝ≥0 × E)) (A : Set E) (s : ℝ≥0) (ω : Ω)
    (z : E) :
    firstPointIndicator N A ((s, ω), z) = if (s : ℝ≥0∞) = firstTime N A ω ∧ z ∈ A then 1 else 0 :=
  (indicator_apply _ _ _).trans (if_congr (and_congr_left' mem_stochGraph) rfl rfl)

/-- The integral of `1_{s = T(ω)} 1_A(z)` against a measure is the mass of `{T(ω)} × A`. -/
theorem lintegral_firstPointIndicator (μ : Measure (ℝ≥0 × E)) {A : Set E} (hA : MeasurableSet A)
    (ω : Ω) :
    ∫⁻ p, firstPointIndicator N A ((p.1, ω), p.2) ∂μ =
      μ ({s : ℝ≥0 | (s : ℝ≥0∞) = firstTime N A ω} ×ˢ A) := by
  have hK : MeasurableSet {s : ℝ≥0 | (s : ℝ≥0∞) = firstTime N A ω} :=
    measurable_coe_nnreal_ennreal (measurableSet_singleton _)
  rw [← lintegral_indicator_one (hK.prod hA)]
  classical
  exact lintegral_congr fun p ↦ by simp [firstPointIndicator_apply, indicator_apply]

/-- **The integral against the points.** If `0 < ν(A) < ∞`, then almost surely the integral of
`1_{s = T(ω)} 1_A(z)` against `N` is `1`. -/
theorem ae_lintegral_firstPointIndicator_eq_one [SFinite ν]
    (h : IsPoissonRandomMeasure P N (nnvolume.prod ν)) {A : Set E} (hA : MeasurableSet A)
    (h0 : ν A ≠ 0) (hfin : ν A ≠ ∞) :
    ∀ᵐ ω ∂P, ∫⁻ p, firstPointIndicator N A ((p.1, ω), p.2) ∂N ω = 1 := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, (r : ℝ≥0∞) = ν A := ⟨_, ENNReal.coe_toNNReal hfin⟩
  have hM : IsPoissonRandomMeasure P (fun ω ↦ times (N ω) A) (ν A • nnvolume) :=
    h.acceptance_univ_prod hA
  rw [← hr] at hM
  have : IsLocallyFiniteMeasure ((r : ℝ≥0∞) • nnvolume) :=
    nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  have hr0 : 0 < r := pos_iff_ne_zero.2 fun h ↦ h0 (by simp [← hr, h])
  filter_upwards [hM.ae_forall_occurrenceTime_pos_lt_top hr0, hM.ae_isIntegerValued,
    hM.ae_isLocallyFiniteMeasure, hM.ae_forall_singleton_le_one_smul_nnvolume]
    with ω hT hint _ hsimple
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ≥0∞) = (times (N ω) A).occurrenceTime 0 :=
    ⟨_, ENNReal.coe_toNNReal (hT 0).2.ne⟩
  have hset : {s : ℝ≥0 | (s : ℝ≥0∞) = firstTime N A ω} = {t} := by
    ext s
    simp [firstTime, ← ht]
  rw [lintegral_firstPointIndicator _ hA, hset, ← times_apply _ (measurableSet_singleton t)]
  refine le_antisymm (hsimple t) ?_
  rw [hint.eq_occurrenceTimeMeasure, occurrenceTimeMeasure_apply]
  refine le_trans ?_ (le_tsum _ 0)
  simp [← ht]

/-- **The integral against the intensity.** The integral of `1_{s = T(ω)} 1_A(z)` against
`ds ν(dz)` is `0`. -/
theorem lintegral_firstPointIndicator_prod_eq_zero {A : Set E} (hA : MeasurableSet A)
    (ω : Ω) : ∫⁻ p, firstPointIndicator N A ((p.1, ω), p.2) ∂nnvolume.prod ν = 0 := by
  have hsub : {s : ℝ≥0 | (s : ℝ≥0∞) = firstTime N A ω}.Subsingleton := fun s hs t ht ↦
    ENNReal.coe_injective (hs.trans ht.symm)
  rw [lintegral_firstPointIndicator _ hA]
  exact measure_mono_null (prod_subset_preimage_fst _ _)
    (Measure.quasiMeasurePreserving_fst.preimage_null (hsub.measure_zero _))

/-- **The compensation formula needs predictability.** If `0 < ν(A) < ∞`, then the integrand
`1_{s = T(ω)} 1_A(z)` at the first point with mark in `A` is not predictable, for any filtration
relative to which `N` is a Poisson random measure of intensity `ds ν(dz)`. -/
theorem not_measurable_firstPointIndicator_predictable [SigmaFinite ν]
    (h : IsFilteredPoissonRandomMeasure ℱ P N ν) {A : Set E} (hA : MeasurableSet A)
    (h0 : ν A ≠ 0) (hfin : ν A ≠ ∞) :
    ¬ Measurable[ℱ.predictable.prod mE] (firstPointIndicator N A) := by
  intro hH
  have := h.isProbabilityMeasure
  have heq := h.lintegral_lintegral_eq_of_measurable_predictable
    (H := fun s ω z ↦ firstPointIndicator N A ((s, ω), z)) hH
  rw [lintegral_congr_ae
    (ae_lintegral_firstPointIndicator_eq_one h.isPoissonRandomMeasure hA h0 hfin)] at heq
  simp [lintegral_firstPointIndicator_prod_eq_zero hA] at heq

/-- If `N` has finitely many points in `[0, t] × A` for every `t`, then the integrand
`1_{s = T(ω)} 1_A(z)` at the first point with mark in `A` is optional. -/
theorem measurable_firstPointIndicator_optional (h : IsFilteredPoissonRandomMeasure ℱ P N ν)
    {A : Set E} (hA : MeasurableSet A) (hfin : ∀ ω (t : ℝ≥0), N ω (Iic t ×ˢ A) < ∞) :
    Measurable[ℱ.optional.prod mE] (firstPointIndicator N A) := by
  have hadapted : Adapted ℱ fun t ω ↦ times (N ω) A (Iic t) := fun t ↦ by
    simpa only [times_apply _ measurableSet_Iic] using
      h.measurable_apply (measurableSet_Iic.prod hA) (prod_mono_right (subset_univ A))
  have hloc (ω : Ω) : IsLocallyFiniteMeasure (times (N ω) A) :=
    (times (N ω) A).isLocallyFiniteMeasure_of_measure_Iic_lt_top fun t ↦
      (times_apply _ measurableSet_Iic).trans_lt (hfin ω t)
  have hT := (hadapted.isStoppingTime_occurrenceTime hloc 0).measurableSet_optional_stochGraph
  exact Measurable.indicator (m := ℱ.optional.prod mE) measurable_const (hT.prod hA)

end TauCeti.Examples.PoissonCompensation

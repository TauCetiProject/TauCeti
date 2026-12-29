/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Predictable
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation
public import TauCeti.Probability.RandomMeasure.Filtration
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.Completion
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.Intensity
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.RandomMeasure.Compensation

/-!
# Poisson random measures relative to a filtration

Let `ν` be a measure on a space `E` of marks and `ℱ` a filtration indexed by time `ℝ≥0`.
`TauCeti.Probability.IsFilteredPoissonRandomMeasure ℱ P N ν` says that `N` is a Poisson random
measure on `ℝ≥0 × E` of intensity `ds ν(dz)` whose counts of measurable subsets of `[0, t] × E` are
known at time `t`, and whose counts of measurable subsets of `(s, ∞) × E` are jointly independent of
`ℱ s`. It is the noise of stochastic integrals and stochastic differential equations with jumps; the
filtration may carry more than the history of `N`, such as initial values and Brownian motions.

The counts of the measurable subsets of a set carry the same information as the restriction of `N`
to that set, so both conditions can be stated for restrictions
(`isFilteredPoissonRandomMeasure_iff_restrict`). Every Poisson random measure of intensity
`ds ν(dz)` is a Poisson random measure relative to its own history
(`IsPoissonRandomMeasure.isFilteredPoissonRandomMeasure_restrictFiltration`), and adjoining the null
events to the filtration preserves the property.

**The compensation formula.** For every `H ≥ 0` measurable for the product of the predictable
σ-algebra of `ℱ` with the σ-algebra of `E`,

`E ∫ H((s, ω), z) N(ds, dz) = E ∫ H((s, ω), z) ds ν(dz)`.

The formula also holds for the Bochner integrals of a predictable integrand which is integrable for
`ds P(dω) ν(dz)`, and between two times on an event known at the earlier one: this is what makes
compensated sums martingales.

## Main declarations

* `TauCeti.Probability.IsFilteredPoissonRandomMeasure`: a Poisson random measure on `ℝ≥0 × E`
  relative to a filtration.
* `IsFilteredPoissonRandomMeasure.setLIntegral_apply`: the mean count of a subset of `(s, ∞) × E`
  on an event known at time `s`.
* `IsFilteredPoissonRandomMeasure.lintegral_lintegral_eq_of_measurable_predictable`:
  the compensation formula for nonnegative predictable integrands.
* `IsFilteredPoissonRandomMeasure.integral_integral_eq_of_predictable`: the compensation formula for
  Bochner integrals.
* `IsFilteredPoissonRandomMeasure.setIntegral_setIntegral_Ioc_prod`: the compensation formula on
  `(s, t] × E`, on an event known at time `s`.

## References

* J. Poisat, *Lecture notes on jump processes*, Université Paris-Dauphine, 2023, §5.1.
* The compensation formula on `(0, T] × E` for a finite measure `ν` is formalized as
  `Papers.arxiv_2503_16039.lintegral_poisson_predictable_eq` and
  `Papers.arxiv_2503_16039.integrable_integral_poisson_predictable` in
  `arxiv/2503.16039/PredictableCampbell.lean` of `google-deepmind/formal-papers-2025` at commit
  `c35046c6f54f42487dcdc813a46d326f771723eb`, released under the Apache 2.0 license.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]

/-- `N` is a **Poisson random measure on `ℝ≥0 × E` of intensity `ds ν(dz)` relative to the
filtration `ℱ`**: its counts of measurable sets inside `[0, t] × E` are known at time `t`, and its
counts of measurable sets inside `(s, ∞) × E` are jointly independent of `ℱ s`. -/
structure IsFilteredPoissonRandomMeasure (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (N : Ω → Measure (ℝ≥0 × E)) (ν : Measure E) : Prop where
  /-- `N` is a Poisson random measure of intensity `ds ν(dz)`. -/
  isPoissonRandomMeasure : IsPoissonRandomMeasure P N (nnvolume.prod ν)
  /-- The counts of the past are known. -/
  measurable_count_past (t : ℝ≥0) (A : Set (ℝ≥0 × E)) : MeasurableSet A →
    Measurable[ℱ t] fun ω ↦ N ω (A ∩ Iic t ×ˢ univ)
  /-- The counts of the future are independent of the present. -/
  indep_count_future (s : ℝ≥0) : Indep (ℱ s)
    (⨆ (A : Set (ℝ≥0 × E)) (_ : MeasurableSet A),
      MeasurableSpace.comap (fun ω ↦ N ω (A ∩ Ioi s ×ˢ univ)) inferInstance) P

variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}

/-- A Poisson random measure is one relative to `ℱ` if and only if its restriction to `[0, t] × E`
is `ℱ t`-measurable for every `t` and its restriction to `(s, ∞) × E` is independent of `ℱ s` for
every `s`. -/
theorem isFilteredPoissonRandomMeasure_iff_restrict :
    IsFilteredPoissonRandomMeasure ℱ P N ν ↔ IsPoissonRandomMeasure P N (nnvolume.prod ν) ∧
      (∀ t, Measurable[ℱ t] fun ω ↦ (N ω).restrict (Iic t ×ˢ univ)) ∧
        ∀ s, Indep (ℱ s)
          (.comap (fun ω ↦ (N ω).restrict (Ioi s ×ˢ univ)) inferInstance) P := by
  simp only [measurable_iff_comap_le, comap_restrict_eq_iSup, iSup_le_iff]
  exact ⟨fun h ↦ ⟨h.isPoissonRandomMeasure, fun t A hA ↦ (h.measurable_count_past t A hA).comap_le,
      h.indep_count_future⟩,
    fun h ↦ ⟨h.1, fun t A hA ↦ measurable_iff_comap_le.2 (h.2.1 t A hA), h.2.2⟩⟩

/-- **Every Poisson random measure is one relative to its own history**: if `N` is a Poisson random
measure on `ℝ≥0 × E` of intensity `ds ν(dz)`, then it is one relative to the filtration generated by
its restrictions to the sets `[0, t] × E`. -/
theorem IsPoissonRandomMeasure.isFilteredPoissonRandomMeasure_restrictFiltration
    (h : IsPoissonRandomMeasure P N (nnvolume.prod ν)) :
    IsFilteredPoissonRandomMeasure
      (restrictFiltration N h.measurable (fun t : ℝ≥0 ↦ Iic t ×ˢ univ)
        (fun _ ↦ measurableSet_Iic.prod .univ)
        (monotone_Iic.set_prod monotone_const)) P N ν :=
  isFilteredPoissonRandomMeasure_iff_restrict.2 ⟨h,
    measurable_restrict_restrictFiltration h.measurable _ _, fun s ↦ by
      rw [restrictFiltration_apply]
      exact h.indepFun_restrict (measurableSet_Iic.prod .univ) (measurableSet_Ioi.prod .univ)
        ((Iic_disjoint_Ioi le_rfl).set_prod_left _ _)⟩

/-! ### Predictable integrands, set to zero outside an interval of time and an event -/

section Integrand

variable {G : Type*} [NormedAddCommGroup G] {W : (ℝ≥0 × Ω) × E → G} {s t : ℝ≥0} {F : Set Ω}

/-- A predictable integrand of finite mean absolute integral against the intensity is integrable
for `ds P(dω) ν(dz)`. -/
private theorem integrable_of_lintegral_lt_top [SFinite P] [SFinite ν]
    (hW : StronglyMeasurable[ℱ.predictable.prod mE] W)
    (hint : ∫⁻ ω, ∫⁻ p, ‖W ((p.1, ω), p.2)‖ₑ ∂nnvolume.prod ν ∂P < ∞) :
    Integrable W ((nnvolume.prod P).prod ν) := by
  have hW' := hW.mono (MeasurableSpace.prod_mono ℱ.predictable_le_prod (le_refl mE))
  have hWe : Measurable fun q ↦ ‖W q‖ₑ := hW'.eNorm
  refine ⟨hW'.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def, lintegral_prod _ hWe.aemeasurable,
    lintegral_prod_symm' _ hWe.lintegral_prod_right']
  refine (lintegral_congr fun ω ↦ ?_).trans_lt hint
  exact (lintegral_prod (fun p : ℝ≥0 × E ↦ ‖W ((p.1, ω), p.2)‖ₑ)
    (hWe.comp (by fun_prop)).aemeasurable).symm

/-- The integrand `W`, set to `0` outside `(s, t]` and an event `F` of `ℱ s`, is predictable. -/
private theorem stronglyMeasurable_indicator_Ioc_prod
    (hW : StronglyMeasurable[ℱ.predictable.prod mE] W) (hF : MeasurableSet[ℱ s] F) (t : ℝ≥0) :
    StronglyMeasurable[ℱ.predictable.prod mE] (((Ioc s t ×ˢ F) ×ˢ univ).indicator W) :=
  hW.indicator <| (ℱ.measurableSet_predictable_of_mem_elementarySets <|
    ℱ.Ioc_prod_mem_elementarySets s t hF).prod .univ

omit mE in
/-- The sections of the integrand `W`, set to `0` outside `(s, t]` and an event `F`. -/
private theorem indicator_Ioc_prod_apply (s t : ℝ≥0) (F : Set Ω) (W : (ℝ≥0 × Ω) × E → G) (ω : Ω) :
    (fun p : ℝ≥0 × E ↦ ((Ioc s t ×ˢ F) ×ˢ univ).indicator W ((p.1, ω), p.2)) =
      F.indicator (fun ω ↦ (Ioc s t ×ˢ univ).indicator fun p ↦ W ((p.1, ω), p.2)) ω := by
  ext p
  by_cases hω : ω ∈ F <;> by_cases hp : p.1 ∈ Ioc s t <;> simp [indicator, hω, hp]

/-- The mean absolute integral of the integrand `W`, set to `0` outside `(s, t]` and an event. -/
private theorem lintegral_indicator_Ioc_prod_lt_top (hF : MeasurableSet[ℱ s] F)
    (hint : ∫⁻ ω in F, ∫⁻ p in Ioc s t ×ˢ univ, ‖W ((p.1, ω), p.2)‖ₑ ∂nnvolume.prod ν ∂P < ∞) :
    ∫⁻ ω, ∫⁻ p, ‖((Ioc s t ×ˢ F) ×ˢ univ).indicator W ((p.1, ω), p.2)‖ₑ ∂nnvolume.prod ν ∂P <
      ∞ := by
  rw [← lintegral_indicator (ℱ.le s F hF)] at hint
  refine (lintegral_congr fun ω ↦ ?_).trans_lt hint
  have he (p : ℝ≥0 × E) := congrFun (indicator_Ioc_prod_apply s t F W ω) p
  simp only [he]
  by_cases hω : ω ∈ F
  · simp only [indicator_of_mem hω, eNorm_indicator_eq_indicator_eNorm]
    exact lintegral_indicator (measurableSet_Ioc.prod .univ) _
  · simp [hω]

/-- The integral over `ℝ≥0 × E` of the integrand `W`, set to `0` outside `(s, t]` and `F`. -/
private theorem integral_indicator_Ioc_prod [NormedSpace ℝ G] (s t : ℝ≥0) (F : Set Ω)
    (W : (ℝ≥0 × Ω) × E → G) (M : Ω → Measure (ℝ≥0 × E)) :
    (fun ω ↦ ∫ p, ((Ioc s t ×ˢ F) ×ˢ univ).indicator W ((p.1, ω), p.2) ∂M ω) =
      F.indicator fun ω ↦ ∫ p in Ioc s t ×ˢ univ, W ((p.1, ω), p.2) ∂M ω := by
  ext ω
  rw [indicator_Ioc_prod_apply]
  by_cases hω : ω ∈ F
  · simp only [indicator_of_mem hω]
    exact integral_indicator (measurableSet_Ioc.prod .univ)
  · simp [hω]

end Integrand

namespace IsFilteredPoissonRandomMeasure

/-- A Poisson random measure relative to a filtration is measurable. -/
@[fun_prop]
theorem measurable (h : IsFilteredPoissonRandomMeasure ℱ P N ν) : Measurable N :=
  h.isPoissonRandomMeasure.measurable

/-- A Poisson random measure relative to a filtration is defined on a probability space. -/
theorem isProbabilityMeasure (h : IsFilteredPoissonRandomMeasure ℱ P N ν) :
    IsProbabilityMeasure P :=
  h.isPoissonRandomMeasure.isProbabilityMeasure

/-- The restriction of `N` to `[0, t] × E` is known at time `t`. -/
theorem measurable_restrict_Iic (h : IsFilteredPoissonRandomMeasure ℱ P N ν) (t : ℝ≥0) :
    Measurable[ℱ t] fun ω ↦ (N ω).restrict (Iic t ×ˢ univ) :=
  (isFilteredPoissonRandomMeasure_iff_restrict.1 h).2.1 t

/-- The count of a measurable subset of `[0, t] × E` is known at time `t`. -/
theorem measurable_apply (h : IsFilteredPoissonRandomMeasure ℱ P N ν) {t : ℝ≥0}
    {A : Set (ℝ≥0 × E)} (hA : MeasurableSet A) (hAt : A ⊆ Iic t ×ˢ univ) :
    Measurable[ℱ t] fun ω ↦ N ω A := by
  simpa only [inter_eq_left.2 hAt] using h.measurable_count_past t A hA

/-- The restriction of `N` to `(s, ∞) × E` is independent of `ℱ s`. -/
theorem indep_comap_restrict_Ioi (h : IsFilteredPoissonRandomMeasure ℱ P N ν) (s : ℝ≥0) :
    Indep (ℱ s) (.comap (fun ω ↦ (N ω).restrict (Ioi s ×ˢ univ)) inferInstance) P :=
  (isFilteredPoissonRandomMeasure_iff_restrict.1 h).2.2 s

/-- The count of a measurable subset of `(s, ∞) × E` is independent of `ℱ s`. -/
theorem indep_comap_apply (h : IsFilteredPoissonRandomMeasure ℱ P N ν) {s : ℝ≥0}
    {A : Set (ℝ≥0 × E)} (hA : MeasurableSet A) (hAs : A ⊆ Ioi s ×ˢ univ) :
    Indep (ℱ s) (.comap (fun ω ↦ N ω A) inferInstance) P :=
  indep_of_indep_of_le_right (h.indep_count_future s) <| by
    simpa only [inter_eq_left.2 hAs] using le_iSup₂ (f := fun (A : Set (ℝ≥0 × E))
      (_ : MeasurableSet A) ↦ MeasurableSpace.comap (fun ω ↦ N ω (A ∩ Ioi s ×ˢ univ))
        inferInstance) A hA

/-- A Poisson random measure relative to `ℱ` is one relative to every smaller filtration for which
its restrictions to the sets `[0, t] × E` are adapted. -/
theorem of_le (h : IsFilteredPoissonRandomMeasure ℱ P N ν) {𝒢 : Filtration ℝ≥0 mΩ} (h𝒢 : 𝒢 ≤ ℱ)
    (hN : ∀ t, Measurable[𝒢 t] fun ω ↦ (N ω).restrict (Iic t ×ˢ univ)) :
    IsFilteredPoissonRandomMeasure 𝒢 P N ν :=
  isFilteredPoissonRandomMeasure_iff_restrict.2 ⟨h.isPoissonRandomMeasure, hN,
    fun s ↦ indep_of_indep_of_le_left (h.indep_comap_restrict_Ioi s) (h𝒢 s)⟩

/-- Adjoining the measurable null events to the filtration preserves the property of being a Poisson
random measure relative to it. -/
theorem ambientNullAugmentation (h : IsFilteredPoissonRandomMeasure ℱ P N ν) :
    IsFilteredPoissonRandomMeasure (Filtration.ambientNullAugmentation P ℱ) P N ν where
  isPoissonRandomMeasure := h.isPoissonRandomMeasure
  measurable_count_past t A hA := (h.measurable_count_past t A hA).mono
    ((Filtration.ambientNullAugmentation P).le_closure ℱ t) le_rfl
  indep_count_future s := (h.indep_count_future s).symm.ambientNullAugmentation_right.symm

/-! ### The compensation formula -/

/-- **The mean count of a set of the future on an event of the present.** For `F` in `ℱ s` and a
measurable `A ⊆ (s, ∞) × E`, `E[1_F N(A)] = P(F) (ds ⊗ ν)(A)`. Both sides may be infinite. -/
theorem setLIntegral_apply (h : IsFilteredPoissonRandomMeasure ℱ P N ν) {s : ℝ≥0} {F : Set Ω}
    (hF : MeasurableSet[ℱ s] F) {A : Set (ℝ≥0 × E)} (hA : MeasurableSet A)
    (hAs : A ⊆ Ioi s ×ˢ univ) : ∫⁻ ω in F, N ω A ∂P = P F * nnvolume.prod ν A := by
  have hNA : Measurable fun ω ↦ N ω A := (Measure.measurable_coe hA).comp h.measurable
  calc ∫⁻ ω in F, N ω A ∂P = ∫⁻ ω, F.indicator (fun _ ↦ 1) ω * N ω A ∂P := by
        rw [← lintegral_indicator (ℱ.le s F hF)]
        exact lintegral_congr fun ω ↦ by by_cases hω : ω ∈ F <;> simp [hω]
    _ = P F * nnvolume.prod ν A := by
        rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace (ℱ.le s)
          hNA.comap_le (h.indep_comap_apply hA hAs) (measurable_const.indicator hF)
          (comap_measurable _), lintegral_indicator_const (ℱ.le s F hF),
          one_mul, h.isPoissonRandomMeasure.lintegral_apply hA]

/-- Almost surely, `N` has no point at time `0`. -/
theorem ae_singleton_zero_prod_univ_eq_zero (h : IsFilteredPoissonRandomMeasure ℱ P N ν)
    [SFinite ν] : ∀ᵐ ω ∂P, N ω ({0} ×ˢ univ) = 0 :=
  h.isPoissonRandomMeasure.ae_eq_zero (by simp [Measure.prod_prod])

section Compensation

variable [SigmaFinite ν]

private theorem setLIntegral_apply_Ioc_prod (h : IsFilteredPoissonRandomMeasure ℱ P N ν)
    ⦃s t : ℝ≥0⦄ (_ : s ≤ t) (F : Set Ω) (B : Set E) (hF : MeasurableSet[ℱ s] F)
    (hB : MeasurableSet B) (_ : ν B < ∞) :
    ∫⁻ ω in F, N ω (Ioc s t ×ˢ B) ∂P = P F * ((t - s : ℝ≥0) * ν B) := by
  rw [h.setLIntegral_apply hF (measurableSet_Ioc.prod hB)
    (prod_mono Ioc_subset_Ioi_self (subset_univ B)), Measure.nnvolume_prod_Ioc]

/-- **The compensation formula.** Let `N` be a Poisson random measure of intensity `ds ν(dz)`
relative to `ℱ`, with `ν` σ-finite. For every `H ≥ 0` measurable for the product of the predictable
σ-algebra of `ℱ` with the σ-algebra of `E`, the mean of the integral of `H` against `N` is the mean
of its integral against the intensity. Both sides may be infinite. -/
theorem lintegral_lintegral_eq_of_measurable_predictable
    (h : IsFilteredPoissonRandomMeasure ℱ P N ν) {H : (ℝ≥0 × Ω) × E → ℝ≥0∞}
    (hH : Measurable[ℱ.predictable.prod mE] H) :
    ∫⁻ ω, ∫⁻ p, H ((p.1, ω), p.2) ∂N ω ∂P =
      ∫⁻ ω, ∫⁻ p, H ((p.1, ω), p.2) ∂nnvolume.prod ν ∂P := by
  have := h.isProbabilityMeasure
  have hH' := hH.mono (MeasurableSpace.prod_mono ℱ.predictable_le_prod le_rfl) le_rfl
  rw [h.measurable.aemeasurable.lintegral_lintegral_eq_of_forall_Ioc_prod
    h.ae_singleton_zero_prod_univ_eq_zero h.setLIntegral_apply_Ioc_prod hH]
  exact lintegral_congr fun ω ↦ (lintegral_prod (fun p : ℝ≥0 × E ↦ H ((p.1, ω), p.2))
    (hH'.comp (by fun_prop)).aemeasurable).symm

section Bochner

variable {G : Type*} [NormedAddCommGroup G] {W : (ℝ≥0 × Ω) × E → G}

/-- A predictable integrand `W` with `E ∫ ‖W‖ ds ν(dz) < ∞` is almost surely integrable for `N`. -/
theorem ae_integrable_of_predictable (h : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hW : StronglyMeasurable[ℱ.predictable.prod mE] W)
    (hint : ∫⁻ ω, ∫⁻ p, ‖W ((p.1, ω), p.2)‖ₑ ∂nnvolume.prod ν ∂P < ∞) :
    ∀ᵐ ω ∂P, Integrable (fun p ↦ W ((p.1, ω), p.2)) (N ω) :=
  have := h.isProbabilityMeasure
  h.measurable.aemeasurable.ae_integrable_of_forall_Ioc_prod
    h.ae_singleton_zero_prod_univ_eq_zero h.setLIntegral_apply_Ioc_prod hW
    (integrable_of_lintegral_lt_top hW hint)

section

variable [NormedSpace ℝ G]

/-- The integral against `N` of a predictable integrand `W` with `E ∫ ‖W‖ ds ν(dz) < ∞` is
integrable. -/
theorem integrable_integral_of_predictable (h : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hW : StronglyMeasurable[ℱ.predictable.prod mE] W)
    (hint : ∫⁻ ω, ∫⁻ p, ‖W ((p.1, ω), p.2)‖ₑ ∂nnvolume.prod ν ∂P < ∞) :
    Integrable (fun ω ↦ ∫ p, W ((p.1, ω), p.2) ∂N ω) P :=
  have := h.isProbabilityMeasure
  h.measurable.aemeasurable.integrable_integral_of_forall_Ioc_prod
    h.ae_singleton_zero_prod_univ_eq_zero h.setLIntegral_apply_Ioc_prod hW
    (integrable_of_lintegral_lt_top hW hint)

/-- **The compensation formula for Bochner integrals.** If `W` is a predictable integrand with
values in a real normed space and `E ∫ ‖W‖ ds ν(dz) < ∞`, then the mean of the integral of `W`
against `N` is the mean of its integral against the intensity. -/
theorem integral_integral_eq_of_predictable (h : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hW : StronglyMeasurable[ℱ.predictable.prod mE] W)
    (hint : ∫⁻ ω, ∫⁻ p, ‖W ((p.1, ω), p.2)‖ₑ ∂nnvolume.prod ν ∂P < ∞) :
    ∫ ω, ∫ p, W ((p.1, ω), p.2) ∂N ω ∂P =
      ∫ ω, ∫ p, W ((p.1, ω), p.2) ∂nnvolume.prod ν ∂P := by
  have := h.isProbabilityMeasure
  have hint' := integrable_of_lintegral_lt_top hW hint
  -- The intensity, as a constant random measure, satisfies the compensation formula too.
  exact (h.measurable.aemeasurable.integral_integral_eq_of_forall_Ioc_prod
    h.ae_singleton_zero_prod_univ_eq_zero h.setLIntegral_apply_Ioc_prod hW hint').trans
    (aemeasurable_const.integral_integral_eq_of_forall_Ioc_prod
      (N := fun _ ↦ nnvolume.prod ν) (.of_forall fun _ ↦ by simp [Measure.prod_prod])
      (fun s t _ F B _ _ _ ↦ by
        rw [setLIntegral_const, Measure.nnvolume_prod_Ioc, mul_comm]) hW hint').symm

end

/-! ### The compensation formula between two times -/

variable {s t : ℝ≥0} {F : Set Ω}

/-- For `F` in `ℱ s` and a predictable `W` with `E[1_F ∫_{(s, t] × E} ‖W‖ ds ν(dz)] < ∞`, almost
surely on `F` the integrand `W` is integrable for `N` on `(s, t] × E`. -/
theorem ae_integrableOn_Ioc_prod (h : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hW : StronglyMeasurable[ℱ.predictable.prod mE] W) (hF : MeasurableSet[ℱ s] F)
    (hint : ∫⁻ ω in F, ∫⁻ p in Ioc s t ×ˢ univ, ‖W ((p.1, ω), p.2)‖ₑ ∂nnvolume.prod ν ∂P < ∞) :
    ∀ᵐ ω ∂P.restrict F,
      IntegrableOn (fun p ↦ W ((p.1, ω), p.2)) (Ioc s t ×ˢ univ) (N ω) := by
  rw [ae_restrict_iff' (ℱ.le s F hF)]
  filter_upwards [h.ae_integrable_of_predictable (stronglyMeasurable_indicator_Ioc_prod hW hF t)
    (lintegral_indicator_Ioc_prod_lt_top hF hint)] with ω hω hωF
  rwa [indicator_Ioc_prod_apply, indicator_of_mem hωF,
    integrable_indicator_iff (measurableSet_Ioc.prod .univ)] at hω

variable [NormedSpace ℝ G]

/-- For `F` in `ℱ s` and a predictable `W` with `E[1_F ∫_{(s, t] × E} ‖W‖ ds ν(dz)] < ∞`, the
integral of `W` over `(s, t] × E` against `N` is integrable on `F`. -/
theorem integrableOn_setIntegral_Ioc_prod (h : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hW : StronglyMeasurable[ℱ.predictable.prod mE] W) (hF : MeasurableSet[ℱ s] F)
    (hint : ∫⁻ ω in F, ∫⁻ p in Ioc s t ×ˢ univ, ‖W ((p.1, ω), p.2)‖ₑ ∂nnvolume.prod ν ∂P < ∞) :
    IntegrableOn (fun ω ↦ ∫ p in Ioc s t ×ˢ univ, W ((p.1, ω), p.2) ∂N ω) F P := by
  rw [← integrable_indicator_iff (ℱ.le s F hF), ← integral_indicator_Ioc_prod]
  exact h.integrable_integral_of_predictable (stronglyMeasurable_indicator_Ioc_prod hW hF t)
    (lintegral_indicator_Ioc_prod_lt_top hF hint)

/-- **The compensation formula between two times.** For `F` in `ℱ s` and a predictable `W` with
`E[1_F ∫_{(s, t] × E} ‖W‖ ds ν(dz)] < ∞`, the integrals of `W` over `(s, t] × E` against `N` and
against its intensity have the same mean on `F`. For `s = 0` and `F = univ` this is the formula on
`(0, t] × E`. -/
theorem setIntegral_setIntegral_Ioc_prod (h : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hW : StronglyMeasurable[ℱ.predictable.prod mE] W) (hF : MeasurableSet[ℱ s] F)
    (hint : ∫⁻ ω in F, ∫⁻ p in Ioc s t ×ˢ univ, ‖W ((p.1, ω), p.2)‖ₑ ∂nnvolume.prod ν ∂P < ∞) :
    ∫ ω in F, ∫ p in Ioc s t ×ˢ univ, W ((p.1, ω), p.2) ∂N ω ∂P =
      ∫ ω in F, ∫ p in Ioc s t ×ˢ univ, W ((p.1, ω), p.2) ∂nnvolume.prod ν ∂P := by
  rw [← integral_indicator (ℱ.le s F hF), ← integral_indicator (ℱ.le s F hF),
    ← integral_indicator_Ioc_prod, ← integral_indicator_Ioc_prod s t F W fun _ ↦ nnvolume.prod ν]
  exact h.integral_integral_eq_of_predictable (stronglyMeasurable_indicator_Ioc_prod hW hF t)
    (lintegral_indicator_Ioc_prod_lt_top hF hint)

end Bochner

end Compensation

end IsFilteredPoissonRandomMeasure

end TauCeti.Probability

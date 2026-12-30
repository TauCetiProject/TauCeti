/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Process.Predictable
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation
public import TauCeti.Probability.RandomMeasure.Filtration
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.GiryMonad
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite
import TauCeti.Probability.Independence.Completion
import TauCeti.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.Intensity
import TauCeti.Probability.Process.Predictable.Field
import TauCeti.Probability.RandomMeasure.Intensity

/-!
# Poisson random measures relative to a filtration

Let `ν` be a measure on a measurable space `E` of marks. A Poisson random measure `N` on
`ℝ≥0 × E` of intensity `ds ⊗ ν` is a Poisson random measure relative to a filtration `ℱ` if at
every time `t` the points of `N` up to time `t` are known to `ℱ t` and the points after time `t`
are independent of `ℱ t`.

For σ-finite `ν` the main theorem is the compensation formula: if `H : ℝ≥0 → Ω → E → [0, ∞]` is
predictable, that is, measurable for the product of the predictable σ-algebra on `ℝ≥0 × Ω` with
the σ-algebra of `E`, then

`𝔼 ∫ H(s, ω, z) N(ds, dz) = 𝔼 ∫ H(s, ω, z) ds ν(dz)`.

Campbell's formula is the case of a deterministic `H`. Joint measurability of `H` does not suffice
for a random one: the indicator that `N` has a point at time `s` has integral `0` against `ds ⊗ ν`
almost surely, while its integral against `N` counts all the points of `N`.

## Main definitions

* `TauCeti.Probability.IsFilteredPoissonRandomMeasure ℱ P N ν`: under `P`, the random measure `N`
  on `ℝ≥0 × E` is Poisson of intensity `ds ⊗ ν` relative to the filtration `ℱ`.

## Main results

* `TauCeti.Probability.isFilteredPoissonRandomMeasure_iff_forall_measurableSet`: the definition in
  terms of the counts of the measurable sets before and after each time.
* `TauCeti.Probability.IsPoissonRandomMeasure.isFilteredPoissonRandomMeasure_restrictFiltration`:
  a Poisson random measure of intensity `ds ⊗ ν` is one relative to its own history.
* `IsFilteredPoissonRandomMeasure.indepFun_comp_restrict_Ioi`: what is known at the time `t` is
  independent of every measurable function of the points after `t`.
* `IsFilteredPoissonRandomMeasure.lintegral_lintegral_eq_of_measurable_predictable`:
  the compensation formula for nonnegative predictable integrands.
* `IsFilteredPoissonRandomMeasure.integral_setIntegral_eq_of_stronglyMeasurable_predictable`:
  the compensation formula for predictable integrands with values in a Banach space that are
  integrable in mean over a measurable subset of `ℝ≥0 × E`, for example `(0, t] × E`.
* `IsFilteredPoissonRandomMeasure.setIntegral_setIntegral_eq_of_stronglyMeasurable_predictable`:
  the same formula on an event of `ℱ s`, over a measurable subset of `(s, ∞) × E`. This is what
  makes compensated sums martingales.
* `IsFilteredPoissonRandomMeasure.ambientNullAugmentation`: adjoining the null events to the
  filtration preserves the property of being a Poisson random measure relative to it.

## References

* J. Poisat, *Lecture notes on jump processes*, §5.1.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, 2nd ed., Springer, 2003,
  Chapter II, §1.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]
  {ℱ 𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}

/-- `N` is a **Poisson random measure relative to the filtration `ℱ`** under `P`, with mark
measure `ν`: it is a Poisson random measure on `ℝ≥0 × E` of intensity `ds ⊗ ν`, at every time `t`
its restriction to `[0, t] × E` is `ℱ t`-measurable, and its restriction to `(t, ∞) × E` is
independent of `ℱ t`. -/
structure IsFilteredPoissonRandomMeasure (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (N : Ω → Measure (ℝ≥0 × E)) (ν : Measure E) : Prop where
  /-- `N` is a Poisson random measure of intensity `ds ⊗ ν`. -/
  isPoissonRandomMeasure : IsPoissonRandomMeasure P N (nnvolume.prod ν)
  /-- The restriction of `N` to `[0, t] × E` is `ℱ t`-measurable. -/
  measurable_restrict_Iic (t : ℝ≥0) : Measurable[ℱ t] fun ω ↦ (N ω).restrict (Iic t ×ˢ univ)
  /-- The restriction of `N` to `(t, ∞) × E` is independent of `ℱ t`. -/
  indep_restrict_Ioi (t : ℝ≥0) :
    Indep (.comap (fun ω ↦ (N ω).restrict (Ioi t ×ˢ univ)) inferInstance) (ℱ t) P

/-- A Poisson random measure of intensity `ds ⊗ ν` is one relative to `ℱ` if and only if, at every
time `t`, the masses of the measurable subsets of `[0, t] × E` are `ℱ t`-measurable and the family
of the masses of the measurable subsets of `(t, ∞) × E` is independent of `ℱ t`. -/
theorem isFilteredPoissonRandomMeasure_iff_forall_measurableSet :
    IsFilteredPoissonRandomMeasure ℱ P N ν ↔
      IsPoissonRandomMeasure P N (nnvolume.prod ν) ∧
        (∀ (t : ℝ≥0) (A : Set (ℝ≥0 × E)), MeasurableSet A →
          Measurable[ℱ t] fun ω ↦ N ω (A ∩ Iic t ×ˢ univ)) ∧
        ∀ t : ℝ≥0, Indep (⨆ (A : Set (ℝ≥0 × E)) (_ : MeasurableSet A),
          MeasurableSpace.comap (fun ω ↦ N ω (A ∩ Ioi t ×ˢ univ)) inferInstance) (ℱ t) P := by
  have hpast (t : ℝ≥0) : (Measurable[ℱ t] fun ω ↦ (N ω).restrict (Iic t ×ˢ univ)) ↔
      ∀ A : Set (ℝ≥0 × E), MeasurableSet A →
        Measurable[ℱ t] fun ω ↦ N ω (A ∩ Iic t ×ˢ univ) := by
    simp only [measurable_iff_comap_le, Measure.measurableSpace_comap_restrict_eq_iSup N,
      iSup_le_iff]
  have hfut (t : ℝ≥0) := Measure.measurableSpace_comap_restrict_eq_iSup N (Ioi t ×ˢ univ)
  simp only [← hpast, ← hfut]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- A Poisson random measure of intensity `ds ⊗ ν` is a Poisson random measure relative to its own
history, the filtration generated by its restrictions to the sets `[0, t] × E`. -/
theorem IsPoissonRandomMeasure.isFilteredPoissonRandomMeasure_restrictFiltration
    (h : IsPoissonRandomMeasure P N (nnvolume.prod ν)) :
    IsFilteredPoissonRandomMeasure
      (restrictFiltration N h.measurable (fun t ↦ Iic t ×ˢ univ)
        (fun _ ↦ measurableSet_Iic.prod .univ) (monotone_Iic.set_prod monotone_const)) P N ν where
  isPoissonRandomMeasure := h
  measurable_restrict_Iic t := measurable_restrict_restrictFiltration _ _ _ t
  indep_restrict_Ioi t := by
    rw [restrictFiltration_apply]
    exact (IndepFun_iff_Indep _ _ P).1
      (h.indepFun_restrict (measurableSet_Ioi.prod .univ) (measurableSet_Iic.prod .univ)
        (Disjoint.set_prod_left (Iic_disjoint_Ioi le_rfl).symm _ _))

namespace IsFilteredPoissonRandomMeasure

/-- A Poisson random measure relative to a filtration is a measurable random measure. -/
theorem measurable (hN : IsFilteredPoissonRandomMeasure ℱ P N ν) : Measurable N :=
  hN.isPoissonRandomMeasure.measurable

/-- A Poisson random measure relative to a filtration is defined on a probability space. -/
theorem isProbabilityMeasure (hN : IsFilteredPoissonRandomMeasure ℱ P N ν) :
    IsProbabilityMeasure P :=
  hN.isPoissonRandomMeasure.isProbabilityMeasure

/-- A Poisson random measure relative to `ℱ` is one relative to every smaller filtration that knows
its points up to each time. -/
theorem of_le (hN : IsFilteredPoissonRandomMeasure ℱ P N ν) (hle : 𝒢 ≤ ℱ)
    (hmeas : ∀ t, Measurable[𝒢 t] fun ω ↦ (N ω).restrict (Iic t ×ˢ univ)) :
    IsFilteredPoissonRandomMeasure 𝒢 P N ν where
  isPoissonRandomMeasure := hN.isPoissonRandomMeasure
  measurable_restrict_Iic := hmeas
  indep_restrict_Ioi t := indep_of_indep_of_le_right (hN.indep_restrict_Ioi t) (hle t)

/-- A Poisson random measure relative to `ℱ` is one relative to the filtration obtained by adjoining
the measurable null events to `ℱ`. -/
theorem ambientNullAugmentation (hN : IsFilteredPoissonRandomMeasure ℱ P N ν) :
    IsFilteredPoissonRandomMeasure (Filtration.ambientNullAugmentation P ℱ) P N ν where
  isPoissonRandomMeasure := hN.isPoissonRandomMeasure
  measurable_restrict_Iic t := (hN.measurable_restrict_Iic t).mono
    ((Filtration.ambientNullAugmentation P).le_closure ℱ t) le_rfl
  indep_restrict_Ioi t := (hN.indep_restrict_Ioi t).ambientNullAugmentation_right

/-- The mass of a measurable subset of `[0, t] × E` is `ℱ t`-measurable. -/
theorem measurable_apply (hN : IsFilteredPoissonRandomMeasure ℱ P N ν) {t : ℝ≥0}
    {A : Set (ℝ≥0 × E)} (hA : MeasurableSet A) (hAt : A ⊆ Iic t ×ˢ univ) :
    Measurable[ℱ t] fun ω ↦ N ω A := by
  have h := (Measure.measurable_coe hA).comp (hN.measurable_restrict_Iic t)
  simpa only [Function.comp_def, Measure.restrict_apply hA, inter_eq_left.2 hAt] using h

/-- The mass of a measurable subset of `(t, ∞) × E` is independent of `ℱ t`. -/
theorem indep_apply (hN : IsFilteredPoissonRandomMeasure ℱ P N ν) {t : ℝ≥0}
    {A : Set (ℝ≥0 × E)} (hA : MeasurableSet A) (hAt : A ⊆ Ioi t ×ˢ univ) :
    Indep (.comap (fun ω ↦ N ω A) inferInstance) (ℱ t) P := by
  refine indep_of_indep_of_le_left (hN.indep_restrict_Ioi t) (measurable_iff_comap_le.1 ?_)
  have h := (Measure.measurable_coe hA).comp
    (comap_measurable fun ω ↦ (N ω).restrict (Ioi t ×ˢ univ))
  simpa only [Function.comp_def, Measure.restrict_apply hA, inter_eq_left.2 hAt] using h

/-- A random variable known at the time `t` is independent of every measurable function of the
restriction of `N` to `(t, ∞) × E`. -/
theorem indepFun_comp_restrict_Ioi {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν) {t : ℝ≥0} {c : Ω → β} (hc : Measurable[ℱ t] c)
    {φ : Measure (ℝ≥0 × E) → γ} (hφ : Measurable φ) :
    IndepFun c (fun ω ↦ φ ((N ω).restrict (Ioi t ×ˢ univ))) P :=
  (IndepFun_iff_Indep _ _ _).2 <| indep_of_indep_of_le_right
    (indep_of_indep_of_le_left (hN.indep_restrict_Ioi t).symm hc.comap_le)
    (hφ.comp (comap_measurable _)).comap_le

/-- On an event `F` of `ℱ t`, the mean mass of a measurable subset `A` of `(t, ∞) × E` is
`P F` times the intensity of `A`. -/
theorem setLIntegral_apply (hN : IsFilteredPoissonRandomMeasure ℱ P N ν) {t : ℝ≥0} {F : Set Ω}
    (hF : MeasurableSet[ℱ t] F) {A : Set (ℝ≥0 × E)} (hA : MeasurableSet A)
    (hAt : A ⊆ Ioi t ×ˢ univ) :
    ∫⁻ ω in F, N ω A ∂P = P F * nnvolume.prod ν A := by
  have hNA : Measurable fun ω ↦ N ω A := (Measure.measurable_coe hA).comp hN.measurable
  have h := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    (ℱ.le t) hNA.comap_le (hN.indep_apply hA hAt).symm
    (Measurable.indicator (f := fun _ ↦ (1 : ℝ≥0∞)) measurable_const hF)
    (comap_measurable fun ω ↦ N ω A)
  rw [hN.isPoissonRandomMeasure.lintegral_apply hA, lintegral_indicator_const (ℱ.le t _ hF),
    one_mul] at h
  rw [← h, ← lintegral_indicator (ℱ.le t _ hF)]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : ω ∈ F <;> simp [hω]

/-! ### The compensation formula -/

section Compensation

/-- The σ-algebra of the predictable integrands is generated by rectangles whose preimages under
`(ω, (s, z)) ↦ ((s, ω), z)` are products `F ×ˢ B` with `Λ B < ∞`, on which the mean mass of `N`
is the intensity `Λ = ds ⊗ ν`. -/
private theorem exists_preimage_eq_prod [SFinite ν] (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    {u : Set ((ℝ≥0 × Ω) × E)}
    (hu : u ∈ image2 (· ×ˢ ·) ℱ.elementarySets {A | MeasurableSet A ∧ ν A < ∞}) :
    ∃ (F : Set Ω) (B : Set (ℝ≥0 × E)), MeasurableSet F ∧ MeasurableSet B ∧
      (fun q : Ω × (ℝ≥0 × E) ↦ ((q.2.1, q.1), q.2.2)) ⁻¹' u = F ×ˢ B ∧
      nnvolume.prod ν B ≠ ∞ ∧ ∫⁻ ω in F, N ω B ∂P = P F * nnvolume.prod ν B := by
  obtain ⟨R, hR, A, ⟨hA, hνA⟩, rfl⟩ := hu
  rcases ℱ.mem_elementarySets_iff.1 hR with ⟨F, hF, rfl⟩ | ⟨s, t, F, hF, rfl⟩
  · -- The slice at time `0` has intensity zero, so almost surely `N` has no point there.
    have hB : MeasurableSet (({⊥} : Set ℝ≥0) ×ˢ A) := (measurableSet_singleton _).prod hA
    have h0 : nnvolume.prod ν (({⊥} : Set ℝ≥0) ×ˢ A) = 0 := by
      rw [Measure.prod_prod, measure_singleton, zero_mul]
    refine ⟨F, {⊥} ×ˢ A, ℱ.le _ _ hF, hB, by ext; simp only [mem_preimage, mem_prod]; tauto,
      h0.trans_ne ENNReal.zero_ne_top, ?_⟩
    rw [h0, mul_zero]
    exact lintegral_eq_zero_of_ae_eq_zero
      (ae_restrict_of_ae (hN.isPoissonRandomMeasure.ae_eq_zero h0))
  · refine ⟨F, Ioc s t ×ˢ A, ℱ.le _ _ hF, measurableSet_Ioc.prod hA,
      by ext; simp only [mem_preimage, mem_prod]; tauto, ?_,
      hN.setLIntegral_apply hF (measurableSet_Ioc.prod hA)
        (prod_mono Ioc_subset_Ioi_self (subset_univ A))⟩
    rw [Measure.nnvolume_prod_Ioc]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hνA.ne

/-- The mean measures of `N` and of its intensity on `ℝ≥0 × Ω × E` agree on the σ-algebra of the
predictable integrands. -/
private theorem map_compProd_eq_map_prod [SigmaFinite ν]
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν) {κ : Kernel Ω (ℝ≥0 × E)} [IsSFiniteKernel κ]
    (hκ : ∀ᵐ ω ∂P, κ ω = N ω) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    (P ⊗ₘ κ).map (fun q : Ω × (ℝ≥0 × E) ↦ ((q.2.1, q.1), q.2.2)) =
      (P.prod (nnvolume.prod ν)).map (fun q : Ω × (ℝ≥0 × E) ↦ ((q.2.1, q.1), q.2.2)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have := hN.isProbabilityMeasure
  have he := ℱ.measurable_prodMk_predictable_prod (E := E)
  have hgen := ℱ.predictable_prod_eq_generateFrom ν
  have hmeas {u} (hu : u ∈ image2 (· ×ˢ ·) ℱ.elementarySets {A | MeasurableSet A ∧ ν A < ∞}) :
      MeasurableSet u := hgen.ge u (MeasurableSpace.measurableSet_generateFrom hu)
  obtain ⟨B, hBmem, hBuniv⟩ := ℱ.isCountablySpanning_elementarySets.prod
    ν.isCountablySpanning_measurableSet_measure_lt_top
  refine (Measure.ext_of_generateFrom_of_iUnion _ B hgen
    (ℱ.isPiSystem_image2_prod_elementarySets ν) hBuniv hBmem (fun n ↦ ?_) fun u hu ↦ ?_).symm
  · obtain ⟨F, B', -, -, hpre, hfin, -⟩ := hN.exists_preimage_eq_prod (hBmem n)
    rw [Measure.map_apply he (hmeas (hBmem n)), hpre, Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top P F) hfin
  · obtain ⟨F, B', hF, hB', hpre, -, hval⟩ := hN.exists_preimage_eq_prod hu
    rw [Measure.map_apply he (hmeas hu), Measure.map_apply he (hmeas hu), hpre, Measure.prod_prod,
      Measure.compProd_apply_prod hF hB', ← hval]
    exact lintegral_congr_ae (ae_restrict_of_ae (hκ.mono fun ω hω ↦ by simp only [hω]))

/-- A predictable integrand has the same image measure under the mean measure of `N` as under that
of its intensity. -/
private theorem identDistrib_of_measurable_predictable [SigmaFinite ν]
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν) {κ : Kernel Ω (ℝ≥0 × E)} [IsSFiniteKernel κ]
    (hκ : ∀ᵐ ω ∂P, κ ω = N ω) {γ : Type*} [MeasurableSpace γ] {f : (ℝ≥0 × Ω) × E → γ}
    (hf : Measurable[ℱ.predictable.prod mE] f) :
    IdentDistrib (fun q : Ω × (ℝ≥0 × E) ↦ f ((q.2.1, q.1), q.2.2))
      (fun q : Ω × (ℝ≥0 × E) ↦ f ((q.2.1, q.1), q.2.2)) (P ⊗ₘ κ) (P.prod (nnvolume.prod ν)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have he : Measurable fun q : Ω × (ℝ≥0 × E) ↦ ((q.2.1, q.1), q.2.2) :=
    ℱ.measurable_prodMk_predictable_prod
  have hid : IdentDistrib (fun q : Ω × (ℝ≥0 × E) ↦ ((q.2.1, q.1), q.2.2))
      (fun q ↦ ((q.2.1, q.1), q.2.2)) (P ⊗ₘ κ) (P.prod (nnvolume.prod ν)) :=
    ⟨he.aemeasurable, he.aemeasurable, hN.map_compProd_eq_map_prod hκ⟩
  exact hid.comp hf

/-- **The compensation formula.** Let `N` be a Poisson random measure relative to `ℱ` whose mark
measure `ν` is σ-finite, and let `H ≥ 0` be predictable, that is, measurable for the product of the
predictable σ-algebra with that of `E`. Then `𝔼 ∫ H dN = 𝔼 ∫ H ds dν`, an identity in `[0, ∞]`. -/
theorem lintegral_lintegral_eq_of_measurable_predictable [SigmaFinite ν]
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν) {H : ℝ≥0 → Ω → E → ℝ≥0∞}
    (hH : Measurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ H p.1.1 p.1.2 p.2) :
    ∫⁻ ω, ∫⁻ p, H p.1 ω p.2 ∂N ω ∂P = ∫⁻ ω, ∫⁻ p, H p.1 ω p.2 ∂(nnvolume.prod ν) ∂P := by
  have := hN.isProbabilityMeasure
  have : SigmaFinite (Measure.intensity P N) :=
    hN.isPoissonRandomMeasure.intensity_eq ▸ inferInstance
  obtain ⟨κ, _, hκ⟩ := Measure.exists_isSFiniteKernel_ae_eq (P := P) hN.measurable.aemeasurable
  have hHe : Measurable fun q : Ω × (ℝ≥0 × E) ↦ H q.2.1 q.1 q.2.2 :=
    hH.comp ℱ.measurable_prodMk_predictable_prod
  calc ∫⁻ ω, ∫⁻ p, H p.1 ω p.2 ∂N ω ∂P
      = ∫⁻ ω, ∫⁻ p, H p.1 ω p.2 ∂κ ω ∂P :=
        lintegral_congr_ae (hκ.mono fun ω hω ↦ by simp only [hω])
    _ = ∫⁻ q, H q.2.1 q.1 q.2.2 ∂(P ⊗ₘ κ) := (Measure.lintegral_compProd hHe).symm
    _ = ∫⁻ q, H q.2.1 q.1 q.2.2 ∂(P.prod (nnvolume.prod ν)) :=
        (hN.identDistrib_of_measurable_predictable hκ hH).lintegral_eq
    _ = ∫⁻ ω, ∫⁻ p, H p.1 ω p.2 ∂(nnvolume.prod ν) ∂P := lintegral_prod _ hHe.aemeasurable

variable {G : Type*} [NormedAddCommGroup G] {h : ℝ≥0 → Ω → E → G} {K : Set (ℝ≥0 × E)}

/-- The random measure `N` agrees almost surely with an s-finite kernel `κ` such that, for a
predictable `h` whose norm has a finite mean integral over `K`, the restriction of `h` to `K` is
integrable for the joint measure on `Ω × (ℝ≥0 × E)` given by the intensity of `N`, and has the same
image measure under the joint measure given by `κ`. -/
private theorem exists_identDistrib_indicator_compProd [SigmaFinite ν] [MeasurableSpace G]
    [BorelSpace G] (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hh : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ h p.1.1 p.1.2 p.2)
    (hK : MeasurableSet K)
    (hfin : ∫⁻ ω, ∫⁻ p in K, ‖h p.1 ω p.2‖ₑ ∂(nnvolume.prod ν) ∂P ≠ ∞) :
    ∃ κ : Kernel Ω (ℝ≥0 × E), IsSFiniteKernel κ ∧ (∀ᵐ ω ∂P, κ ω = N ω) ∧
      Integrable (fun q : Ω × (ℝ≥0 × E) ↦ K.indicator (fun p ↦ h p.1 q.1 p.2) q.2)
        (P.prod (nnvolume.prod ν)) ∧
      IdentDistrib (fun q : Ω × (ℝ≥0 × E) ↦ K.indicator (fun p ↦ h p.1 q.1 p.2) q.2)
        (fun q : Ω × (ℝ≥0 × E) ↦ K.indicator (fun p ↦ h p.1 q.1 p.2) q.2)
        (P ⊗ₘ κ) (P.prod (nnvolume.prod ν)) := by
  have := hN.isProbabilityMeasure
  have : SigmaFinite (Measure.intensity P N) :=
    hN.isPoissonRandomMeasure.intensity_eq ▸ inferInstance
  obtain ⟨κ, _, hκ⟩ := Measure.exists_isSFiniteKernel_ae_eq (P := P) hN.measurable.aemeasurable
  -- The restriction of `h` to `K` is again predictable: it is the indicator of the preimage `S`.
  let S : Set ((ℝ≥0 × Ω) × E) := (fun p ↦ (p.1.1, p.2)) ⁻¹' K
  have hS : MeasurableSet[ℱ.predictable.prod mE] S :=
    ((ℱ.measurable_fst_predictable.comp measurable_fst).prodMk measurable_snd) hK
  have hind := hh.indicator hS
  have hSK (q : Ω × (ℝ≥0 × E)) :
      S.indicator (fun p ↦ h p.1.1 p.1.2 p.2) ((q.2.1, q.1), q.2.2) =
        K.indicator (fun p ↦ h p.1 q.1 p.2) q.2 := by
    classical simp only [S, indicator_apply, mem_preimage]
  have hid := hN.identDistrib_of_measurable_predictable hκ hind.measurable
  have hmeas := hind.comp_measurable (ℱ.measurable_prodMk_predictable_prod (E := E))
  simp only [Function.comp_def, hSK] at hid hmeas
  refine ⟨κ, inferInstance, hκ, ⟨hmeas.aestronglyMeasurable, ?_⟩, hid⟩
  rw [hasFiniteIntegral_def, lintegral_prod _ hmeas.eNorm.aemeasurable]
  simpa only [eNorm_indicator_eq_indicator_eNorm, lintegral_indicator hK] using hfin.lt_top

/-- Let `h` be predictable with `𝔼 ∫_K ‖h‖ ds dν < ∞`. Then almost surely `h` is integrable over
`K` against `N`. -/
theorem ae_integrableOn_of_stronglyMeasurable_predictable [SigmaFinite ν]
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hh : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ h p.1.1 p.1.2 p.2)
    (hK : MeasurableSet K)
    (hfin : ∫⁻ ω, ∫⁻ p in K, ‖h p.1 ω p.2‖ₑ ∂(nnvolume.prod ν) ∂P ≠ ∞) :
    ∀ᵐ ω ∂P, IntegrableOn (fun p ↦ h p.1 ω p.2) K (N ω) := by
  have := hN.isProbabilityMeasure
  borelize G
  obtain ⟨κ, _, hκ, hint', hid⟩ := hN.exists_identDistrib_indicator_compProd hh hK hfin
  have hint := hid.integrable_iff.2 hint'
  filter_upwards [((Measure.integrable_compProd_iff hint.aestronglyMeasurable).1 hint).1, hκ]
    with ω hω hωκ
  rwa [hωκ, integrable_indicator_iff hK] at hω

variable [NormedSpace ℝ G]

/-- Let `h` be predictable with `𝔼 ∫_K ‖h‖ ds dν < ∞`. Then the random variable `∫_K h dN` is
integrable. -/
theorem integrable_setIntegral_of_stronglyMeasurable_predictable [SigmaFinite ν]
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hh : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ h p.1.1 p.1.2 p.2)
    (hK : MeasurableSet K)
    (hfin : ∫⁻ ω, ∫⁻ p in K, ‖h p.1 ω p.2‖ₑ ∂(nnvolume.prod ν) ∂P ≠ ∞) :
    Integrable (fun ω ↦ ∫ p in K, h p.1 ω p.2 ∂N ω) P := by
  have := hN.isProbabilityMeasure
  borelize G
  obtain ⟨κ, _, hκ, hint', hid⟩ := hN.exists_identDistrib_indicator_compProd hh hK hfin
  have hint := hid.integrable_iff.2 hint'
  refine hint.integral_measure_compProd.congr (hκ.mono fun ω hω ↦ ?_)
  simp only [hω, integral_indicator hK]

/-- **The compensation formula for integrable integrands.** Let `N` be a Poisson random measure
relative to `ℱ` whose mark measure `ν` is σ-finite, let `K` be a measurable subset of `ℝ≥0 × E`, for
example `(0, t] × E`, and let `h` be predictable with `𝔼 ∫_K ‖h‖ ds dν < ∞`. Then
`𝔼 ∫_K h dN = 𝔼 ∫_K h ds dν`. -/
theorem integral_setIntegral_eq_of_stronglyMeasurable_predictable [SigmaFinite ν]
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hh : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ h p.1.1 p.1.2 p.2)
    (hK : MeasurableSet K)
    (hfin : ∫⁻ ω, ∫⁻ p in K, ‖h p.1 ω p.2‖ₑ ∂(nnvolume.prod ν) ∂P ≠ ∞) :
    ∫ ω, ∫ p in K, h p.1 ω p.2 ∂N ω ∂P =
      ∫ ω, ∫ p in K, h p.1 ω p.2 ∂(nnvolume.prod ν) ∂P := by
  have := hN.isProbabilityMeasure
  borelize G
  obtain ⟨κ, _, hκ, hint', hid⟩ := hN.exists_identDistrib_indicator_compProd hh hK hfin
  have heq := hid.integral_eq
  rw [Measure.integral_compProd (hid.integrable_iff.2 hint'), integral_prod _ hint'] at heq
  simp only [integral_indicator hK] at heq
  rw [← heq]
  exact integral_congr_ae (hκ.mono fun ω hω ↦ by simp only [hω])

end Compensation

/-! ### The compensation formula on an event of the present -/

section Event

variable {G : Type*} [NormedAddCommGroup G] {h : ℝ≥0 → Ω → E → G} {K : Set (ℝ≥0 × E)} {s : ℝ≥0}
  {F : Set Ω}

/-- Let `F` be an event of `ℱ s` and `K ⊆ (s, ∞) × E`. A predictable integrand with a finite mean
absolute integral over `K` on `F` agrees on `K` with a predictable integrand which is `0` outside
`F` and has a finite mean absolute integral over `K`. -/
private theorem exists_stronglyMeasurable_predictable_eq_indicator
    (hh : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ h p.1.1 p.1.2 p.2)
    (hF : MeasurableSet[ℱ s] F) (hK : MeasurableSet K) (hKs : K ⊆ Ioi s ×ˢ univ)
    (hfin : ∫⁻ ω in F, ∫⁻ p in K, ‖h p.1 ω p.2‖ₑ ∂(nnvolume.prod ν) ∂P ≠ ∞) :
    ∃ h' : ℝ≥0 → Ω → E → G,
      StronglyMeasurable[ℱ.predictable.prod inferInstance]
        (fun p : (ℝ≥0 × Ω) × E ↦ h' p.1.1 p.1.2 p.2) ∧
      (∀ ω, ∀ p ∈ K, h' p.1 ω p.2 = F.indicator (fun ω ↦ h p.1 ω p.2) ω) ∧
      ∫⁻ ω, ∫⁻ p in K, ‖h' p.1 ω p.2‖ₑ ∂(nnvolume.prod ν) ∂P ≠ ∞ := by
  classical
  have heq (ω : Ω) (p : ℝ≥0 × E) (hp : p ∈ K) :
      ((Ioi s ×ˢ F) ×ˢ univ).indicator (fun q : (ℝ≥0 × Ω) × E ↦ h q.1.1 q.1.2 q.2)
        ((p.1, ω), p.2) = F.indicator (fun ω ↦ h p.1 ω p.2) ω := by
    simp [indicator_apply, (hKs hp).1.out]
  refine ⟨fun r ω z ↦ ((Ioi s ×ˢ F) ×ˢ univ).indicator (fun q ↦ h q.1.1 q.1.2 q.2) ((r, ω), z),
    hh.indicator ((measurableSet_predictable_Ioi_prod hF).prod .univ), heq, ?_⟩
  rw [← lintegral_indicator (ℱ.le s F hF)] at hfin
  refine (lintegral_congr fun ω ↦ ?_).trans_ne hfin
  refine (setLIntegral_congr_fun hK fun p hp ↦ congrArg (‖·‖ₑ) (heq ω p hp)).trans ?_
  by_cases hω : ω ∈ F <;> simp [hω]

/-- If an integrand agrees on `K` with `1_F h`, then its integral over `K` is `1_F ∫_K h`. -/
private theorem setIntegral_eq_indicator [NormedSpace ℝ G] (hK : MeasurableSet K)
    {h' : ℝ≥0 → Ω → E → G}
    (heq : ∀ ω, ∀ p ∈ K, h' p.1 ω p.2 = F.indicator (fun ω ↦ h p.1 ω p.2) ω)
    (M : Ω → Measure (ℝ≥0 × E)) :
    (fun ω ↦ ∫ p in K, h' p.1 ω p.2 ∂M ω) = F.indicator fun ω ↦ ∫ p in K, h p.1 ω p.2 ∂M ω := by
  ext ω
  rw [setIntegral_congr_fun hK (heq ω)]
  by_cases hω : ω ∈ F <;> simp [hω]

/-- Let `F` be an event of `ℱ s`, let `K` be a measurable subset of `(s, ∞) × E` and let `h` be
predictable with `𝔼 [1_F ∫_K ‖h‖ ds dν] < ∞`. Then almost surely on `F`, `h` is integrable over `K`
against `N`. -/
theorem ae_restrict_integrableOn_of_stronglyMeasurable_predictable [SigmaFinite ν]
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hh : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ h p.1.1 p.1.2 p.2)
    (hF : MeasurableSet[ℱ s] F) (hK : MeasurableSet K) (hKs : K ⊆ Ioi s ×ˢ univ)
    (hfin : ∫⁻ ω in F, ∫⁻ p in K, ‖h p.1 ω p.2‖ₑ ∂(nnvolume.prod ν) ∂P ≠ ∞) :
    ∀ᵐ ω ∂P.restrict F, IntegrableOn (fun p ↦ h p.1 ω p.2) K (N ω) := by
  obtain ⟨h', hh', heq, hfin'⟩ :=
    exists_stronglyMeasurable_predictable_eq_indicator hh hF hK hKs hfin
  rw [ae_restrict_iff' (ℱ.le s F hF)]
  filter_upwards [hN.ae_integrableOn_of_stronglyMeasurable_predictable hh' hK hfin'] with ω hω hωF
  exact hω.congr_fun (fun p hp ↦ (heq ω p hp).trans (indicator_of_mem hωF _)) hK

variable [NormedSpace ℝ G]

/-- Let `F` be an event of `ℱ s`, let `K` be a measurable subset of `(s, ∞) × E` and let `h` be
predictable with `𝔼 [1_F ∫_K ‖h‖ ds dν] < ∞`. Then `∫_K h dN` is integrable on `F`. -/
theorem integrableOn_setIntegral_of_stronglyMeasurable_predictable [SigmaFinite ν]
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hh : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ h p.1.1 p.1.2 p.2)
    (hF : MeasurableSet[ℱ s] F) (hK : MeasurableSet K) (hKs : K ⊆ Ioi s ×ˢ univ)
    (hfin : ∫⁻ ω in F, ∫⁻ p in K, ‖h p.1 ω p.2‖ₑ ∂(nnvolume.prod ν) ∂P ≠ ∞) :
    IntegrableOn (fun ω ↦ ∫ p in K, h p.1 ω p.2 ∂N ω) F P := by
  obtain ⟨h', hh', heq, hfin'⟩ :=
    exists_stronglyMeasurable_predictable_eq_indicator hh hF hK hKs hfin
  rw [← integrable_indicator_iff (ℱ.le s F hF), ← setIntegral_eq_indicator hK heq]
  exact hN.integrable_setIntegral_of_stronglyMeasurable_predictable hh' hK hfin'

/-- **The compensation formula on an event of the present.** Let `F` be an event of `ℱ s`, let `K`
be a measurable subset of `(s, ∞) × E`, for example `(s, t] × E`, and let `h` be predictable with
`𝔼 [1_F ∫_K ‖h‖ ds dν] < ∞`. Then `𝔼 [1_F ∫_K h dN] = 𝔼 [1_F ∫_K h ds dν]`. -/
theorem setIntegral_setIntegral_eq_of_stronglyMeasurable_predictable [SigmaFinite ν]
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hh : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ h p.1.1 p.1.2 p.2)
    (hF : MeasurableSet[ℱ s] F) (hK : MeasurableSet K) (hKs : K ⊆ Ioi s ×ˢ univ)
    (hfin : ∫⁻ ω in F, ∫⁻ p in K, ‖h p.1 ω p.2‖ₑ ∂(nnvolume.prod ν) ∂P ≠ ∞) :
    ∫ ω in F, ∫ p in K, h p.1 ω p.2 ∂N ω ∂P =
      ∫ ω in F, ∫ p in K, h p.1 ω p.2 ∂(nnvolume.prod ν) ∂P := by
  obtain ⟨h', hh', heq, hfin'⟩ :=
    exists_stronglyMeasurable_predictable_eq_indicator hh hF hK hKs hfin
  rw [← integral_indicator (ℱ.le s F hF), ← integral_indicator (ℱ.le s F hF),
    ← setIntegral_eq_indicator hK heq, ← setIntegral_eq_indicator hK heq fun _ ↦ nnvolume.prod ν]
  exact hN.integral_setIntegral_eq_of_stronglyMeasurable_predictable hh' hK hfin'

end Event

end IsFilteredPoissonRandomMeasure

end TauCeti.Probability

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Kernel.Finite

/-!
# Integrating against measurable families of measures

Let `μ : α → Measure β` be a family of measures on `β` indexed by a measure space `(α, ν)` whose
set evaluations `a ↦ μ a t` are `ν`-almost everywhere measurable for every measurable set `t`
(with an exceptional `ν`-null set that may depend on `t`). Neither Giry measurability of `μ` nor
an s-finite kernel structure is required.

When almost every slice `μ a` has finite total mass, the section measures
`a ↦ μ a (Prod.mk a ⁻¹' t)` of any measurable set `t ⊆ α × β` are `ν`-almost everywhere measurable.
Consequently, integrating a jointly measurable nonnegative function gives a `ν`-almost everywhere
measurable function, and integrating a jointly strongly measurable function with values in any
normed real vector space gives a `ν`-almost everywhere strongly measurable function. No uniform
mass bound, integrability of the total mass, or separability/completeness of the codomain is
required.

For parameter-independent integrands `g : β → ℝ≥0∞` or `g : β → F`, the almost-everywhere
finiteness hypothesis on `μ a` is unnecessary as well: setwise almost-everywhere measurability of
`μ` alone suffices.

When the measure itself is the parameter, the integral of a jointly measurable function is jointly
measurable in the measure and in a further parameter on the measures that are finite on each set of
a fixed countable cover.

## Main results

* `MeasurableSet.aemeasurable_measure_prodMk_left`: almost-everywhere measurability of section
  measures `a ↦ μ a (Prod.mk a ⁻¹' t)` for a measurable set `t ⊆ α × β`.
* `Measurable.aemeasurable_lintegral_measure`: almost-everywhere measurability of nonnegative
  integrals of jointly measurable functions against a family with almost-everywhere finite slices.
* `MeasureTheory.StronglyMeasurable.aestronglyMeasurable_integral_measure`: almost-everywhere
  strong measurability of Bochner integrals of jointly strongly measurable functions against such
  a family.
* `Measurable.aemeasurable_lintegral_of_aemeasurable_measure`,
  `MeasureTheory.StronglyMeasurable.aestronglyMeasurable_integral_of_aemeasurable_measure`:
  almost-everywhere (strong) measurability of integrals of parameter-independent integrands,
  without finiteness or σ-finiteness hypotheses.
* `Measurable.indicator_lintegral_measure`: joint measurability of `(a, μ) ↦ ∫⁻ y, f a y ∂μ` on
  the measures `μ` that are finite on each set of a countable measurable cover.
-/

public section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : α → Measure β}
  {ν : Measure α}

/-- Measurable nonnegative integrands have `ν`-almost everywhere measurable integrals against any
family of measures `μ` with `ν`-almost everywhere measurable values on measurable sets. -/
theorem Measurable.aemeasurable_lintegral_of_aemeasurable_measure {g : β → ℝ≥0∞} (hg : Measurable g)
    (hμ : ∀ t, MeasurableSet t → AEMeasurable (fun y ↦ μ y t) ν) :
    AEMeasurable (fun y ↦ ∫⁻ x, g x ∂μ y) ν := by
  refine Measurable.ennreal_induction ?_ ?_ ?_ hg
  · intro c t ht
    simp_rw [lintegral_indicator_const ht]
    exact (hμ t ht).const_mul c
  · intro g h _ hg _ ihg ihh
    simp_rw [Pi.add_apply, lintegral_add_left hg]
    exact ihg.add ihh
  · intro g hg hmono ih
    have heq (y : α) : (∫⁻ x, ⨆ n, g n x ∂μ y) = ⨆ n, ∫⁻ x, g n x ∂μ y :=
      lintegral_iSup hg hmono
    simp_rw [heq]
    exact AEMeasurable.iSup ih

/-- Adapting `MeasureTheory.StronglyMeasurable.integral_kernel` in
`Mathlib.Probability.Kernel.MeasurableIntegral` from measurable kernels to families of measures
with `ν`-almost everywhere measurable evaluations on measurable sets: if `g : β → F` is strongly
measurable, then `y ↦ ∫ x, g x ∂μ y` is `ν`-almost everywhere strongly measurable. Neither
completeness of `F` nor σ-finiteness of `μ y` is assumed. -/
theorem MeasureTheory.StronglyMeasurable.aestronglyMeasurable_integral_of_aemeasurable_measure
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : β → F} (hg : StronglyMeasurable g)
    (hμ : ∀ t, MeasurableSet t → AEMeasurable (fun y ↦ μ y t) ν) :
    AEStronglyMeasurable (fun y ↦ ∫ x, g x ∂μ y) ν := by
  by_cases hF : CompleteSpace F; swap
  · simp [integral_of_not_completeSpace hF, aestronglyMeasurable_const]
  borelize F
  have : TopologicalSpace.SeparableSpace (range g ∪ {0} : Set F) :=
    hg.separableSpace_range_union_singleton
  let s : ℕ → SimpleFunc β F := SimpleFunc.approxOn _ hg.measurable (range g ∪ {0}) 0 (by simp)
  let g' (n : ℕ) : α → F := {y | Integrable g (μ y)}.indicator fun y ↦ (s n).integral (μ y)
  have hint_set : NullMeasurableSet {y | Integrable g (μ y)} ν := by
    simp_rw [Integrable, hg.aestronglyMeasurable, true_and, HasFiniteIntegral]
    exact (hg.eNorm.aemeasurable_lintegral_of_aemeasurable_measure hμ).nullMeasurable
      measurableSet_Iio
  refine aestronglyMeasurable_of_tendsto_ae (f := g') atTop (fun n ↦ ?_) (Eventually.of_forall ?_)
  · refine AEStronglyMeasurable.indicator₀ ?_ hint_set
    simp_rw [SimpleFunc.integral_eq]
    refine Finset.aestronglyMeasurable_fun_sum _ fun _ _ ↦ ?_
    exact (hμ _ ((s n).measurableSet_fiber _)).ennreal_toReal.aestronglyMeasurable.smul_const _
  · intro y
    by_cases hgy : Integrable g (μ y)
    · simp only [mem_ofPred_eq, hgy, indicator_of_mem, g']
      apply tendsto_integral_approxOn_of_measurable_of_range_subset _ hgy
      exact subset_rfl
    · simp [g', hgy, integral_undef]

/-- For a family of measures `μ` with `ν`-almost everywhere measurable values on measurable sets and
`ν`-almost everywhere finite total mass, the section measures `a ↦ μ a (Prod.mk a ⁻¹' t)` of a
measurable set `t ⊆ α × β` are `ν`-almost everywhere measurable. The proof adapts Mathlib's
`ProbabilityTheory.Kernel.measurable_kernel_prodMk_left_of_finite`, the analogous result for a
measurable kernel all of whose slices are finite. -/
theorem MeasurableSet.aemeasurable_measure_prodMk_left {t : Set (α × β)} (ht : MeasurableSet t)
    (hμ : ∀ s, MeasurableSet s → AEMeasurable (fun a ↦ μ a s) ν)
    (hμfin : ∀ᵐ a ∂ν, μ a univ ≠ ∞) :
    AEMeasurable (fun a ↦ μ a (Prod.mk a ⁻¹' t)) ν := by
  induction t, ht
    using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => simp [aemeasurable_const]
  | basic t ht =>
    simp only [mem_image2, mem_ofPred_eq] at ht
    obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := ht
    have heq : (fun a ↦ μ a (Prod.mk a ⁻¹' (t₁ ×ˢ t₂))) = t₁.indicator fun a ↦ μ a t₂ := by
      ext a
      by_cases ha : a ∈ t₁ <;> simp [ha]
    rw [heq]
    exact (hμ t₂ ht₂).indicator ht₁
  | compl t htm iht =>
    refine ((hμ univ .univ).sub iht).congr ?_
    filter_upwards [hμfin] with a ha
    rw [Pi.sub_apply, preimage_compl,
      measure_compl (measurable_prodMk_left htm) (measure_ne_top_of_subset (subset_univ _) ha)]
  | iUnion f hdisj hf_meas ih =>
    have heq (a : α) : μ a (Prod.mk a ⁻¹' ⋃ i, f i) = ∑' i, μ a (Prod.mk a ⁻¹' f i) := by
      rw [preimage_iUnion, measure_iUnion (hdisj.mono fun _ _ ↦ .preimage _)
        fun i ↦ measurable_prodMk_left (hf_meas i)]
    simp_rw [heq]
    exact AEMeasurable.tsum ih

/-- Integrating a jointly measurable nonnegative function against a family of measures with
`ν`-almost everywhere measurable values on measurable sets and `ν`-almost everywhere finite total
mass gives a `ν`-almost everywhere measurable function. -/
theorem Measurable.aemeasurable_lintegral_measure {f : α → β → ℝ≥0∞}
    (hf : Measurable (uncurry f))
    (hμ : ∀ t, MeasurableSet t → AEMeasurable (fun a ↦ μ a t) ν)
    (hμfin : ∀ᵐ a ∂ν, μ a univ ≠ ∞) :
    AEMeasurable (fun a ↦ ∫⁻ x, f a x ∂μ a) ν := by
  -- Push each `μ a` forward to the slice `{a} × β`, so that the integrand no longer depends on `a`.
  have hmap (t : Set (α × β)) (ht : MeasurableSet t) :
      AEMeasurable (fun a ↦ (μ a).map (Prod.mk a) t) ν := by
    simpa only [Measure.map_apply measurable_prodMk_left ht] using
      ht.aemeasurable_measure_prodMk_left hμ hμfin
  simpa only [lintegral_map hf measurable_prodMk_left, uncurry_apply_pair] using
    hf.aemeasurable_lintegral_of_aemeasurable_measure hmap

/-- Integrating a jointly strongly measurable function against a family of measures with `ν`-almost
everywhere measurable values on measurable sets and `ν`-almost everywhere finite total mass gives a
`ν`-almost everywhere strongly measurable function. The codomain needs no measurable-space,
separability or completeness assumptions. -/
theorem MeasureTheory.StronglyMeasurable.aestronglyMeasurable_integral_measure
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : α → β → F}
    (hf : StronglyMeasurable (uncurry f))
    (hμ : ∀ t, MeasurableSet t → AEMeasurable (fun a ↦ μ a t) ν)
    (hμfin : ∀ᵐ a ∂ν, μ a univ ≠ ∞) :
    AEStronglyMeasurable (fun a ↦ ∫ x, f a x ∂μ a) ν := by
  have hmap (t : Set (α × β)) (ht : MeasurableSet t) :
      AEMeasurable (fun a ↦ (μ a).map (Prod.mk a) t) ν := by
    simpa only [Measure.map_apply measurable_prodMk_left ht] using
      ht.aemeasurable_measure_prodMk_left hμ hμfin
  simpa only [integral_map measurable_prodMk_left.aemeasurable hf.aestronglyMeasurable,
    uncurry_apply_pair] using hf.aestronglyMeasurable_integral_of_aemeasurable_measure hmap

/-- The integral `∫⁻ y, f a y ∂μ` of a jointly measurable nonnegative function is jointly measurable
in `a` and in the measure `μ`, where `μ` ranges over the measures that are finite on each set of a
fixed countable measurable cover. -/
theorem Measurable.indicator_lintegral_measure {f : α → β → ℝ≥0∞}
    (hf : Measurable (uncurry f)) {S : ℕ → Set β}
    (hS : ∀ n, MeasurableSet (S n)) (hcover : ⋃ n, S n = univ) :
    Measurable ({p : α × Measure β | ∀ n, p.2 (S n) ≠ ∞}.indicator
      fun p ↦ ∫⁻ y, f p.1 y ∂p.2) := by
  classical
  have hG : MeasurableSet {p : α × Measure β | ∀ n, p.2 (S n) ≠ ∞} :=
    measurable_snd (Measure.measurableSet_setOf_forall_ne_top hS)
  let κ : Kernel (α × Measure β) β := Kernel.piecewise hG ⟨Prod.snd, measurable_snd⟩ 0
  have : IsSFiniteKernel κ := by
    refine κ.isSFiniteKernel_of_iUnion_eq_univ hS hcover fun p n ↦ ?_
    rw [Kernel.piecewise_apply']
    split
    · rename_i hp
      exact hp n
    · simp
  have hf' : Measurable (uncurry fun (p : α × Measure β) y ↦ f p.1 y) :=
    hf.comp (by fun_prop : Measurable fun q : (α × Measure β) × β ↦ (q.1.1, q.2))
  convert hf'.lintegral_kernel_prod_right (κ := κ) using 1
  funext p
  simp [κ, Kernel.lintegral_piecewise, indicator_apply]

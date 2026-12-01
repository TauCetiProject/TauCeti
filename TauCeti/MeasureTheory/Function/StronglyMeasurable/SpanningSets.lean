/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Truncating a function to spanning sets

On a σ-finite measure space, multiplying a function `f` by the indicator of
`spanningSets μ N ∩ {x | ‖f x‖ ≤ N}` gives a sequence converging to `f` pointwise, and the sets are
measurable when `f` is strongly measurable.

Covering the spanning sets of the σ-finite part of a measure space shows that an a.e. finitely
strongly measurable function, such as a function in `Lᵖ` with `0 < p < ∞`, lives on countably
many sets of any family that covers every set of finite measure, up to a null set, by countably
many of its members
(`MeasureTheory.AEFinStronglyMeasurable.exists_countable_ae_mem_biUnion_of_ne_zero`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- Every point eventually lies in `spanningSets μ N ∩ {x | ‖f x‖ ≤ N}`, so the indicator
functions of these sets multiplied into `f` converge to `f` pointwise. -/
theorem tendsto_indicator_spanningSets_inter_norm_le [SigmaFinite μ] {V : Type*}
    [NormedAddCommGroup V] (f : α → V) (x : α) :
    Filter.Tendsto (fun N : ℕ => (spanningSets μ N ∩ {y | ‖f y‖ ≤ N}).indicator f x)
      Filter.atTop (nhds (f x)) := by
  have h1 := eventually_mem_spanningSets μ x
  have h2 : ∀ᶠ N : ℕ in Filter.atTop, ‖f x‖ ≤ N :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h1, h2] with N hN1 hN2
  exact (Set.indicator_of_mem (show x ∈ spanningSets μ N ∩ {y | ‖f y‖ ≤ N} from ⟨hN1, hN2⟩) f).symm

/-- The set where `f` is bounded by `N` and which lies in the `N`-th spanning set is measurable. -/
theorem measurableSet_spanningSets_inter_norm_le [SigmaFinite μ] {V : Type*}
    [NormedAddCommGroup V] {f : α → V} (hf : StronglyMeasurable f) (N : ℕ) :
    MeasurableSet (spanningSets μ N ∩ {x | ‖f x‖ ≤ N}) :=
  (measurableSet_spanningSets μ N).inter (measurableSet_le hf.norm.measurable measurable_const)

open Set in
/-- **An a.e. finitely strongly measurable function lives on countably many sets of a cover.** If
every set of finite measure is covered, up to a null set, by countably many of the sets `Aᵢ`, then
so is the set where an a.e. finitely strongly measurable function `f` does not vanish. -/
theorem AEFinStronglyMeasurable.exists_countable_ae_mem_biUnion_of_ne_zero {β ι : Type*}
    [TopologicalSpace β] [Zero β] [T2Space β] {f : α → β} (hf : AEFinStronglyMeasurable f μ)
    {A : ι → Set α} (hcov : ∀ s, MeasurableSet s → μ s ≠ ∞ → ∃ J : Set ι, J.Countable ∧
      μ (s \ ⋃ i ∈ J, A i) = 0) :
    ∃ J : Set ι, J.Countable ∧ ∀ᵐ x ∂μ, f x ≠ 0 → x ∈ ⋃ i ∈ J, A i := by
  -- `f` vanishes outside a σ-finite set `t`, a countable union of sets of finite measure.
  set t := hf.sigmaFiniteSet
  set s : ℕ → Set α := fun n ↦ spanningSets (μ.restrict t) n ∩ t
  choose J hJ hJ0 using fun n ↦
    hcov (s n) ((measurableSet_spanningSets _ n).inter hf.measurableSet) (by
      rw [← Measure.restrict_apply (measurableSet_spanningSets _ n)]
      exact (measure_spanningSets_lt_top _ n).ne)
  refine ⟨⋃ n, J n, countable_iUnion hJ, ?_⟩
  have h₁ : ∀ᵐ x ∂μ, x ∉ t → f x = 0 :=
    (ae_restrict_iff' hf.measurableSet.compl).1 hf.ae_eq_zero_compl
  have h₂ : ∀ᵐ x ∂μ, ∀ n, x ∈ s n → x ∈ ⋃ i ∈ J n, A i :=
    ae_all_iff.2 fun n ↦ (measure_eq_zero_iff_ae_notMem.1 (hJ0 n)).mono fun x hx hxs ↦
      by_contra fun h ↦ hx ⟨hxs, h⟩
  filter_upwards [h₁, h₂] with x hx₁ hx₂ hfx
  have hxt : x ∈ t := by_contra fun h ↦ hfx (hx₁ h)
  obtain ⟨n, hn⟩ := mem_iUnion.1 ((iUnion_spanningSets (μ.restrict t)).symm ▸ mem_univ x)
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hx₂ n ⟨hn, hxt⟩)
  exact mem_iUnion₂.2 ⟨i, mem_iUnion.2 ⟨n, hi⟩, hxi⟩

end MeasureTheory

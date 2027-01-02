/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Almost everywhere finite strong measurability and sigma-finite support

Almost everywhere finite strong measurability is equivalent to almost everywhere strong
measurability together with vanishing off a measurable sigma-finite support. This criterion
separates the topological condition from the support condition, allowing each to be transported
independently under maps of the target.

The pointwise criterion is Mathlib's
`finStronglyMeasurable_iff_stronglyMeasurable_and_exists_set_sigmaFinite`.

Almost everywhere finite strong measurability implies almost everywhere strong measurability
(`MeasureTheory.AEFinStronglyMeasurable.aestronglyMeasurable`), and the converse holds for a
σ-finite measure (`MeasureTheory.AEStronglyMeasurable.aefinStronglyMeasurable`).

Finite strong measurability is preserved by restricting a function to a measurable set and
extending it by zero (`MeasureTheory.FinStronglyMeasurable.indicator`).

Both notions pass to smaller measures (`MeasureTheory.FinStronglyMeasurable.mono_measure`,
`MeasureTheory.AEFinStronglyMeasurable.mono_measure`), in particular to restrictions: the same
approximating simple functions work, and their supports keep finite measure.
Finite strong measurability for a trimmed measure also passes to a finer sub-σ-algebra
(`MeasureTheory.FinStronglyMeasurable.trim_mono`), and it is preserved by composition with a
measure-preserving map (`MeasureTheory.FinStronglyMeasurable.comp_measurePreserving`).

Consequently an almost everywhere finitely strongly measurable function vanishes almost everywhere
on a purely infinite measurable set, one all of whose measurable subsets have measure zero or
infinity:
`MeasureTheory.AEFinStronglyMeasurable.ae_eq_zero_restrict_of_forall_measure_eq_zero_or_top`.
For the σ-algebra of a partition into the fibres of a map `cell`, every fibre of infinite measure is
such a set, so a function finitely strongly measurable for the trimmed measure vanishes almost
everywhere on it (`TauCeti.ae_eq_zero_restrict_fiber_of_measure_eq_top`). Conversely, for a
countable partition, a function constant on each fibre that vanishes on the fibres of infinite
measure is finitely strongly measurable for the trimmed measure
(`TauCeti.finStronglyMeasurable_comp_of_forall_measure_fiber_eq_top`).

An almost everywhere strongly measurable function dominated in norm by an almost everywhere
finitely strongly measurable one is again almost everywhere finitely strongly measurable
(`MeasureTheory.AEFinStronglyMeasurable.mono`).

Covering the spanning sets of the σ-finite part of a measure space shows that an a.e. finitely
strongly measurable function, such as a function in `Lᵖ` with `0 < p < ∞`, lives on countably
many sets of any family that covers every set of finite measure, up to a null set, by countably
many of its members
(`MeasureTheory.AEFinStronglyMeasurable.exists_countable_ae_mem_biUnion_of_ne_zero`).

If `‖g‖ w` is integrable for a weight `w` that is nonzero almost everywhere, then `g` vanishes
almost everywhere off a set on which the measure is σ-finite
(`TauCeti.exists_sigmaFinite_restrict_of_integrable_norm_mul`); this reduces integrals against an
arbitrary measure to integrals against a σ-finite one.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

/-- An almost everywhere finitely strongly measurable function is almost everywhere strongly
measurable. No σ-finiteness is needed. -/
theorem MeasureTheory.AEFinStronglyMeasurable.aestronglyMeasurable {α β : Type*}
    {_ : MeasurableSpace α} {μ : Measure α} [TopologicalSpace β] [Zero β] {f : α → β}
    (hf : AEFinStronglyMeasurable f μ) : AEStronglyMeasurable f μ :=
  ⟨hf.mk f, hf.finStronglyMeasurable_mk.stronglyMeasurable, hf.ae_eq_mk⟩

/-- For a σ-finite measure, an almost everywhere strongly measurable function is almost everywhere
finitely strongly measurable. -/
theorem MeasureTheory.AEStronglyMeasurable.aefinStronglyMeasurable {α β : Type*}
    {_ : MeasurableSpace α} {μ : Measure α} [SigmaFinite μ] [TopologicalSpace β] [Zero β]
    {f : α → β} (hf : AEStronglyMeasurable f μ) : AEFinStronglyMeasurable f μ :=
  ⟨hf.mk f, hf.stronglyMeasurable_mk.finStronglyMeasurable μ, hf.ae_eq_mk⟩

/-- The restriction of a finitely strongly measurable function to a measurable set, extended by
zero, is finitely strongly measurable. -/
theorem MeasureTheory.FinStronglyMeasurable.indicator {α β : Type*} {_ : MeasurableSpace α}
    {μ : Measure α} [TopologicalSpace β] [Zero β] {f : α → β} (hf : FinStronglyMeasurable f μ)
    {s : Set α} (hs : MeasurableSet s) : FinStronglyMeasurable (s.indicator f) μ := by
  refine ⟨fun n ↦ (hf.approx n).restrict s, fun n ↦ ?_, fun x ↦ ?_⟩
  · rw [SimpleFunc.coe_restrict _ hs, support_indicator]
    exact (measure_mono inter_subset_right).trans_lt (hf.fin_support_approx n)
  · by_cases hx : x ∈ s
    · simpa [SimpleFunc.restrict_apply _ hs, hx] using hf.tendsto_approx x
    · simp [SimpleFunc.restrict_apply _ hs, hx, tendsto_const_nhds]

namespace TauCeti

/-- A function is a.e. finitely strongly measurable exactly when it is a.e. strongly measurable
and vanishes a.e. outside a measurable set on which the measure is sigma-finite. -/
theorem aefinStronglyMeasurable_iff_aestronglyMeasurable_and_exists_set_sigmaFinite
    {α E : Type*} [MeasurableSpace α] [TopologicalSpace E] [T2Space E] [Zero E]
    {μ : Measure α} {f : α → E} :
    AEFinStronglyMeasurable f μ ↔ AEStronglyMeasurable f μ ∧
      ∃ s, MeasurableSet s ∧ f =ᵐ[μ.restrict sᶜ] 0 ∧ SigmaFinite (μ.restrict s) := by
  refine ⟨fun hf ↦ ⟨hf.aestronglyMeasurable, hf.exists_set_sigmaFinite⟩, ?_⟩
  rintro ⟨hf, s, hs, hzero, hσ⟩
  refine ⟨s.indicator (hf.mk f),
    (hf.stronglyMeasurable_mk.indicator hs).finStronglyMeasurable_of_set_sigmaFinite hs
      (fun x hx ↦ indicator_of_notMem hx _) hσ, ?_⟩
  refine (indicator_ae_eq_of_restrict_compl_ae_eq_zero hs hzero).symm.trans ?_
  filter_upwards [hf.ae_eq_mk] with x hx
  simp only [Set.indicator, hx]

end TauCeti

namespace MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [TopologicalSpace β] [Zero β] {f : α → β}
  {μ ν : Measure α}

/-- Finite strong measurability passes to a smaller measure. -/
theorem FinStronglyMeasurable.mono_measure (hf : FinStronglyMeasurable f μ) (h : ν ≤ μ) :
    FinStronglyMeasurable f ν :=
  ⟨hf.approx, fun n ↦ (Measure.le_iff'.1 h _).trans_lt (hf.fin_support_approx n),
    hf.tendsto_approx⟩

/-- Almost everywhere finite strong measurability passes to a smaller measure. -/
theorem AEFinStronglyMeasurable.mono_measure (hf : AEFinStronglyMeasurable f μ) (h : ν ≤ μ) :
    AEFinStronglyMeasurable f ν :=
  ⟨hf.mk f, hf.finStronglyMeasurable_mk.mono_measure h, ae_mono h hf.ae_eq_mk⟩

/-- Almost everywhere finite strong measurability passes to the restriction to any set. -/
theorem AEFinStronglyMeasurable.restrict (hf : AEFinStronglyMeasurable f μ) (s : Set α) :
    AEFinStronglyMeasurable f (μ.restrict s) :=
  hf.mono_measure Measure.restrict_le_self


/-- **An a.e. finitely strongly measurable function lives on countably many sets of a cover.** If
every set of finite measure is covered, up to a null set, by countably many of the sets `Aᵢ`, then
so is the set where an a.e. finitely strongly measurable function `f` does not vanish. -/
theorem AEFinStronglyMeasurable.exists_countable_ae_mem_biUnion_of_ne_zero {ι : Type*}
    [T2Space β] (hf : AEFinStronglyMeasurable f μ)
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

/-- Finite strong measurability for a trimmed measure passes to a finer sub-σ-algebra: the
approximating simple functions stay simple, and the measures of their supports do not change. -/
theorem MeasureTheory.FinStronglyMeasurable.trim_mono {α β : Type*} [TopologicalSpace β] [Zero β]
    {f : α → β} {m m' m0 : MeasurableSpace α} {μ : Measure[m0] α} {hm : m ≤ m0}
    (hf : FinStronglyMeasurable f (μ.trim hm)) (hmm' : m ≤ m') (hm' : m' ≤ m0) :
    FinStronglyMeasurable f (μ.trim hm') := by
  refine ⟨fun n ↦ @SimpleFunc.mk α m' β (hf.approx n)
    (fun x ↦ hmm' _ (@SimpleFunc.measurableSet_fiber α β m (hf.approx n) x))
    (@SimpleFunc.finite_range α β m (hf.approx n)), fun n ↦ ?_, hf.tendsto_approx⟩
  have hs := @SimpleFunc.measurableSet_support α β _ m (hf.approx n)
  have hfin := hf.fin_support_approx n
  rw [trim_measurableSet_eq hm hs] at hfin
  exact (trim_measurableSet_eq hm' (hmm' _ hs)).trans_lt hfin

/-- Finite strong measurability is preserved by composition with a measure-preserving map: the
approximating simple functions pull back, and their supports keep their measures. -/
theorem MeasureTheory.FinStronglyMeasurable.comp_measurePreserving {α β γ : Type*}
    [TopologicalSpace β] [Zero β] {mα : MeasurableSpace α} {mγ : MeasurableSpace γ} {f : α → β}
    {μ : Measure α} {μ' : Measure γ} {g : γ → α} (hf : FinStronglyMeasurable f μ)
    (hg : MeasurePreserving g μ' μ) : FinStronglyMeasurable (f ∘ g) μ' := by
  refine ⟨fun n ↦ (hf.approx n).comp g hg.measurable, fun n ↦ ?_,
    fun x ↦ hf.tendsto_approx (g x)⟩
  rw [SimpleFunc.coe_comp, Function.support_comp_eq_preimage,
    hg.measure_preimage (hf.approx n).measurableSet_support.nullMeasurableSet]
  exact hf.fin_support_approx n

namespace MeasureTheory.AEFinStronglyMeasurable

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The support of an a.e. finitely strongly measurable function is contained in a measurable
σ-finite set. Including the exceptional null set gives pointwise containment. -/
theorem exists_sigmaFinite_superset_support {E : Type*} [TopologicalSpace E] [T2Space E]
    [Zero E] {f : X → E} (hf : AEFinStronglyMeasurable f μ) :
    ∃ s, MeasurableSet s ∧ SigmaFinite (μ.restrict s) ∧ Function.support f ⊆ s := by
  obtain ⟨g, hg, heq⟩ := hf
  obtain ⟨s, hs, h0, hσ⟩ := hg.exists_set_sigmaFinite
  obtain ⟨t, ht, htm, ht0⟩ := exists_measurable_superset_of_null (ae_iff.mp heq)
  refine ⟨s ∪ t, hs.union htm, ?_, Function.support_subset_iff'.2 fun x hx ↦ ?_⟩
  · rw [Measure.restrict_congr_set (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr ht0))]
    exact hσ
  · have h : f x = g x := by
      by_contra hne
      exact hx (.inr (ht hne))
    exact h.trans (h0 x fun h ↦ hx (.inl h))

/-- An almost everywhere finitely strongly measurable function vanishes almost everywhere on a
measurable set all of whose measurable subsets have measure zero or infinity. -/
theorem ae_eq_zero_restrict_of_forall_measure_eq_zero_or_top
    {β : Type*} [TopologicalSpace β] [Zero β] [T2Space β] {f : X → β}
    (hf : AEFinStronglyMeasurable f μ) {S₀ : Set X} (hS₀ : MeasurableSet S₀)
    (h₀ : ∀ t ⊆ S₀, MeasurableSet t → μ t = 0 ∨ μ t = ∞) :
    f =ᵐ[μ.restrict S₀] 0 := by
  obtain ⟨t, ht, hft, htμ⟩ := hf.exists_set_sigmaFinite
  have h0 : μ (S₀ ∩ t) = 0 :=
    TauCeti.measure_inter_eq_zero_of_forall_measure_eq_zero_or_top hS₀ h₀
  rw [EventuallyEq, ae_restrict_iff' ht.compl] at hft
  rw [EventuallyEq, ae_restrict_iff' hS₀]
  filter_upwards [hft, measure_eq_zero_iff_ae_notMem.1 h0] with x hxt hx hxS
  exact hxt fun hxt' ↦ hx ⟨hxS, hxt'⟩

/-- **Domination.** An almost everywhere strongly measurable function dominated in norm by an
almost everywhere finitely strongly measurable function is almost everywhere finitely strongly
measurable: it vanishes almost everywhere wherever the dominating function does. -/
theorem mono {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {f : X → E}
    {g : X → F} (hg : AEFinStronglyMeasurable g μ) (hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) : AEFinStronglyMeasurable f μ := by
  obtain ⟨t, ht, hgt, htμ⟩ := hg.exists_set_sigmaFinite
  refine TauCeti.aefinStronglyMeasurable_iff_aestronglyMeasurable_and_exists_set_sigmaFinite.2
    ⟨hf, t, ht, ?_, htμ⟩
  filter_upwards [hgt, ae_restrict_of_ae h] with x hx hx'
  simpa [hx] using hx'

end MeasureTheory.AEFinStronglyMeasurable

namespace TauCeti

variable {α ι β : Type*} {m0 : MeasurableSpace α} {μ : Measure α} {cell : α → ι}
  [TopologicalSpace β] [Zero β]

/-- For the σ-algebra of a partition into the fibres of `cell`, a function that is finitely
strongly measurable for the trimmed measure vanishes almost everywhere on every fibre of infinite
measure: such a fibre is an atom of the σ-algebra. -/
theorem ae_eq_zero_restrict_fiber_of_measure_eq_top [T2Space β]
    (hm : MeasurableSpace.comap cell ⊤ ≤ m0) {g₀ : α → β}
    (hg₀ : FinStronglyMeasurable g₀ (μ.trim hm)) {i : ι} (hi : μ (cell ⁻¹' {i}) = ∞) :
    g₀ =ᵐ[μ.restrict (cell ⁻¹' {i})] 0 := by
  have hA : MeasurableSet[MeasurableSpace.comap cell ⊤] (cell ⁻¹' {i}) := ⟨{i}, trivial, rfl⟩
  have h0 : g₀ =ᵐ[(μ.trim hm).restrict (cell ⁻¹' {i})] 0 := by
    let := MeasurableSpace.comap cell ⊤
    refine hg₀.aefinStronglyMeasurable.ae_eq_zero_restrict_of_forall_measure_eq_zero_or_top hA
      fun t ht htm ↦ ?_
    obtain ⟨S, -, rfl⟩ := id htm
    by_cases hiS : i ∈ S
    · -- The measurable set `t` contains the whole fibre.
      refine Or.inr ?_
      rw [trim_measurableSet_eq hm htm, subset_antisymm ht fun x hx ↦ by simp_all]
      exact hi
    · refine Or.inl (measure_mono_null (fun x hx ↦ ?_) (measure_empty (μ := μ.trim hm)))
      exact hiS ((mem_singleton_iff.1 (ht hx)) ▸ hx)
  rw [restrict_trim hm μ hA] at h0
  exact ae_eq_of_ae_eq_trim h0

/-- For the σ-algebra of a countable partition into the fibres of `cell`, a function constant on
each fibre is finitely strongly measurable for the trimmed measure if it vanishes on the fibres of
infinite measure. -/
theorem finStronglyMeasurable_comp_of_forall_measure_fiber_eq_top [Countable ι]
    (hm : MeasurableSpace.comap cell ⊤ ≤ m0) {F : ι → β}
    (hF : ∀ i, μ (cell ⁻¹' {i}) = ∞ → F i = 0) :
    FinStronglyMeasurable (fun x ↦ F (cell x)) (μ.trim hm) := by
  have hA (i : ι) : MeasurableSet[MeasurableSpace.comap cell ⊤] (cell ⁻¹' {i}) :=
    ⟨{i}, trivial, rfl⟩
  have hFm : StronglyMeasurable[MeasurableSpace.comap cell ⊤] fun x ↦ F (cell x) :=
    letI : MeasurableSpace ι := ⊤
    haveI : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
    (StronglyMeasurable.of_discrete (f := F)).comp_measurable (comap_measurable cell)
  -- The trimmed measure is σ-finite on the union `T` of the fibres of finite measure.
  set T := cell ⁻¹' {i | μ (cell ⁻¹' {i}) ≠ ∞}
  have hσ : SigmaFinite ((μ.trim hm).restrict T) := by
    refine Measure.sigmaFinite_of_countable (countable_range fun i ↦ cell ⁻¹' {i}) ?_
      (by rw [sUnion_range]; ext; simp)
    rintro _ ⟨i, rfl⟩
    rw [Measure.restrict_apply (hA i)]
    by_cases hi : μ (cell ⁻¹' {i}) = ∞
    · -- An infinite fibre is disjoint from `T`, so its trace on `T` is empty.
      have hiT : cell ⁻¹' {i} ∩ T = ∅ := eq_empty_of_forall_notMem fun x ⟨hxi, hxT⟩ ↦
        hxT ((mem_singleton_iff.1 hxi).symm ▸ hi)
      rw [hiT]
      simp
    · exact (measure_mono inter_subset_left).trans_lt
        ((trim_measurableSet_eq hm (hA i)).trans_lt (lt_top_iff_ne_top.2 hi))
  exact hFm.finStronglyMeasurable_of_set_sigmaFinite ⟨_, trivial, rfl⟩
    (fun x hx ↦ hF _ (by simpa [T] using hx)) hσ

end TauCeti

namespace TauCeti

/-- If `‖g‖ w` is integrable for a weight `w` that is nonzero almost everywhere, then `g` vanishes
almost everywhere off a set on which `μ` is σ-finite. -/
theorem exists_sigmaFinite_restrict_of_integrable_norm_mul {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] {g : α → E} {w : α → ℝ} (hw : ∀ᵐ v ∂μ, w v ≠ 0)
    (hint : Integrable (fun v ↦ ‖g v‖ * w v) μ) :
    ∃ t, SigmaFinite (μ.restrict t) ∧ ∀ᵐ v ∂μ, v ∉ t → g v = 0 := by
  have hf := hint.aefinStronglyMeasurable
  refine ⟨hf.sigmaFiniteSet, hf.sigmaFinite_restrict, ?_⟩
  have h0 := hf.ae_eq_zero_compl
  rw [Filter.EventuallyEq, ae_restrict_iff' hf.measurableSet.compl] at h0
  filter_upwards [h0, hw] with v hv hv0 hvt
  simpa [hv0] using hv hvt

end TauCeti

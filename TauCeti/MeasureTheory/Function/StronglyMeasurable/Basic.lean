/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Strong measurability and finite-support approximation

A continuous function from a space with the Borel `σ`-algebra to a pseudo-metrizable space is
strongly measurable as soon as its range lies in a compact set, or its domain is σ-compact, since
the range is then separable. No countability assumption on the domain is needed.

Strong measurability also descends along a surjective local homeomorphism out of a Lindelöf
space: a function on its codomain is strongly measurable exactly when its composite with the local
homeomorphism is. An `mΩ`-strongly measurable function of the second coordinate, extended by zero
outside a set `S ⊆ ι × Ω`, is `mProd`-strongly measurable whenever `S ∩ univ ×ˢ A` is
`mProd`-measurable for all `mΩ`-measurable `A`. This applies for instance to `S = T ×ˢ univ`.

Finite-support approximation transfers between strongly measurable functions whenever
convergence of the constant zero sequence to the first implies convergence to the second. A
function that is strongly measurable for a σ-algebra with finitely many sets has finite range.

Following the member of a countable family of strongly measurable functions that is selected by a
measurable index gives a strongly measurable function.

If the values of a sequence of strongly measurable functions are eventually constant at some points,
then the eventual values are those of a strongly measurable function, for a pseudo-metrizable
codomain. No completeness is needed, unlike for a pointwise limit on the set where it exists.

Strong measurability for the infimum of a nonempty family of σ-algebras is strong measurability for
each of them, if the codomain is pseudo-metrizable.

## Main results

* `Continuous.stronglyMeasurable_of_range_subset_isCompact`: a continuous function whose range
  lies in a compact set is strongly measurable.
* `Continuous.stronglyMeasurable_comp_of_range_subset_isCompact`: so is its composite with a
  function continuous on that compact set.
* `Continuous.stronglyMeasurable_of_sigmaCompactSpace`: a continuous function out of a σ-compact
  space is strongly measurable.
* `IsLocalHomeomorph.stronglyMeasurable_comp_iff`: `g ∘ f` is strongly measurable exactly when
  `g` is, for a surjective local homeomorphism `f` out of a Lindelöf space.
* `MeasureTheory.StronglyMeasurable.indicator_comp_snd`: extending an `mΩ`-strongly measurable
  function of the second coordinate by zero outside a set `S ⊆ ι × Ω` preserves strong
  measurability when the sets `S ∩ univ ×ˢ A` are `mProd`-measurable.
* `MeasureTheory.StronglyMeasurable.indicator_prod`: extending an `mΩ`-strongly measurable
  function by zero outside a set `T` preserves strong measurability on `ι × Ω` when measurable
  rectangles `T ×ˢ A` are `mProd`-measurable.
* `MeasureTheory.FinStronglyMeasurable.of_tendsto_const_zero`: transfer finite-support
  approximation using convergence of constant zero sequences.
* `MeasureTheory.StronglyMeasurable.of_countable_support`: a function with countable support is
  strongly measurable when singletons are measurable.
* `MeasureTheory.StronglyMeasurable.finite_range_of_finite_measurableSet`: a function that is
  strongly measurable for a finite σ-algebra has finite range.
* `MeasureTheory.stronglyMeasurable_eval_of_countable`: `ω ↦ h (Y ω) ω` is strongly measurable for
  a measurable countable index `Y` and strongly measurable branches `h y`.
* `MeasureTheory.exists_stronglyMeasurable_eq_of_eventually_eq`: a strongly measurable function
  equal to the eventual value of a sequence of strongly measurable functions wherever there is one.
* `MeasureTheory.stronglyMeasurable_iInf_iff`: a function is strongly measurable for `⨅ i, m i`
  exactly when it is strongly measurable for every `m i`.
-/

public section

open Filter MeasureTheory TopologicalSpace

open scoped Topology

/-- A continuous function whose range lies in a compact set is strongly measurable, without any
countability assumption on the domain. -/
theorem Continuous.stronglyMeasurable_of_range_subset_isCompact {X Z : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X] [TopologicalSpace Z]
    [PseudoMetrizableSpace Z] {u : X → Z} (hu : Continuous u) {s : Set Z} (hs : IsCompact s)
    (hus : ∀ x, u x ∈ s) : StronglyMeasurable u := by
  borelize Z
  refine stronglyMeasurable_iff_measurable_separable.2 ⟨hu.measurable, ?_⟩
  exact (hs.isSeparable).mono (Set.range_subset_iff.2 hus)

/-- If `u` is continuous with values in a compact set `s` and `h` is continuous on `s`, then
`h ∘ u` is strongly measurable, without any countability assumption on the domain. -/
theorem Continuous.stronglyMeasurable_comp_of_range_subset_isCompact {X Y Z : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [PseudoMetrizableSpace Z] {u : X → Y} (hu : Continuous u) {s : Set Y}
    (hs : IsCompact s) (hus : ∀ x, u x ∈ s) {h : Y → Z} (hh : ContinuousOn h s) :
    StronglyMeasurable fun x ↦ h (u x) :=
  (hh.comp_continuous hu hus).stronglyMeasurable_of_range_subset_isCompact
    (hs.image_of_continuousOn hh) fun x ↦ ⟨u x, hus x, rfl⟩

/-- A continuous function out of a σ-compact space is strongly measurable, without any
countability assumption on the domain: its range is σ-compact, hence separable. -/
theorem Continuous.stronglyMeasurable_of_sigmaCompactSpace {X Z : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X] [SigmaCompactSpace X]
    [TopologicalSpace Z] [PseudoMetrizableSpace Z] {u : X → Z} (hu : Continuous u) :
    StronglyMeasurable u := by
  borelize Z
  refine stronglyMeasurable_iff_measurable_separable.2 ⟨hu.measurable, ?_⟩
  obtain ⟨K, hK, hcover⟩ := isSigmaCompact_range hu
  rw [← hcover]
  exact .iUnion fun k ↦ (hK k).isSeparable

/-- For a surjective local homeomorphism `f` out of a Lindelöf space, a map `g` out of the
codomain of `f` is strongly measurable exactly when `g ∘ f` is. -/
theorem IsLocalHomeomorph.stronglyMeasurable_comp_iff {α β γ : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] [LindelofSpace α] [TopologicalSpace β]
    [MeasurableSpace β] [BorelSpace β] [TopologicalSpace γ] [PseudoMetrizableSpace γ]
    {f : α → β} (hf : IsLocalHomeomorph f) (hsurj : Function.Surjective f) {g : β → γ} :
    StronglyMeasurable (g ∘ f) ↔ StronglyMeasurable g := by
  borelize γ
  simp only [stronglyMeasurable_iff_measurable_separable, hf.measurable_comp_iff hsurj,
    hsurj.range_comp]

/-- Extending `p ↦ a p.2`, for an `mΩ`-strongly measurable function `a`, by zero outside a set
`S ⊆ ι × Ω` yields an `mProd`-strongly measurable function, provided `S ∩ univ ×ˢ A` is
`mProd`-measurable for every `mΩ`-measurable set `A`. -/
theorem MeasureTheory.StronglyMeasurable.indicator_comp_snd
    {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {mProd : MeasurableSpace (ι × Ω)}
    [TopologicalSpace E] [Zero E] {a : Ω → E} (ha : StronglyMeasurable[mΩ] a)
    {S : Set (ι × Ω)}
    (hS : ∀ ⦃A : Set Ω⦄, MeasurableSet[mΩ] A → MeasurableSet[mProd] (S ∩ Set.univ ×ˢ A)) :
    StronglyMeasurable[mProd] (S.indicator fun p ↦ a p.2) := by
  classical
  have hSm : MeasurableSet[mProd] S := by simpa using hS MeasurableSet.univ
  have hsnd : @Measurable S Ω inferInstance mΩ (fun p : S ↦ p.val.2) := fun A hA ↦ by
    have h : MeasurableSet ((↑) ⁻¹' (S ∩ Set.univ ×ˢ A) : Set S) :=
      measurable_subtypeVal (hS hA)
    rwa [Set.preimage_inter, Subtype.coe_preimage_self, Set.univ_inter, Set.univ_prod] at h
  exact (ha.comp_measurable hsnd).dite (stronglyMeasurable_const (b := (0 : E))) hSm

/-- Extending an `mΩ`-strongly measurable function `a` by zero outside a set `T` yields an
`mProd`-strongly measurable function on `ι × Ω`, provided every `mΩ`-measurable rectangle `T ×ˢ A`
is `mProd`-measurable. -/
theorem MeasureTheory.StronglyMeasurable.indicator_prod
    {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {mProd : MeasurableSpace (ι × Ω)}
    [TopologicalSpace E] [Zero E] {a : Ω → E} (ha : StronglyMeasurable[mΩ] a)
    {T : Set ι} (hT : ∀ ⦃A : Set Ω⦄, MeasurableSet[mΩ] A → MeasurableSet[mProd] (T ×ˢ A)) :
    StronglyMeasurable[mProd] (fun p : ι × Ω ↦ T.indicator (fun _ ↦ a p.2) p.1) := by
  classical
  convert ha.indicator_comp_snd (mProd := mProd) (S := T ×ˢ Set.univ) fun A hA ↦ by
    simpa [Set.prod_inter_prod] using hT hA using 1
  ext p
  simp [Set.indicator_apply]

namespace MeasureTheory

open Filter Set

/-- A strongly measurable function is finitely strongly measurable if convergence of the
constant zero sequence to a finitely strongly measurable function implies convergence to it.
This transfers finite-support approximation without any separation assumption on the spaces. -/
theorem FinStronglyMeasurable.of_tendsto_const_zero {α X G : Type*} [MeasurableSpace α]
    {μ : Measure α} [TopologicalSpace X] [TopologicalSpace G] [Zero X] [Zero G]
    {u : α → X} (hu : FinStronglyMeasurable u μ) {v : α → G}
    (hv : StronglyMeasurable v)
    (hzero : ∀ t, Tendsto (fun _ : ℕ ↦ (0 : X)) atTop (𝓝 (u t)) →
      Tendsto (fun _ : ℕ ↦ (0 : G)) atTop (𝓝 (v t))) :
    FinStronglyMeasurable v μ := by
  classical
  -- Outside the union of the approximants’ supports, zero converges to the input.
  let s := ⋃ n, Function.support (hu.approx n)
  have hs : MeasurableSet s := .iUnion fun n ↦ (hu.approx n).measurableSet_support
  have hμs : SigmaFinite (μ.restrict s) := by
    refine ⟨⟨⟨fun n ↦ sᶜ ∪ Function.support (hu.approx n), fun _ ↦ trivial,
      fun n ↦ ?_, ?_⟩⟩⟩
    · rw [Measure.restrict_apply' hs, Set.union_inter_distrib_right,
        Set.compl_inter_self s, Set.empty_union]
      exact (measure_mono Set.inter_subset_left).trans_lt (hu.fin_support_approx n)
    · rw [← Set.union_iUnion]
      exact Set.compl_union_self s
  have hv' := (hv.indicator hs).finStronglyMeasurable_of_set_sigmaFinite hs
    (fun t ht ↦ Set.indicator_of_notMem ht _) hμs
  refine ⟨fun n ↦ (hv'.approx n).restrict s, fun n ↦ ?_, fun t ↦ ?_⟩
  · refine (measure_mono ?_).trans_lt (hv'.fin_support_approx n)
    intro t ht
    by_cases hts : t ∈ s
    · simpa [SimpleFunc.restrict_apply _ hs, hts, Function.mem_support] using ht
    · simp [SimpleFunc.restrict_apply _ hs, hts, Function.mem_support] at ht
  · by_cases hts : t ∈ s
    · simpa [SimpleFunc.restrict_apply _ hs, hts] using hv'.tendsto_approx t
    · have hut : ∀ n, hu.approx n t = 0 := by
        intro n
        by_contra hn
        exact hts (Set.mem_iUnion.2 ⟨n, hn⟩)
      have ht := hzero t (by simpa only [hut] using hu.tendsto_approx t)
      simpa [SimpleFunc.restrict_apply _ hs, hts] using ht

/-- On a space with measurable singletons, every function with countable support is strongly
measurable. -/
theorem StronglyMeasurable.of_countable_support {α β : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [TopologicalSpace β] [Zero β] {f : α → β}
    (hf : (Function.support f).Countable) : StronglyMeasurable f := by
  have := hf.to_subtype
  refine stronglyMeasurable_of_restrict_of_restrict_compl hf.measurableSet .of_discrete ?_
  exact stronglyMeasurable_const' fun x y ↦
    (Function.notMem_support.mp x.property).trans (Function.notMem_support.mp y.property).symm

/-- A function that is strongly measurable for a σ-algebra with finitely many measurable sets has
finite range, since its fibres are pairwise distinct measurable sets. -/
theorem StronglyMeasurable.finite_range_of_finite_measurableSet {α β : Type*}
    {m : MeasurableSpace α} [TopologicalSpace β] [TopologicalSpace.MetrizableSpace β]
    {f : α → β} (hf : StronglyMeasurable[m] f) (hm : {s | MeasurableSet[m] s}.Finite) :
    (range f).Finite := by
  refine Finite.of_finite_image (f := fun y ↦ f ⁻¹' {y}) (hm.subset ?_) ?_
  · rintro _ ⟨y, -, rfl⟩
    exact hf.measurableSet_eq_fun stronglyMeasurable_const
  · rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ h
    simpa using (Set.ext_iff.1 h x).1 (by simp)

/-- Following the branch `h y` selected by a measurable countable index `Y` preserves strong
measurability. -/
theorem stronglyMeasurable_eval_of_countable {Ω β F : Type*} {_ : MeasurableSpace Ω}
    [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β] [TopologicalSpace F]
    {Y : Ω → β} (hY : Measurable Y) {h : β → Ω → F} (hh : ∀ y, StronglyMeasurable (h y)) :
    StronglyMeasurable fun ω ↦ h (Y ω) ω :=
  (stronglyMeasurable_uncurry_of_countable hh).comp_measurable (hY.prodMk measurable_id)

/-- For a sequence of strongly measurable functions `f n` with values in a pseudo-metrizable space,
there is a strongly measurable function `g` such that `g x = c` whenever `f n x = c` for all large
`n`. Nothing is asserted at the points where the sequence is not eventually constant. -/
theorem exists_stronglyMeasurable_eq_of_eventually_eq {α β : Type*} {_ : MeasurableSpace α}
    [TopologicalSpace β] [PseudoMetrizableSpace β] {f : ℕ → α → β}
    (hf : ∀ n, StronglyMeasurable (f n)) :
    ∃ g : α → β, StronglyMeasurable g ∧ ∀ x c, (∀ᶠ n in atTop, f n x = c) → g x = c := by
  classical
  let := pseudoMetrizableSpacePseudoMetric β
  -- On the measurable set `A`, the tail of the sequence consists of points at distance zero.
  let A : Set α := {x | ∃ N, ∀ n ≥ N, dist (f n x) (f N x) = 0}
  have hA : MeasurableSet A := by
    simp only [A, Set.ofPred_exists, Set.ofPred_forall]
    exact .iUnion fun N ↦ .iInter fun n ↦ .iInter fun _ ↦
      ((hf n).dist (hf N)).measurable (measurableSet_singleton 0)
  have key (x : α) : ∃ y, Tendsto (fun n ↦ A.piecewise (f n) (f 0) x) atTop (𝓝 y) ∧
      ∀ c, (∀ᶠ n in atTop, f n x = c) → y = c := by
    by_cases hc : ∃ c, ∀ᶠ n in atTop, f n x = c
    · obtain ⟨c, hc⟩ := hc
      obtain ⟨N, hN⟩ := eventually_atTop.1 hc
      have hx : x ∈ A := ⟨N, fun n hn ↦ by rw [hN n hn, hN N le_rfl, dist_self]⟩
      refine ⟨c, tendsto_const_nhds.congr' (hc.mono fun n hn ↦ by simp [hx, hn]), fun d hd ↦ ?_⟩
      obtain ⟨n, h₁, h₂⟩ := (hc.and hd).exists
      exact h₁.symm.trans h₂
    · by_cases hx : x ∈ A
      · obtain ⟨N, hN⟩ := id hx
        refine ⟨f N x, tendsto_iff_dist_tendsto_zero.2 (tendsto_const_nhds.congr' ?_),
          fun c h ↦ (hc ⟨c, h⟩).elim⟩
        filter_upwards [eventually_ge_atTop N] with n hn
        simp [hx, hN n hn]
      · exact ⟨f 0 x, by simp [hx, tendsto_const_nhds], fun c h ↦ (hc ⟨c, h⟩).elim⟩
  choose g hg hgc using key
  exact ⟨g, stronglyMeasurable_of_tendsto atTop (fun n ↦ (hf n).piecewise hA (hf 0))
    (tendsto_pi_nhds.2 hg), hgc⟩

/-- A function with values in a pseudo-metrizable space is strongly measurable for the infimum of a
nonempty family of σ-algebras exactly when it is strongly measurable for each of them. The family
need be neither countable nor directed. -/
theorem stronglyMeasurable_iInf_iff {α β : Type*} {ι : Sort*} [Nonempty ι]
    {m : ι → MeasurableSpace α} [TopologicalSpace β] [PseudoMetrizableSpace β] {f : α → β} :
    StronglyMeasurable[⨅ i, m i] f ↔ ∀ i, StronglyMeasurable[m i] f := by
  refine ⟨fun h i ↦ h.mono (iInf_le m i), fun h ↦ ?_⟩
  borelize β
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine stronglyMeasurable_iff_measurable_separable.2 ⟨fun s hs ↦ ?_, (h i).isSeparable_range⟩
  exact MeasurableSpace.measurableSet_iInf.2 fun j ↦ (h j).measurable hs

end MeasureTheory

end

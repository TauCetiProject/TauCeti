/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Sets.Opens
import TauCeti.Order.Interval.Set.Pi

/-!
# Restricted measures

A restricted pushforward is a scalar multiple of a measure exactly when the corresponding
factorization of preimage-event probabilities holds (`TauCeti.map_restrict_eq_smul_iff`). This
converts restricted distribution identities into independence identities and back without
requiring the restricting event to be measurable.

Restricting a measure to the whole space, written as the top open set, does not change it
(`MeasureTheory.Measure.restrict_coe_opens_top`), and neither does its almost-everywhere filter
(`MeasureTheory.Measure.ae_restrict_coe_opens_top`), so almost-everywhere statements for the
measure hold for the restriction (`MeasureTheory.Measure.ae_le_ae_restrict_coe_opens_top`).
Spaces of functions on an open set `Ω` are built on `μ.restrict Ω`, so this identifies their
whole-space instances with the spaces for `μ`.

On a linearly ordered space with the order topology, a property of almost every point of
`(a, b)` holds at almost every point close to `a` on the right: the filter `𝓝[>] a ⊓ ae μ` of
essential right limits refines `ae (μ.restrict (Ioo a b))`
(`TauCeti.nhdsGT_inf_ae_le_ae_restrict_Ioo`).

On a finite type, the restriction of a measure to its points of finite mass is a finite measure
(`MeasureTheory.Measure.isFiniteMeasure_restrict_setOf_measure_singleton_ne_top`). So is the
restriction of a measure finite on compact sets to a set with compact closure
(`MeasureTheory.isFiniteMeasure_restrict_of_compactSpace_closure`).

Two functions agree almost everywhere on a null-measurable set `s` exactly when their indicators
of `s` agree almost everywhere (`MeasureTheory.ae_eq_restrict_iff_indicator_ae_eq₀`, the
null-measurable form of Mathlib's `MeasureTheory.ae_eq_restrict_iff_indicator_ae_eq`).

Splitting a restriction along a second set `E` bounds it by the restriction to `s ∩ E` plus the
mass of `Eᶜ` under the restriction to `s`, with no measurability assumption
(`MeasureTheory.Measure.restrict_apply_le_restrict_inter_add_compl`); this is the counting step of
the comparison between conditioning on `s` and on `s ∩ E`.

Restricting `μ.restrict (s ∩ u)` further to a measurable set `t`, or evaluating it on `t`, folds `t`
into the first factor as `(s ∩ t) ∩ u` (`MeasureTheory.Measure.restrict_inter_restrict`,
`MeasureTheory.Measure.restrict_inter_apply`).

Restricting a measure on `(a, b)` further to an open ray cuts the interval at the ray's
endpoint (`MeasureTheory.Measure.restrict_Ioo_restrict_Ioi` and
`MeasureTheory.Measure.restrict_Ioo_restrict_Iio`).

Summing the measures of the cells `S ∩ a ⁻¹' {i}` of a set `S` cut out by a measurable label
`a` into a countable type gives the measure of `S`
(`MeasureTheory.tsum_measure_inter_preimage_singleton`); for `S = univ`, summing the measures of
the atoms `a ⁻¹' {i}` gives the total mass
(`MeasureTheory.tsum_measure_preimage_singleton_eq_measure_univ`), and for the identity label the
masses of the points of a countable space sum to the total mass
(`MeasureTheory.Measure.tsum_apply_singleton`).

Restricting the completion of a measure to any set gives the same value on every set as
restricting the measure itself (`MeasureTheory.Measure.completion_restrict_apply`); no set needs to
be null measurable.

For a map `f` into a Lindelöf space, a measure is determined by its restrictions to the preimages
of the sets of an open cover (`MeasureTheory.Measure.ext_of_restrict_preimage`).

Splitting a closed box `Set.Icc a b` in a product `∀ i, α i` along a total coordinate `k` at
`t ∈ Set.Icc (a k) (b k)` splits the restricted measure `μ.restrict (Set.Icc a b)` whenever the
two sub-boxes are almost-everywhere disjoint
(`MeasureTheory.Measure.restrict_Icc_update_add_restrict_Icc_update`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

/-- Restricting a measure to the whole space, as the top open set, does not change it. -/
theorem restrict_coe_opens_top {α : Type*} {_ : MeasurableSpace α} [TopologicalSpace α]
    (μ : Measure α) :
    μ.restrict ((⊤ : TopologicalSpace.Opens α) : Set α) = μ := by
  rw [TopologicalSpace.Opens.coe_top, restrict_univ]

/-- Almost everywhere for the restriction of a measure to the whole space, as the top open set,
is almost everywhere for the measure itself. -/
theorem ae_restrict_coe_opens_top {α : Type*} {_ : MeasurableSpace α} [TopologicalSpace α]
    (μ : Measure α) :
    ae (μ.restrict ((⊤ : TopologicalSpace.Opens α) : Set α)) = ae μ :=
  congrArg ae (restrict_coe_opens_top μ)

/-- Almost-everywhere statements for a measure hold for its restriction to the whole space, as
the top open set. -/
theorem ae_le_ae_restrict_coe_opens_top {α : Type*} {_ : MeasurableSpace α} [TopologicalSpace α]
    {μ : Measure α} : ae μ ≤ ae (μ.restrict ((⊤ : TopologicalSpace.Opens α) : Set α)) :=
  (ae_restrict_coe_opens_top μ).ge

/-- Restricting `μ.restrict (s ∩ u)` further to a measurable set `t` restricts `μ` to
`(s ∩ t) ∩ u`. -/
theorem restrict_inter_restrict {α : Type*} {_ : MeasurableSpace α} (μ : Measure α) (s u : Set α)
    {t : Set α} (ht : MeasurableSet t) :
    (μ.restrict (s ∩ u)).restrict t = μ.restrict ((s ∩ t) ∩ u) := by
  rw [restrict_restrict ht, ← inter_assoc, inter_comm t s]

/-- Evaluating `μ.restrict (s ∩ u)` on a measurable set `t` gives `μ ((s ∩ t) ∩ u)`. -/
theorem restrict_inter_apply {α : Type*} {_ : MeasurableSpace α} (μ : Measure α) (s u : Set α)
    {t : Set α} (ht : MeasurableSet t) :
    (μ.restrict (s ∩ u)) t = μ ((s ∩ t) ∩ u) := by
  rw [← restrict_apply_univ, restrict_inter_restrict μ s u ht, restrict_apply_univ]

section

variable {X : Type*} [LinearOrder X] [TopologicalSpace X] [OrderClosedTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {a b u : X}

/-- For `a ≤ u`, restricting the restriction of `μ` to `(a, b)` further to `(u, ∞)` gives the
restriction to `(u, b)`. -/
theorem restrict_Ioo_restrict_Ioi (hu : a ≤ u) :
    (μ.restrict (Ioo a b)).restrict (Ioi u) = μ.restrict (Ioo u b) := by
  rw [restrict_restrict isOpen_Ioi.measurableSet, inter_comm, Ioo_inter_Ioi, max_eq_right hu]

/-- For `u ≤ b`, restricting the restriction of `μ` to `(a, b)` further to `(-∞, u)` gives the
restriction to `(a, u)`. -/
theorem restrict_Ioo_restrict_Iio (hu : u ≤ b) :
    (μ.restrict (Ioo a b)).restrict (Iio u) = μ.restrict (Ioo a u) := by
  rw [restrict_restrict isOpen_Iio.measurableSet, Iio_inter_Ioo, min_eq_left hu]

end

/-- Restricting `μ` to `s` gives an event `A` at most the mass that the restriction to `s ∩ E`
gives `A`, plus the mass that the restriction to `s` gives `Eᶜ`. No set needs to be measurable. -/
theorem restrict_apply_le_restrict_inter_add_compl {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s E A : Set α) :
    μ.restrict s A ≤ μ.restrict (s ∩ E) A + μ.restrict s Eᶜ := calc
  μ.restrict s A ≤ μ.restrict (s ∩ E) A + μ.restrict (s \ E) A := by
    conv_lhs => rw [← Set.inter_union_sdiff s E]
    exact (le_iff'.1 (restrict_union_le _ _) A).trans_eq (_root_.add_apply _ _ _)
  _ ≤ μ.restrict (s ∩ E) A + μ.restrict s Eᶜ := by
    -- The part of `s` outside `E` has mass at most that of `Eᶜ` under the restriction to `s`.
    refine add_le_add le_rfl ((measure_mono A.subset_univ).trans ?_)
    rw [restrict_apply_univ, Set.sdiff_eq, Set.inter_comm]
    exact le_restrict_apply _ _

/-- Restricting the completion of `μ` to a set gives the same value on every set as restricting
`μ` itself. Neither set needs to be measurable. -/
@[simp]
theorem completion_restrict_apply {α : Type*} [MeasurableSpace α] (μ : Measure α) (s t : Set α) :
    μ.completion.restrict s t = μ.restrict s t := by
  -- Both values are attained on measurable envelopes of `t`. A measurable envelope is null
  -- measurable, and a null measurable envelope is measured as an intersection by both sides.
  refine le_antisymm ?_ ?_
  · obtain ⟨u, htu, hu, hut⟩ := exists_measurable_superset (μ.restrict s) t
    have hu' : NullMeasurableSet u μ := hu.nullMeasurableSet
    exact (measure_mono htu).trans_eq <| (restrict_apply (μ := μ.completion) hu').trans
      ((restrict_apply hu).symm.trans hut)
  · obtain ⟨u, htu, hu', hut⟩ : ∃ u : Set α, t ⊆ u ∧ NullMeasurableSet u μ ∧
        μ.completion.restrict s u = μ.completion.restrict s t :=
      exists_measurable_superset (μ.completion.restrict s) t
    have hu : MeasurableSet[NullMeasurableSpace.instMeasurableSpace (μ := μ)] u := hu'
    exact (measure_mono htu).trans_eq <| (restrict_apply₀ (hu'.mono restrict_le_self)).trans
      ((restrict_apply (μ := μ.completion) hu).symm.trans hut)

/-- **Locality of measures.** For a map `f` into a Lindelöf space, two measures that agree on the
preimage of each set of an open cover are equal. -/
theorem ext_of_restrict_preimage {α β ι : Type*} [MeasurableSpace α] [TopologicalSpace β]
    [LindelofSpace β] {μ ν : Measure α} (f : α → β) {U : ι → Set β} (hU : ∀ i, IsOpen (U i))
    (hcover : ⋃ i, U i = univ) (h : ∀ i, μ.restrict (f ⁻¹' U i) = ν.restrict (f ⁻¹' U i)) :
    μ = ν := by
  obtain ⟨T, hT, hTU⟩ := isLindelof_univ.elim_countable_subcover U hU hcover.ge
  have : Countable T := hT.to_subtype
  refine (ext_iff_of_iUnion_eq_univ (s := fun i : T ↦ f ⁻¹' U i) ?_).mpr fun i ↦ h i
  rw [← preimage_iUnion, iUnion_subtype, univ_subset_iff.mp hTU, preimage_univ]

end MeasureTheory.Measure

namespace TauCeti

/-- For a measurable map `f`, the law of `f` under `P` restricted to `H` is `c • μ` exactly when
`P (f⁻¹ C ∩ H) = c · μ C` for every measurable `C`. The event `H` need not be measurable. -/
theorem map_restrict_eq_smul_iff
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {μ : Measure E} {f : Ω → E} {H : Set Ω} {c : ℝ≥0∞}
    (hf : Measurable f) :
    (P.restrict H).map f = c • μ ↔ ∀ C, MeasurableSet C → P (f ⁻¹' C ∩ H) = c * μ C := by
  refine Measure.ext_iff.trans (forall₂_congr fun C hC ↦ ?_)
  rw [Measure.map_apply hf hC, Measure.restrict_apply (hf hC), smul_apply, smul_eq_mul]

/-- Evaluate a restricted distribution identity on a measurable event. -/
theorem measure_preimage_inter_eq_of_map_restrict_eq_smul
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {μ : Measure E} {f : Ω → E} {H : Set Ω} {C : Set E} {c : ℝ≥0∞}
    (hf : Measurable f) (hC : MeasurableSet C) (h : (P.restrict H).map f = c • μ) :
    P (f ⁻¹' C ∩ H) = c * μ C :=
  (map_restrict_eq_smul_iff hf).mp h C hC

open Filter Topology in
/-- Almost every point close to `a` on the right is almost every point of `(a, b)`: the filter
`𝓝[>] a ⊓ ae μ` of essential right limits at `a` refines `ae (μ.restrict (Ioo a b))`. -/
theorem nhdsGT_inf_ae_le_ae_restrict_Ioo {X : Type*} [TopologicalSpace X] [LinearOrder X]
    [OrderTopology X] [MeasurableSpace X] {μ : Measure X} {a b : X} (hab : a < b) :
    𝓝[>] a ⊓ ae μ ≤ ae (μ.restrict (Ioo a b)) :=
  (le_inf inf_le_right (inf_le_left.trans (le_principal_iff.2 (Ioo_mem_nhdsGT hab)))).trans
    le_ae_restrict

end TauCeti

namespace MeasureTheory

/-- Functions agree almost everywhere on a null-measurable set `s` if and only if their indicators
of `s` agree almost everywhere.  This is `MeasureTheory.ae_eq_restrict_iff_indicator_ae_eq` for a
null-measurable rather than measurable `s`. -/
theorem ae_eq_restrict_iff_indicator_ae_eq₀ {α β : Type*} [MeasurableSpace α] [Zero β]
    {μ : Measure α} {s : Set α} {f g : α → β} (hs : NullMeasurableSet s μ) :
    f =ᵐ[μ.restrict s] g ↔ s.indicator f =ᵐ[μ] s.indicator g := by
  rw [Filter.EventuallyEq, ae_restrict_iff'₀ hs]
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> filter_upwards [h] with x hx
  · by_cases hxs : x ∈ s
    · simp [hxs, hx hxs]
    · simp [hxs]
  · intro hxs
    simpa [hxs] using hx

/-- Summing the measures of the cells `S ∩ a ⁻¹' {i}` of a set `S` over a measurable label `a`
into a countable type gives the measure of `S`. This is
`MeasureTheory.tsum_measure_preimage_singleton` for the restriction of the measure to `S`. -/
theorem tsum_measure_inter_preimage_singleton {α ι : Type*} [MeasurableSpace α]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] {μ : Measure α} {a : α → ι}
    (ha : Measurable a) (S : Set α) : ∑' i, μ (S ∩ a ⁻¹' {i}) = μ S := by
  have := tsum_measure_preimage_singleton (μ := μ.restrict S) Set.countable_univ
    fun i _ ↦ ha (measurableSet_singleton i)
  rw [tsum_univ (f := fun i ↦ μ.restrict S (a ⁻¹' {i}))] at this
  simpa [Measure.restrict_apply (ha (measurableSet_singleton _)), Set.inter_comm] using this

/-- Summing the measures of the atoms `a ⁻¹' {i}` of a measurable label `a` into a countable type
gives the total mass `μ univ`. -/
theorem tsum_measure_preimage_singleton_eq_measure_univ {α ι : Type*} [MeasurableSpace α]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] {μ : Measure α} {a : α → ι}
    (ha : Measurable a) : ∑' i, μ (a ⁻¹' {i}) = μ univ := by
  simpa using tsum_measure_inter_preimage_singleton (μ := μ) ha univ

/-- The restriction of a measure finite on compact sets to a set with compact closure is a finite
measure. -/
instance isFiniteMeasure_restrict_of_compactSpace_closure {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {s : Set X}
    [CompactSpace (closure s)] : IsFiniteMeasure (μ.restrict s) :=
  isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top
    (isCompact_iff_compactSpace.2 ‹_›).measure_lt_top.ne (measure_mono subset_closure))

end MeasureTheory

namespace MeasureTheory.Measure

/-- On a countable space with measurable singletons, the masses of the points sum to the total
mass: the identity-label case of `MeasureTheory.tsum_measure_preimage_singleton_eq_measure_univ`. -/
theorem tsum_apply_singleton {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] (μ : Measure α) : ∑' x, μ {x} = μ univ := by
  simpa using tsum_measure_preimage_singleton_eq_measure_univ (μ := μ) measurable_id

/-- On a finite type, the restriction of a measure to the points of finite mass is finite. -/
theorem isFiniteMeasure_restrict_setOf_measure_singleton_ne_top {α : Type*} [Finite α]
    [MeasurableSpace α] (ν : Measure α) :
    IsFiniteMeasure (ν.restrict {x | ν {x} ≠ ⊤}) := by
  rw [isFiniteMeasure_restrict]
  have h := measure_biUnion_ne_top (μ := ν) (Set.toFinite {x | ν {x} ≠ ⊤})
    (f := fun x ↦ {x}) fun x hx ↦ hx
  rwa [Set.biUnion_of_singleton] at h

/-- Splitting a closed box `Set.Icc a b` in a product `∀ i, α i` along a total coordinate `k` at
`t ∈ Set.Icc (a k) (b k)` splits the restricted measure `μ.restrict (Set.Icc a b)` whenever the two
sub-boxes are almost-everywhere disjoint. -/
theorem restrict_Icc_update_add_restrict_Icc_update {ι : Type*} {α : ι → Type*} [DecidableEq ι]
    [∀ i, MeasurableSpace (α i)] [∀ i, Preorder (α i)] (μ : Measure (∀ i, α i))
    {a b : ∀ i, α i} (k : ι) [@Std.Total (α k) (· ≤ ·)]
    [TopologicalSpace (α k)] [ClosedIciTopology (α k)] [OpensMeasurableSpace (α k)]
    {t : α k} (ht : t ∈ Set.Icc (a k) (b k))
    (hd : AEDisjoint μ (Set.Icc a (Function.update b k t)) (Set.Icc (Function.update a k t) b)) :
    μ.restrict (Set.Icc a (Function.update b k t)) +
        μ.restrict (Set.Icc (Function.update a k t) b) =
      μ.restrict (Set.Icc a b) := by
  let s₂ : Set (∀ i, α i) := Function.eval k ⁻¹' Set.Ici t
  have hs₂ : MeasurableSet s₂ := isClosed_Ici.measurableSet.preimage (measurable_pi_apply k)
  have h1 : Set.Icc a b ∩ Function.eval k ⁻¹' Set.Iic t = Set.Icc a (Function.update b k t) :=
    Set.Icc_inter_eval_preimage_Iic ht.2
  have h2 : Set.Icc a b ∩ s₂ = Set.Icc (Function.update a k t) b :=
    Set.Icc_inter_eval_preimage_Ici ht.1
  have h1ae : Set.Icc a b \ s₂ =ᵐ[μ] Set.Icc a (Function.update b k t) := by
    have hsub : Set.Icc a b \ s₂ ⊆ Set.Icc a (Function.update b k t) :=
      h1 ▸ fun x ⟨hx, hxt⟩ ↦
        ⟨hx, (Std.Total.total (r := (· ≤ ·)) (x k) t).resolve_right hxt⟩
    refine ae_eq_set.2 ⟨by rw [Set.sdiff_eq_empty.2 hsub, measure_empty],
      measure_mono_null (fun x ⟨hx, hnot⟩ ↦ ?_) hd⟩
    have hxab : x ∈ Set.Icc a b := (h1 ▸ Set.inter_subset_left) hx
    exact ⟨hx, h2 ▸ ⟨hxab, by_contra fun hxt ↦ hnot ⟨hxab, hxt⟩⟩⟩
  rw [add_comm, ← h2, ← restrict_congr_set h1ae, restrict_inter_add_sdiff _ hs₂]

end MeasureTheory.Measure

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.PiSystem

/-!
# Ordered half-open boxes

For strictly increasing tuples above `c` in a second-countable linear order topology,
products of half-open intervals ordered by the finite index set form a π-system generating
the Borel σ-algebra. On the simplex `c < x₀ < ⋯ < xₙ₋₁` of arrival times these
are the events whose probabilities can be computed by counting in disjoint intervals.
-/

public section

open Filter MeasurableSpace Set
open scoped Topology

namespace TauCeti

variable (ι : Type*) [Preorder ι] {α : Type*} [LinearOrder α]

/-- Half-open boxes in the space of strictly increasing tuples above `c`. The right
endpoint of one interval may equal the left endpoint of the next. -/
def orderedIocBoxes (c : α) :
    Set (Set ↥{x : ι → α | (∀ i, c < x i) ∧ StrictMono x}) :=
  {s | ∃ a b : ι → α, (∀ i, c ≤ a i) ∧ (∀ i, a i < b i) ∧
    (∀ i j, i < j → b i ≤ a j) ∧ s = {x | ∀ i, x.val i ∈ Ioc (a i) (b i)}}

variable {ι} {c : α}

/-- Membership in the family of ordered half-open boxes. -/
theorem mem_orderedIocBoxes_iff {s} :
    s ∈ orderedIocBoxes ι c ↔
      ∃ a b : ι → α, (∀ i, c ≤ a i) ∧ (∀ i, a i < b i) ∧
        (∀ i j, i < j → b i ≤ a j) ∧ s = {x | ∀ i, x.val i ∈ Ioc (a i) (b i)} :=
  Iff.rfl

variable (ι) in
/-- Nonempty intersections of ordered half-open boxes are ordered half-open boxes. -/
theorem isPiSystem_orderedIocBoxes (c : α) : IsPiSystem (orderedIocBoxes ι c) := by
  rintro _ ⟨a, b, ha, -, hab, rfl⟩ _ ⟨u, v, -, -, -, rfl⟩ ⟨x, hx, hx'⟩
  refine ⟨fun i ↦ max (a i) (u i), fun i ↦ min (b i) (v i),
    fun i ↦ (ha i).trans (le_max_left _ _), fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · exact (max_lt (hx i).1 (hx' i).1).trans_le (le_min (hx i).2 (hx' i).2)
  · exact (min_le_left _ _).trans ((hab i j hij).trans (le_max_left _ _))
  · ext y
    rw [mem_inter_iff]
    simp only [mem_ofPred_eq, ← forall_and, ← mem_inter_iff, Ioc_inter_Ioc]

variable [Finite ι] [TopologicalSpace α] [OrderTopology α]

/-- Every neighbourhood of an ordered tuple contains an ordered half-open box that is
itself a neighbourhood of that tuple. -/
theorem exists_mem_orderedIocBoxes_subset_of_mem_nhds
    {x : ↥{x : ι → α | (∀ i, c < x i) ∧ StrictMono x}} {s} (hs : s ∈ 𝓝 x) :
    ∃ t ∈ orderedIocBoxes ι c, t ∈ 𝓝 x ∧ t ⊆ s := by
  obtain ⟨u, hu, hus⟩ := (mem_nhds_subtype _ x s).mp hs
  rw [nhds_pi] at hu
  obtain ⟨I, -, U, hU, hsub⟩ := Filter.mem_pi.mp hu
  -- Choose right endpoints below all later coordinates. A right endpoint can equal
  -- the coordinate itself when it has an immediate successor or is maximal.
  have upper (i : ι) : ∀ᶠ z in 𝓝 (x.val i), ∀ j, i < j → z < x.val j :=
    eventually_all.mpr fun _ ↦ eventually_all.mpr fun hij ↦
      eventually_lt_nhds (x.property.2 hij)
  choose b hxb hb hbU using fun i ↦ exists_Icc_mem_subset_of_mem_nhdsGE
    (nhdsWithin_le_nhds (inter_mem (hU i) (upper i)))
  have hsep (i j : ι) (hij : i < j) : b i < x.val j :=
    (hbU i (right_mem_Icc.mpr (hxb i))).2 j hij
  -- Then cut each left half-interval above all earlier right endpoints.
  have lower (j : ι) : ∀ᶠ z in 𝓝 (x.val j), ∀ i, i < j → b i < z :=
    eventually_all.mpr fun _ ↦ eventually_all.mpr fun hij ↦
      eventually_gt_nhds (hsep _ _ hij)
  choose a ha haU using fun i ↦ exists_Ioc_subset_of_mem_nhds'
    (inter_mem (hU i) (lower i)) (x.property.1 i)
  refine ⟨_, ⟨a, b, fun i ↦ (ha i).1, fun i ↦ (ha i).2.trans_le (hxb i),
    fun i j hij ↦ ?_, rfl⟩, ?_, ?_⟩
  · by_contra! h
    exact lt_irrefl _ ((haU j ⟨h, (hsep i j hij).le⟩).2 i hij)
  · refine eventually_all.mpr fun i ↦ ?_
    apply ((continuous_apply i).comp continuous_subtypeVal).continuousAt
    rw [← Ioc_union_Icc_eq_Ioc (ha i).2 (hxb i), ← nhdsLE_sup_nhdsGE]
    exact union_mem_sup (Ioc_mem_nhdsLE (ha i).2) (hb i)
  · intro y hy
    apply hus
    rw [mem_preimage]
    apply hsub
    intro i _
    exact Ioc_subset_Ioc_union_Icc (b := x.val i) (hy i) |>.elim
      (fun h ↦ (haU i h).1) (fun h ↦ (hbU i h).1)

variable (ι) in
/-- Ordered half-open boxes generate the Borel sets of the space of ordered tuples. -/
theorem borel_eq_generateFrom_orderedIocBoxes [SecondCountableTopology α] (c : α) :
    borel _ = generateFrom (orderedIocBoxes ι c) := by
  apply le_antisymm
  · unfold borel
    apply generateFrom_le
    intro s hs
    have ho : IsOpen s := hs
    choose! U hU hm hsub using fun x (hx : x ∈ s) ↦
      exists_mem_orderedIocBoxes_subset_of_mem_nhds (ho.mem_nhds hx)
    obtain ⟨t, hts, ht, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := s) (f := U)
      fun x hx ↦ nhdsWithin_le_nhds (hm x hx)
    rw [Subset.antisymm hcov (iUnion₂_subset fun x hx ↦ hsub x (hts hx))]
    exact MeasurableSet.biUnion ht fun x hx ↦ measurableSet_generateFrom (hU x (hts hx))
  · borelize α
    rw [← BorelSpace.measurable_eq]
    apply generateFrom_le
    rintro _ ⟨a, b, -, -, -, rfl⟩
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i ↦
      (measurable_pi_apply i |>.comp measurable_subtypeVal) measurableSet_Ioc

end TauCeti

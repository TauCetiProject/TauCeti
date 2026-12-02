/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.LocalMap.WeakDeriv.Basic
import Mathlib.SetTheory.Cardinal.Order
import TauCeti.Topology.Bases

/-!
# Gluing weak manifold differentials on open covers

If a map `u : X → M` has a weak differential for the structure groupoid `G`
(`TauCeti.HasWeakMFDerivOnGroupoid`) on each member of an open cover of a set, then it has one on
the union. The cover may be indexed by an arbitrary type, and the source `X`, modelled on a subset
of `ℂ` and possibly with boundary, need not be Lindelöf or second countable.

## Main declaration

* `TauCeti.exists_hasWeakMFDerivOnGroupoid_iUnion`: weak differentials for `G` on the members of
  an arbitrary open cover give a weak differential for `G` on the union.

## Implementation notes

The glued field takes at each point the value of the member that comes first in a well-order of
the index type. Weak differentials of the same map agree almost everywhere on overlaps, and in
each preferred chart only countably many members are first at some point
(`WellFounded.countable_range_min_of_isOpen_cover`), so the glued field differs from each member's
field on a null set.
-/

public noncomputable section

open Bundle Filter Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {H' : Type*} [TopologicalSpace H'] {X : Type*} [TopologicalSpace X]
  [ChartedSpace H' X] {G : StructureGroupoid H'} {J : ModelWithCorners ℝ ℂ H'}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {u : X → M}

/-- If `u` has a weak differential for `G` on each open set `V i`, then it has one on
`⋃ i, V i`, for an arbitrary index type and without countability assumptions on `X`. -/
theorem exists_hasWeakMFDerivOnGroupoid_iUnion [IsManifold J 1 X] [HasGroupoid X G]
    [IsManifold I ∞ M] [CompleteSpace F] {ι : Type*}
    (hG : G.maximalAtlas X ⊆ IsManifold.maximalAtlas J 1 X) {V : ι → Set X}
    (hV : ∀ i, IsOpen (V i)) (hdV : ∀ i, ∃ d, HasWeakMFDerivOnGroupoid G J I u d (V i)) :
    ∃ d, HasWeakMFDerivOnGroupoid G J I u d (⋃ i, V i) := by
  classical
  choose d hd using hdV
  let wf := (WellOrderingRel.isWellOrder (α := ι)).wf
  let first (x : X) (hx : x ∈ ⋃ i, V i) := wf.min {i | x ∈ V i} (mem_iUnion.mp hx)
  let D (x : X) : TangentSpace J x →L[ℝ] TangentSpace I (u x) :=
    if hx : x ∈ ⋃ i, V i then d (first x hx) x else 0
  refine ⟨D, (hasWeakMFDerivOnGroupoid_iUnion_iff hV).2 fun i ↦
    (hd i).congr_deriv_of_isNullSet hG (isNullSet_iff_forall_exists_nhds.2 ?_)⟩
  rintro x ⟨hxi, _⟩
  let t := (chartAt H' x).source ∩ V i
  refine ⟨t, inter_mem ((chartAt H' x).open_source.mem_nhds (mem_chart_source H' x))
    ((hV i).mem_nhds hxi), ?_⟩
  have := J.secondCountableTopology
  have := (chartAt H' x).secondCountableTopology_source
  have : SecondCountableTopology t :=
    (IsEmbedding.inclusion (inter_subset_left : t ⊆ (chartAt H' x).source)).secondCountableTopology
  have ht : t ⊆ ⋃ j, V j := inter_subset_right.trans (subset_iUnion V i)
  let q (y : t) := first y.val (ht y.property)
  have hq : (range q).Countable := wf.countable_range_min_of_isOpen_cover hV ht
  refine (IsNullSet.biUnion hq fun j _ ↦ ((hd i).mono inter_subset_left).isNullSet_ne
    ((hV i).inter (hV j)) ((hd j).mono inter_subset_right)).mono ?_
  rintro y ⟨⟨hyi, hyne⟩, hyt⟩
  let y' : t := ⟨y, hyt⟩
  let j := q y'
  have hyj : y ∈ V j := wf.prop_min (mem_iUnion.mp (ht hyt))
  refine mem_iUnion₂.2 ⟨j, mem_range_self y', ⟨hyi, hyj⟩, ?_⟩
  intro heq
  exact hyne (by simpa only [D, dite_eq_left (ht hyt)] using heq)

end TauCeti

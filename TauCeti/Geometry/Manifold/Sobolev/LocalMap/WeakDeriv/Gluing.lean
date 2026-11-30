/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.LocalMap.WeakDeriv.Basic
import Mathlib.SetTheory.Cardinal.Order

/-!
# Gluing weak manifold differentials on open covers

Local weak differentials of the same map agree almost everywhere on overlaps. Choosing the first
representative in a well-order of the cover gives a global field. Only countably many selected
indices can occur in each preferred chart, so the resulting field satisfies the local tests.

## Main declaration

* `TauCeti.exists_hasWeakMFDerivOnGroupoid_iUnion` glues attached weak differentials over an
  arbitrary open cover of a source modelled on a subset of `ℂ`, including a bordered source.
-/

public noncomputable section

open Bundle Filter Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti

/-- A least-index choice in any well-ordered open cover has countable range when restricted to
any second-countable subset of the union. -/
private theorem countable_range_min_openCover {X ι : Type*} [TopologicalSpace X] {r : ι → ι → Prop}
    [Std.Trichotomous r] (wf : WellFounded r) {V : ι → Set X}
    (hV : ∀ i, IsOpen (V i)) {t : Set X} [SecondCountableTopology t]
    (ht : t ⊆ ⋃ i, V i) :
    (range fun x : t ↦ wf.min {i | x.val ∈ V i} (mem_iUnion.mp (ht x.property))).Countable := by
  let B := {b : Set t | b ∈ countableBasis t ∧ ∃ i, b ⊆ Subtype.val ⁻¹' V i}
  have hB : B.Countable := (countable_countableBasis t).mono fun _ hb ↦ hb.1
  have : Countable B := hB.to_subtype
  let m (b : B) := wf.min {i | b.val ⊆ Subtype.val ⁻¹' V i} b.property.2
  refine (countable_range m).mono ?_
  rintro _ ⟨x, rfl⟩
  set j := wf.min {i | x.val ∈ V i} (mem_iUnion.mp (ht x.property))
  have hxj : x.val ∈ V j := wf.prop_min (mem_iUnion.mp (ht x.property))
  obtain ⟨b, hb, hxb, hbj⟩ := (isBasis_countableBasis t).mem_nhds_iff.mp
    ((hV j).preimage continuous_subtypeVal |>.mem_nhds (show x ∈ Subtype.val ⁻¹' V j from hxj))
  refine ⟨⟨b, hb, j, hbj⟩, ?_⟩
  apply Std.Trichotomous.trichotomous (r := r)
  · exact wf.not_lt_min {i | x.val ∈ V i} ((wf.prop_min (p := fun i ↦ b ⊆ Subtype.val ⁻¹' V i)
      ⟨j, hbj⟩) hxb)
  · exact wf.not_lt_min {i | b ⊆ Subtype.val ⁻¹' V i} hbj


variable {H' : Type*} [TopologicalSpace H'] {X : Type*} [TopologicalSpace X]
  [ChartedSpace H' X] {G : StructureGroupoid H'} {J : ModelWithCorners ℝ ℂ H'}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {u : X → M}

/-- Native attached weak differentials on the members of any open cover glue to one native
weak differential on the union. Each chart sees only countably many patch representatives. -/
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
  have hq : (range q).Countable := countable_range_min_openCover wf hV ht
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

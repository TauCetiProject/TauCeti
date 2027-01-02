/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Combinatorics.Tiling.Rectangle.Basic
public import TauCeti.Topology.Connected.Component.Family

/-!
# The maximal horizontal segments of a rectangle tiling

The vertices `TauCeti.RectTiling.SmithVertex` of the Smith network of a tiling are defined
combinatorially, as classes of horizontal sides linked by chains of meeting sides. This file
identifies them with subsets of the plane.

A horizontal side `σ` is the closed segment `TauCeti.RectTiling.side`, and two sides meet exactly
when these sets have a common point (`TauCeti.RectTiling.sidesMeet_iff_inter_nonempty`). The union
of the sides in a class `p` is `TauCeti.RectTiling.segmentSet`. In a finite tiling:

* `TauCeti.RectTiling.exists_segmentSet_eq_Icc_prod`: `segmentSet p` is a single horizontal
  segment `[l, r] × {h}` with `l < r`, at the level `h` of `p`;
* `TauCeti.RectTiling.isComponentFamily_segmentSet`: the sets `segmentSet p` are the connected
  components of the union of all horizontal sides, each listed once. So they are pairwise disjoint,
  and each of them contains every connected set of points on horizontal sides which it meets. In
  this sense they are the maximal horizontal segments of the tiling;
* `TauCeti.RectTiling.segment_eq_segment_iff_connectedComponentIn_eq`: two sides lie in one class
  exactly when they lie in the same connected component of the union of all horizontal sides.

## References

* R. L. Brooks, C. A. B. Smith, A. H. Stone and W. T. Tutte, *The dissection of rectangles
  into squares*, Duke Math. J. 7 (1940), 312–340, §1.1, p. 313.
-/

public section

noncomputable section

open Set Function

namespace TauCeti

namespace RectTiling

variable {ι : Type*} (D : RectTiling ι)

/-! ### Horizontal sides as sets -/

/-- The points of a horizontal side: the closed segment `[x, x + a] × {h}` at the height `h` of
the side, where `[x, x + a)` is the horizontal range of its tile. -/
def side (σ : Bool × ι) : Set (ℝ × ℝ) :=
  Icc (D.x σ.2) (D.x σ.2 + D.a σ.2) ×ˢ {D.sideHeight σ}

/-- A point lies on a horizontal side when it is at the height of the side and in the closed
horizontal range of the tile. -/
@[simp] theorem mem_side {σ : Bool × ι} {z : ℝ × ℝ} :
    z ∈ D.side σ ↔ z.1 ∈ Icc (D.x σ.2) (D.x σ.2 + D.a σ.2) ∧ z.2 = D.sideHeight σ := Iff.rfl

/-- The left end of a horizontal side. -/
theorem left_mem_side (σ : Bool × ι) : (D.x σ.2, D.sideHeight σ) ∈ D.side σ :=
  D.mem_side.2 ⟨left_mem_Icc.2 (le_add_of_nonneg_right (D.a_pos σ.2).le), rfl⟩

/-- A horizontal side is compact. -/
theorem isCompact_side (σ : Bool × ι) : IsCompact (D.side σ) :=
  isCompact_Icc.prod isCompact_singleton

/-- A horizontal side is connected. -/
theorem isConnected_side (σ : Bool × ι) : IsConnected (D.side σ) :=
  ⟨⟨_, D.left_mem_side σ⟩, isPreconnected_Icc.prod isPreconnected_singleton⟩

/-- Two horizontal sides meet exactly when they have a common point. -/
theorem sidesMeet_iff_inter_nonempty {σ τ : Bool × ι} :
    D.SidesMeet σ τ ↔ (D.side σ ∩ D.side τ).Nonempty := by
  have hσ := (D.a_pos σ.2).le
  have hτ := (D.a_pos τ.2).le
  rw [sidesMeet_iff]
  constructor
  · rintro ⟨hh, h₁, h₂⟩
    refine ⟨(max (D.x σ.2) (D.x τ.2), D.sideHeight σ), ?_, ?_⟩ <;> simp [*]
  · rintro ⟨z, hzσ, hzτ⟩
    rw [mem_side] at hzσ hzτ
    exact ⟨hzσ.2.symm.trans hzτ.2, hzσ.1.1.trans hzτ.1.2, hzτ.1.1.trans hzσ.1.2⟩

/-! ### Segments as sets -/

/-- The points of a segment: the union of the horizontal sides it carries. -/
def segmentSet (p : D.SmithVertex) : Set (ℝ × ℝ) := ⋃ σ ∈ {σ | D.segment σ = p}, D.side σ

/-- A point lies on a segment when it lies on one of the sides the segment carries. -/
@[simp] theorem mem_segmentSet {p : D.SmithVertex} {z : ℝ × ℝ} :
    z ∈ D.segmentSet p ↔ ∃ σ, D.segment σ = p ∧ z ∈ D.side σ := by
  simp only [segmentSet, mem_iUnion₂, mem_ofPred_eq, exists_prop]

/-- Each horizontal side is contained in its segment. -/
theorem side_subset_segmentSet (σ : Bool × ι) : D.side σ ⊆ D.segmentSet (D.segment σ) :=
  fun _ hz => D.mem_segmentSet.2 ⟨σ, rfl, hz⟩

/-- All points of a segment are at its level. -/
theorem snd_eq_level_of_mem_segmentSet {p : D.SmithVertex} {z : ℝ × ℝ} (hz : z ∈ D.segmentSet p) :
    z.2 = D.level p := by
  obtain ⟨σ, rfl, hσ⟩ := D.mem_segmentSet.1 hz
  rw [level_segment, (D.mem_side.1 hσ).2]

/-- The segments cover the same points as the horizontal sides. -/
theorem iUnion_segmentSet : ⋃ p, D.segmentSet p = ⋃ σ, D.side σ := by
  ext z
  simp only [mem_iUnion, mem_segmentSet]
  exact ⟨fun ⟨_, σ, _, hσ⟩ => ⟨σ, hσ⟩, fun ⟨σ, hσ⟩ => ⟨_, σ, rfl, hσ⟩⟩

/-- Distinct segments have no common point. -/
theorem pairwise_disjoint_segmentSet : Pairwise (Disjoint on D.segmentSet) := by
  intro p q hpq
  refine disjoint_left.2 fun z hzp hzq => hpq ?_
  obtain ⟨σ, rfl, hσ⟩ := D.mem_segmentSet.1 hzp
  obtain ⟨τ, rfl, hτ⟩ := D.mem_segmentSet.1 hzq
  exact D.segment_eq_of_sidesMeet (D.sidesMeet_iff_inter_nonempty.2 ⟨z, hσ, hτ⟩)

/-- A segment is connected. -/
theorem isConnected_segmentSet (p : D.SmithVertex) : IsConnected (D.segmentSet p) := by
  refine IsConnected.biUnion_of_reflTransGen (D.segment_surjective p)
    (fun σ _ => D.isConnected_side σ) fun σ hσ τ hτ => ?_
  have h := D.segment_eq_segment_iff.1 (hσ.trans hτ.symm)
  rw [← Relation.reflTransGen_symmGen] at h
  clear hτ
  -- Every side of a chain starting on `p` is on `p`.
  induction h with
  | refl => exact .refl
  | @tail τ υ hτ hυ ih =>
    refine ih.tail ⟨?_, ?_⟩
    · rcases hυ with h | h
      · exact D.sidesMeet_iff_inter_nonempty.1 h
      · exact inter_comm _ _ ▸ D.sidesMeet_iff_inter_nonempty.1 h
    · rw [Relation.reflTransGen_symmGen] at hτ
      exact (D.segment_eq_segment_iff.2 hτ).symm.trans hσ

variable [Finite ι]

/-- In a finite tiling, every segment is compact. -/
theorem isCompact_segmentSet (p : D.SmithVertex) : IsCompact (D.segmentSet p) :=
  (toFinite _).isCompact_biUnion fun σ _ => D.isCompact_side σ

/-- **Segments are horizontal line segments.** In a finite tiling, the sides carried by a segment
fill a single closed horizontal line segment of positive length. -/
theorem exists_segmentSet_eq_Icc_prod (p : D.SmithVertex) :
    ∃ l r, l < r ∧ D.segmentSet p = Icc l r ×ˢ {D.level p} := by
  obtain ⟨l, r, hlr⟩ : ∃ l r, Prod.fst '' D.segmentSet p = Icc l r :=
    ⟨_, _, eq_Icc_of_connected_compact
      ((D.isConnected_segmentSet p).image _ continuous_fst.continuousOn)
      ((D.isCompact_segmentSet p).image continuous_fst)⟩
  refine ⟨l, r, ?_, ?_⟩
  · -- The segment contains a side, which has positive length.
    obtain ⟨σ, rfl⟩ := D.segment_surjective p
    have hsub := image_mono (f := Prod.fst) (D.side_subset_segmentSet σ)
    rw [hlr, side, fst_image_prod _ (singleton_nonempty _),
      Icc_subset_Icc_iff (le_add_of_nonneg_right (D.a_pos σ.2).le)] at hsub
    exact hsub.1.trans_lt ((lt_add_of_pos_right _ (D.a_pos σ.2)).trans_le hsub.2)
  · rw [← hlr]
    ext z
    refine ⟨fun hz => ⟨mem_image_of_mem _ hz, D.snd_eq_level_of_mem_segmentSet hz⟩, ?_⟩
    rintro ⟨⟨w, hw, hwz⟩, hz⟩
    rwa [← Prod.ext hwz ((D.snd_eq_level_of_mem_segmentSet hw).trans hz.symm)]

/-- **Segments are the maximal horizontal segments.** In a finite tiling, the segments are the
connected components of the union of all horizontal sides. -/
theorem isComponentFamily_segmentSet :
    IsComponentFamily (⋃ σ, D.side σ) D.segmentSet :=
  D.iUnion_segmentSet ▸ (locallyFinite_of_finite _).isComponentFamily_iUnion
    (fun p => (D.isCompact_segmentSet p).isClosed) D.isConnected_segmentSet
    D.pairwise_disjoint_segmentSet

/-- In a finite tiling, two horizontal sides lie on the same segment exactly when their points lie
in the same connected component of the union of all horizontal sides. -/
theorem segment_eq_segment_iff_connectedComponentIn_eq {σ τ : Bool × ι} {z w : ℝ × ℝ}
    (hz : z ∈ D.side σ) (hw : w ∈ D.side τ) :
    D.segment σ = D.segment τ ↔
      connectedComponentIn (⋃ σ, D.side σ) z = connectedComponentIn (⋃ σ, D.side σ) w := by
  have h := D.isComponentFamily_segmentSet
  rw [← h.eq_connectedComponentIn _ (D.side_subset_segmentSet σ hz),
    ← h.eq_connectedComponentIn _ (D.side_subset_segmentSet τ hw), h.injective.eq_iff]

end RectTiling

end TauCeti

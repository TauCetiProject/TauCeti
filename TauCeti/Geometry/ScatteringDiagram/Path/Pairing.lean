/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Pairing.ParameterSubdivision
public import TauCeti.Geometry.ScatteringDiagram.Path.Subdivision
public import Mathlib.Combinatorics.Quiver.Path.Weight

/-!
# Subdivision invariance of polygonal path pairings

Sum the intersection pairings of a finite wall cochain presentation along the
segments of a polygonal path. When the wall family covers the presentation
support, inserting allowed vertices preserves the sum. For a presentation
indexed by walls, only the crossed indices can contribute to a segment pairing.

Adapted from `Path.lean` and `Segment.lean` in
`Mei/Geometry/ScatteringDiagram/DirectedDiagram/DefectCochain` in [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache-2.0).
Original copyright (c) 2026 Mei contributors. Original author Codex.
-/

public section

open Set TauCeti TauCeti.OrientedCell

namespace TauCeti.WallComplement.AdmissibleSegment

variable {N V ι : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} {W : ι → Set V} {x y : WallComplement W}

/-- An admissible segment is transverse to an oriented cell supported on one of its walls. -/
theorem isTransverse_of_carrier_eq (e : AdmissibleSegment x y) (τ : OrientedCell h 1)
    {j : ι} (hτ : τ.carrier = W j) : τ.IsTransverse ![x.val, y.val] := by
  rw [τ.isTransverse_pair_iff, τ.isWeaklyTransverse_pair_iff, hτ]
  refine ⟨⟨?_, ?_⟩, x.notMem j, y.notMem j⟩
  · rw [segment_eq_image_lineMap]
    apply disjoint_left.mpr
    rintro p ⟨t, ht, rfl⟩ hp
    exact e.regular t ht (mem_singularSupport.mpr (Or.inl ⟨j, hp⟩))
  · rintro ⟨p, hp, hpτ⟩
    rw [segment_eq_image_lineMap] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    exact e.transverse j ⟨t, ht, hpτ⟩

end TauCeti.WallComplement.AdmissibleSegment

namespace TauCeti.WallComplement

variable {N V R E ι : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} [Semiring R] [AddCommGroup E] [Module R E]
  [Fintype ι] {W : ι → Set V} {x y : WallComplement W}

/-- A segment pairs with a wall-indexed presentation by summing over any finite set
containing all crossed wall indices. In particular, a segment with a single
crossing reads one signed coefficient. -/
theorem intersectionPairing_sum_single_of_crossings_subset (σ : ι → OrientedCell h 1)
    (hσ : ∀ j, (σ j).carrier ⊆ W j) (c : ι → E) (s : Finset ι)
    (hs : ∀ j t, (j, t) ∈ crossings x y → j ∈ s) :
    intersectionPairing (R := R) ![x.val, y.val] (∑ j, Finsupp.single (σ j) (c j)) =
      ∑ j ∈ s, (σ j).intersectionIndex ![x.val, y.val] • c j := by
  classical
  simp only [map_sum, intersectionPairing_single]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  rw [intersectionIndex_of_disjoint, zero_smul]
  rw [Matrix.range_cons_cons_empty, convexHull_pair, segment_eq_image_lineMap, Set.disjoint_left]
  rintro z ⟨t, ht, rfl⟩ hz
  exact hj (hs j t ((mem_crossings x y j t).mpr ⟨ht, hσ j hz⟩))

end TauCeti.WallComplement

namespace Quiver.Path

variable {N V R E ι : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} [Semiring R] [AddCommGroup E] [Module R E]
  {W : ι → Set V} {x y : WallComplement W}

/-- The sum of segment pairings with a wall cochain presentation is invariant
under admissible subdivision if each support cell is covered by the walls. -/
theorem IsSubdivision.addWeightOfEPs_intersectionPairing_eq {p q : AdmissiblePLPath x y}
    (hpq : p.IsSubdivision q) (f : OrientedCell h 1 →₀ E)
    (hf : ∀ σ ∈ f.support, σ.carrier ⊆ ⋃ j, W j) :
    q.addWeightOfEPs (fun a b => intersectionPairing (R := R) ![a.val, b.val] f) =
      p.addWeightOfEPs (fun a b => intersectionPairing (R := R) ![a.val, b.val] f) := by
  induction hpq with
  | refl => rfl
  | @split x y z e e₁ e₂ t ht hz =>
    have hzseg : z.val ∈ segment ℝ x.val y.val :=
      hz ▸ lineMap_mem_segment ℝ x.val y.val (Ioo_subset_Icc_self ht)
    have hmiss (σ : OrientedCell h 1) (hσ : σ ∈ f.support) : z.val ∉ σ.carrier := by
      intro hzσ
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hf σ hσ hzσ)
      exact z.notMem j hj
    simpa only [addWeightOfEPs_comp, Quiver.Hom.toPath, addWeightOfEPs_cons,
      addWeightOfEPs_nil, zero_add] using
      (intersectionPairing_subdivide (R := R) f hzseg hmiss).symm
  | comp _ _ ihp ihq => simp only [addWeightOfEPs_comp, ihp, ihq]
  | trans _ _ ihpq ihqr => exact ihqr.trans ihpq

end Quiver.Path

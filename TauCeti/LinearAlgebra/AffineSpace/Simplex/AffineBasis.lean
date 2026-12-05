/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid
import TauCeti.LinearAlgebra.AffineSpace.Basis

/-!
# The barycentric coordinates of a spanning simplex

The vertices of a simplex whose affine span is the whole space form an affine basis
(`Affine.Simplex.affineBasis`), and the barycentric coordinates of a point relative to the simplex
are its coordinates `(s.affineBasis hs).coord i` relative to that basis: affine functions on the
whole space with `λᵢ(vⱼ) = δᵢⱼ` and `∑ᵢ λᵢ = 1`.

The coordinates of an affine combination of the vertices are its weights
(`Affine.Simplex.coord_affineBasis_affineCombination`), the affine span of a face is cut out by
the vanishing of the coordinates at the vertices outside the face
(`Affine.Simplex.mem_affineSpan_face_iff`, `Affine.Simplex.mem_affineSpan_faceOpposite_iff`),
the closed and open simplex and closed facets are characterized by coordinate signs
(`Affine.Simplex.mem_closedInterior_iff_forall_coord_nonneg`,
`Affine.Simplex.mem_interior_iff_forall_coord_pos`,
`Affine.Simplex.mem_closedInterior_faceOpposite_iff`), and
`Affine.Simplex.coord_faceOppositeCentroid_eq` computes the coordinates of the facet centroid.
-/

public section

open Finset

namespace Affine.Simplex

variable {k V P : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P] {n : ℕ}
  (s : Simplex k P n) (hs : affineSpan k (Set.range s.points) = ⊤)

/-- The vertices of a simplex spanning its affine space, as an affine basis. The coordinates
relative to this basis are the barycentric coordinates relative to the simplex. -/
def affineBasis : AffineBasis (Fin (n + 1)) k P :=
  ⟨s.points, s.independent, hs⟩

@[simp]
theorem coe_affineBasis : ⇑(s.affineBasis hs) = s.points :=
  (rfl)

/-- The barycentric coordinates of an affine combination of the vertices are its weights. -/
theorem coord_affineBasis_affineCombination {w : Fin (n + 1) → k} (hw : ∑ i, w i = 1)
    (i : Fin (n + 1)) : (s.affineBasis hs).coord i (univ.affineCombination k s.points w) = w i := by
  simpa using (s.affineBasis hs).coord_apply_combination_of_mem (mem_univ i) hw

/-- A point lies in the affine span of a face iff its barycentric coordinates at the vertices
outside the face vanish. -/
theorem mem_affineSpan_face_iff [Nontrivial k] {fs : Finset (Fin (n + 1))} {m : ℕ}
    (h : #fs = m + 1) {x : P} :
    x ∈ affineSpan k (Set.range (s.face h).points) ↔
      ∀ i ∉ fs, (s.affineBasis hs).coord i x = 0 := by
  rw [range_face_points, ← s.coe_affineBasis hs, AffineBasis.mem_affineSpan_image_iff]
  simp

/-- A point lies in the affine span of the facet opposite the vertex `vᵢ` iff its `i`-th
barycentric coordinate vanishes. -/
theorem mem_affineSpan_faceOpposite_iff [Nontrivial k] [NeZero n] (i : Fin (n + 1)) {x : P} :
    x ∈ affineSpan k (Set.range (s.faceOpposite i).points) ↔
      (s.affineBasis hs).coord i x = 0 := by
  rw [range_faceOpposite_points, ← s.coe_affineBasis hs, AffineBasis.mem_affineSpan_image_iff]
  simp

/-- A point lies in the closed simplex iff all its barycentric coordinates are nonnegative. -/
theorem mem_closedInterior_iff_forall_coord_nonneg [PartialOrder k] [IsOrderedAddMonoid k]
    {x : P} :
    x ∈ s.closedInterior ↔ ∀ i, 0 ≤ (s.affineBasis hs).coord i x := by
  have hsum := (s.affineBasis hs).sum_coord_apply_eq_one x
  conv_lhs => rw [← (s.affineBasis hs).affineCombination_coord_eq_self x, s.coe_affineBasis hs]
  rw [s.affineCombination_mem_closedInterior_iff hsum]
  refine ⟨fun h i => (h i).1, fun h i => ⟨h i, ?_⟩⟩
  exact (single_le_sum (fun j _ => h j) (mem_univ i)).trans_eq hsum

/-- A point lies in the open simplex of positive dimension iff all its barycentric coordinates are
positive. -/
theorem mem_interior_iff_forall_coord_pos [PartialOrder k] [IsOrderedAddMonoid k] [NeZero n]
    {x : P} :
    x ∈ s.interior ↔ ∀ i, 0 < (s.affineBasis hs).coord i x := by
  have hsum := (s.affineBasis hs).sum_coord_apply_eq_one x
  conv_lhs => rw [← (s.affineBasis hs).affineCombination_coord_eq_self x, s.coe_affineBasis hs]
  rw [s.affineCombination_mem_interior_iff hsum]
  refine ⟨fun h i => (h i).1, fun h i => ⟨h i, ?_⟩⟩
  obtain ⟨j, -, hji⟩ := (univ : Finset (Fin (n + 1))).exists_mem_ne
    (by simpa using NeZero.pos n) i
  exact (single_lt_sum (f := fun t => (s.affineBasis hs).coord t x)
    hji (mem_univ i) (mem_univ j) (h j) fun t _ _ => (h t).le).trans_eq hsum

/-- A point lies in the closed facet opposite vertex `r` iff its `r`-th barycentric coordinate
vanishes and all other coordinates are nonnegative. -/
theorem mem_closedInterior_faceOpposite_iff [PartialOrder k] [IsOrderedAddMonoid k] [NeZero n]
    (r : Fin (n + 1)) {x : P} :
    x ∈ (s.faceOpposite r).closedInterior ↔
      (s.affineBasis hs).coord r x = 0 ∧ ∀ i ≠ r, 0 ≤ (s.affineBasis hs).coord i x := by
  have hsum := (s.affineBasis hs).sum_coord_apply_eq_one x
  conv_lhs =>
    rw [← (s.affineBasis hs).affineCombination_coord_eq_self x, s.coe_affineBasis hs,
      Simplex.faceOpposite]
  rw [s.affineCombination_mem_closedInterior_face_iff_nonneg _ hsum]
  simp [and_comm]

end Affine.Simplex

namespace Affine.Simplex

/-- The barycentric coordinates of the centroid of the facet opposite vertex `r` are `0` at `r` and
`n⁻¹` at all other vertices. -/
@[simp]
theorem coord_faceOppositeCentroid_eq {k V P : Type*} [DivisionRing k] [CharZero k]
    [AddCommGroup V] [Module k V] [AddTorsor V P] {n : ℕ} [NeZero n] (s : Simplex k P n)
    (hs : affineSpan k (Set.range s.points) = ⊤) (r i : Fin (n + 1)) :
    (s.affineBasis hs).coord i (s.faceOppositeCentroid r) = if i = r then 0 else (n : k)⁻¹ := by
  rw [s.faceOppositeCentroid_eq_affineCombination, ← s.coe_affineBasis hs]
  have hsum : ∑ _ ∈ ({r}ᶜ : Finset (Fin (n + 1))), (n : k)⁻¹ = 1 := by
    simp [card_compl, NeZero.ne n]
  by_cases hi : i = r
  · subst hi
    simp only [↓reduceIte]
    exact (s.affineBasis hs).coord_apply_combination_of_notMem (by simp) hsum
  · simp only [hi, ↓reduceIte]
    exact (s.affineBasis hs).coord_apply_combination_of_mem (by simp [hi]) hsum

end Affine.Simplex

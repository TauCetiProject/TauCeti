/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid
import TauCeti.LinearAlgebra.AffineSpace.Basis

/-!
# The barycentric coordinates of a spanning simplex

The vertices of a simplex whose affine span is the whole space form an affine basis
(`Affine.Simplex.affineBasis`), and the barycentric coordinates of a point relative to the simplex
are its coordinates `(s.affineBasis hs).coord i` relative to that basis: affine functions on the
whole space with `λᵢ(vⱼ) = δᵢⱼ` and `∑ᵢ λᵢ = 1`.

The coordinates of an affine combination of the vertices are its weights
(`Affine.Simplex.coord_affineBasis_affineCombination`), every point is the affine combination of
the vertices with its coordinates as weights (`Affine.Simplex.affineCombination_coord_affineBasis`),
and the affine span of a face is cut out
by the vanishing of the coordinates at the vertices outside the face
(`Affine.Simplex.mem_affineSpan_face_iff`, `Affine.Simplex.mem_affineSpan_faceOpposite_iff`). In
particular the `i`-th coordinate vanishes on the closed facet opposite the vertex `vᵢ`
(`Affine.Simplex.coord_affineBasis_eq_zero_of_mem_closedInterior_faceOpposite`), and the centroid
of that facet has all other coordinates equal to `1 / n`
(`Affine.Simplex.coord_affineBasis_faceOppositeCentroid`).
Over an ordered ring, the closed simplex is cut out by the nonnegativity of the coordinates
(`Affine.Simplex.mem_closedInterior_iff_coord_nonneg`), the open simplex by their positivity
(`Affine.Simplex.mem_interior_iff_coord_pos`), and a closed facet by the nonnegativity of the
coordinates together with the vanishing of the coordinate of the opposite vertex
(`Affine.Simplex.mem_closedInterior_faceOpposite_iff_coord`).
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

/-- Every point is the affine combination of the vertices with its barycentric coordinates as
weights. -/
@[simp]
theorem affineCombination_coord_affineBasis (x : P) :
    univ.affineCombination k s.points (fun i ↦ (s.affineBasis hs).coord i x) = x := by
  simpa using (s.affineBasis hs).affineCombination_coord_eq_self x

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

/-- The `i`-th barycentric coordinate vanishes on the closed facet opposite the vertex `vᵢ`. -/
theorem coord_affineBasis_eq_zero_of_mem_closedInterior_faceOpposite [Nontrivial k]
    [PartialOrder k] [NeZero n] {i : Fin (n + 1)} {x : P}
    (hx : x ∈ (s.faceOpposite i).closedInterior) : (s.affineBasis hs).coord i x = 0 :=
  (s.mem_affineSpan_faceOpposite_iff hs i).1
    ((s.faceOpposite i).closedInterior_subset_affineSpan hx)

/-- The barycentric coordinates of the centroid of the facet opposite the vertex `vᵢ` are `0` at
`i` and `1 / n` at the other `n` vertices. -/
theorem coord_affineBasis_faceOppositeCentroid {𝕜 : Type*} [DivisionRing 𝕜] [CharZero 𝕜]
    [Module 𝕜 V] [NeZero n] (t : Simplex 𝕜 P n) (ht : affineSpan 𝕜 (Set.range t.points) = ⊤)
    (i j : Fin (n + 1)) :
    (t.affineBasis ht).coord j (t.faceOppositeCentroid i) = if j = i then 0 else (n : 𝕜)⁻¹ := by
  have hsum : ∑ _l ∈ ({i}ᶜ : Finset (Fin (n + 1))), (n : 𝕜)⁻¹ = 1 := by
    simp [card_compl, NeZero.ne n]
  rw [faceOppositeCentroid_eq_affineCombination, ← t.coe_affineBasis ht]
  split_ifs with h
  · exact (t.affineBasis ht).coord_apply_combination_of_notMem (by simp [h]) hsum
  · exact (t.affineBasis ht).coord_apply_combination_of_mem (by simpa using h) hsum

section Order

variable [PartialOrder k] [IsOrderedRing k]

/-- A point lies in the closed simplex iff its barycentric coordinates are nonnegative. -/
theorem mem_closedInterior_iff_coord_nonneg {x : P} :
    x ∈ s.closedInterior ↔ ∀ i, 0 ≤ (s.affineBasis hs).coord i x := by
  set b := s.affineBasis hs
  conv_lhs => rw [← s.affineCombination_coord_affineBasis hs x]
  rw [s.affineCombination_mem_closedInterior_iff (b.sum_coord_apply_eq_one x)]
  refine ⟨fun h i ↦ (h i).1, fun h i ↦ ⟨h i, ?_⟩⟩
  rw [← b.sum_coord_apply_eq_one x]
  exact single_le_sum (fun j _ ↦ h j) (mem_univ i)

/-- A point lies in the closed facet opposite the vertex `vᵢ` iff its barycentric coordinates are
nonnegative and its `i`-th coordinate vanishes. -/
theorem mem_closedInterior_faceOpposite_iff_coord [NeZero n] (i : Fin (n + 1)) {x : P} :
    x ∈ (s.faceOpposite i).closedInterior ↔
      (∀ j, 0 ≤ (s.affineBasis hs).coord j x) ∧ (s.affineBasis hs).coord i x = 0 := by
  set b := s.affineBasis hs
  conv_lhs => rw [← s.affineCombination_coord_affineBasis hs x]
  rw [faceOpposite, s.affineCombination_mem_closedInterior_face_iff_nonneg
    (fs := {i}ᶜ) (m := n - 1) (by simp [card_compl, NeZero.one_le])
    (b.sum_coord_apply_eq_one x)]
  simp only [mem_compl, mem_singleton, not_not, forall_eq]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun j ↦ ?_, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨fun j _ ↦ h₁ j, h₂⟩⟩
  by_cases hj : j = i
  · rw [hj, h₂]
  · exact h₁ j hj

end Order

/-- A point lies in the open simplex of positive dimension iff its barycentric coordinates are
positive. -/
theorem mem_interior_iff_coord_pos [PartialOrder k] [IsStrictOrderedRing k] [NeZero n] {x : P} :
    x ∈ s.interior ↔ ∀ i, 0 < (s.affineBasis hs).coord i x := by
  set b := s.affineBasis hs
  conv_lhs => rw [← s.affineCombination_coord_affineBasis hs x]
  rw [s.affineCombination_mem_interior_iff (b.sum_coord_apply_eq_one x)]
  refine ⟨fun h i ↦ (h i).1, fun h i ↦ ⟨h i, ?_⟩⟩
  -- Some other vertex has a positive coordinate, because the dimension is positive.
  have : Nontrivial (Fin (n + 1)) :=
    Fin.nontrivial_iff_two_le.mpr (by have := NeZero.ne n; omega)
  obtain ⟨j, hji⟩ := exists_ne i
  rw [← b.sum_coord_apply_eq_one x]
  exact single_lt_sum hji (mem_univ i) (mem_univ j) (h j) fun l _ _ ↦ (h l).le

end Affine.Simplex

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import TauCeti.LinearAlgebra.AffineSpace.Basis

/-!
# The barycentric coordinates of a spanning simplex

The vertices of a simplex whose affine span is the whole space form an affine basis
(`Affine.Simplex.affineBasis`), and the barycentric coordinates of a point relative to the simplex
are its coordinates `(s.affineBasis hs).coord i` relative to that basis: affine functions on the
whole space with `λᵢ(vⱼ) = δᵢⱼ` and `∑ᵢ λᵢ = 1`.

The coordinates of an affine combination of the vertices are its weights
(`Affine.Simplex.coord_affineBasis_affineCombination`), and the affine span of a face is cut out
by the vanishing of the coordinates at the vertices outside the face
(`Affine.Simplex.mem_affineSpan_face_iff`, `Affine.Simplex.mem_affineSpan_faceOpposite_iff`).
Over an ordered ring, a closed face is cut out by the nonnegativity of all
coordinates and the vanishing of the coordinates outside the face
(`Affine.Simplex.mem_closedInterior_face_iff`,
`Affine.Simplex.mem_closedInterior_faceOpposite_iff`).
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

/-- A point belongs to a closed face iff its barycentric coordinates are nonnegative and
vanish outside the face. -/
theorem mem_closedInterior_face_iff [PartialOrder k] [IsOrderedAddMonoid k]
    {fs : Finset (Fin (n + 1))} {m : ℕ} (h : #fs = m + 1) {x : P} :
    x ∈ (s.face h).closedInterior ↔
      (∀ j, 0 ≤ (s.affineBasis hs).coord j x) ∧ ∀ j ∉ fs, (s.affineBasis hs).coord j x = 0 := by
  set b := s.affineBasis hs
  conv_lhs => rw [← b.affineCombination_coord_eq_self x, coe_affineBasis,
    affineCombination_mem_closedInterior_face_iff_nonneg _ _ (b.sum_coord_apply_eq_one x)]
  refine and_congr_left fun hz ↦ ⟨fun hp j ↦ ?_, fun hp j _ ↦ hp j⟩
  by_cases hj : j ∈ fs
  · exact hp j hj
  · exact (hz j hj).ge

/-- A point lies in the closed facet opposite the vertex `vᵢ` iff its barycentric coordinates are
nonnegative and its `i`-th coordinate vanishes. -/
theorem mem_closedInterior_faceOpposite_iff [PartialOrder k] [IsOrderedAddMonoid k] [NeZero n]
    (i : Fin (n + 1)) {x : P} :
    x ∈ (s.faceOpposite i).closedInterior ↔
      (∀ j, 0 ≤ (s.affineBasis hs).coord j x) ∧ (s.affineBasis hs).coord i x = 0 := by
  simp [faceOpposite, s.mem_closedInterior_face_iff hs]

end Affine.Simplex

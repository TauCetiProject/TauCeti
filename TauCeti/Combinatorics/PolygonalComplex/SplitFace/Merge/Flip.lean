/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PolygonalComplex.FaceReindex
public import TauCeti.Combinatorics.PolygonalComplex.SplitFace.Link
public import TauCeti.Combinatorics.PolygonalComplex.SplitFace.Merge.Link

/-!
# Flipping the common side of two faces of a polygonal complex

Two faces `g₁ = x₀ ⋯ xₐ₋₁ d` and `g₂ = d⁻¹ y₀ ⋯ y_b₋₁` of a polygonal complex that can be merged
along `d` (`PolygonalComplex.IsMergeable`) form the polygon `x₀ ⋯ xₐ₋₁ y₀ ⋯ y_b₋₁`, of which `d` is
a diagonal. When `g₂` has at least two sides, the *flip* replaces `d` by the diagonal `e` whose
ends are one corner further along the polygon. When `g₁` also has at least two sides, the two
faces become `x₁ ⋯ xₐ₋₁ y₀ e` and `e⁻¹ y₁ ⋯ y_b₋₁ x₀`. For two triangles `x₀ x₁ d` and
`d⁻¹ y₀ y₁` these are the triangles `x₁ y₀ e` and `e⁻¹ y₁ x₀`: the flip exchanges the two
diagonals of a quadrilateral, the two-triangle diagonal flip of a triangulated surface. In the
degenerate case `g₁ = d`, where `d` is a loop, the two faces become `e` and
`e⁻¹ y₁ ⋯ y_b₋₁ y₀`.

The flip is built from the moves already available: merge the two faces
(`PolygonalComplex.mergeFaces`), move the starting point of the merged face forward by one side
(`PolygonalComplex.rotateFaces`), and split it again at the corner where `y₀` ends
(`PolygonalComplex.splitFace`). Each of the three steps keeps the vertices, the Euler
characteristic, orientability and the surface links, so the flip does too; for orientability
`simp` proves this from the lemmas of the three steps, so no separate lemma is stated. The two new
faces have as many sides as `g₁` and `g₂` respectively, and the other faces are unchanged, so a
complex all of whose faces are triangles stays one.

A flip need not preserve `PolygonalComplex.IsTriangulated`: when the two vertices opposite `d` are
already joined by an edge, the new diagonal is parallel to it.

## Main definitions

* `TauCeti.PolygonalComplex.flipFaces`: the complex obtained by flipping the common side of two
  mergeable faces.
* `TauCeti.PolygonalComplex.flipFacesCornerOrigin`: the side occurrence of the original complex,
  or the new dart, at a position along a face of the flipped complex.
* `TauCeti.SurfaceModel.flipFaces`: the same for surface models.

## Main results

* `TauCeti.PolygonalComplex.outgoing_flipFaces`: a side of the flipped complex is attached along
  the dart given by `flipFacesCornerOrigin`. The lemmas `flipFacesCornerOrigin_inr_true_of_lt`,
  `flipFacesCornerOrigin_inr_true_of_eq`, `flipFacesCornerOrigin_inr_true_of_not_lt`,
  `flipFacesCornerOrigin_inr_false_of_eq_zero`, `flipFacesCornerOrigin_inr_false_of_lt`,
  `flipFacesCornerOrigin_inr_false_of_eq` and
  `flipFacesCornerOrigin_inr_false_of_eq_of_sides_eq_one` evaluate it at every position of the
  two new faces.
* `TauCeti.PolygonalComplex.src_flipFaces_inr_true`,
  `TauCeti.PolygonalComplex.tgt_flipFaces_inr_true`: the ends of the new edge.
* `TauCeti.PolygonalComplex.sides_flipFaces`: the faces of the flipped complex correspond to
  those of the original under `TauCeti.PolygonalComplex.splitFaceMergeFacesFaceEquiv`, with the
  same numbers of sides.
* `TauCeti.PolygonalComplex.sides_flipFaces_eq`: if every face has `n` sides, so does every face
  of the flipped complex.
* `TauCeti.PolygonalComplex.eulerChar_flipFaces`: the Euler characteristic is unchanged, with no
  finiteness assumption.
* `TauCeti.PolygonalComplex.HasSurfaceLink.flipFaces`: a surface link stays a surface link.

## References

* J. Gallier, D. Xu, *A Guide to the Classification Theorem for Compact Surfaces*, Springer, 2013,
  Chapter 6, Definition 6.3, operation (P2) and its inverse.
* A. Hatcher, *On triangulations of surfaces*, Topology Appl. 40 (1991), 189–194 (diagonal flips).
-/

public section

universe u v w

namespace TauCeti

namespace PolygonalComplex

variable {C : PolygonalComplex.{u, v, w}} {g₁ g₂ : C.Face} (h : C.IsMergeable g₁ g₂)
  (h₂ : 1 < C.sides g₂)

/-- The complex obtained from the mergeable faces `g₁ = x₀ ⋯ xₐ₋₁ d` and `g₂ = d⁻¹ y₀ ⋯ y_b₋₁` by
flipping their common side `d`. It is the merged complex, with the starting point of the merged
face moved forward by one side, split at the corner where `y₀` ends along a new edge `e`. When
`g₁` has at least two sides, the two faces are replaced by `x₁ ⋯ xₐ₋₁ y₀ e` (the face
`.inr true`) and `e⁻¹ y₁ ⋯ y_b₋₁ x₀` (the face `.inr false`); when `g₁ = d`, by `e` and
`e⁻¹ y₁ ⋯ y_b₋₁ y₀`. It is reducible, so that its one-skeleton and faces are seen to be those of
this composite. -/
abbrev flipFaces : PolygonalComplex.{u, v, w} :=
  ((C.mergeFaces h).rotateFaces fun g => g.elim 1 fun _ => 0).splitFace none
    ⟨C.sides g₁ - 1, sides_sub_one_lt_mergeFacesSides h₂⟩

/-! ### Side occurrences -/

/-- The side occurrence of `C`, or the new dart, at a position along a face of the flipped
complex: `Sum.inl c` for the side occurrence `c` of `C`, and `Sum.inr b` for the new dart
(`b = true`) or its reverse. -/
def flipFacesCornerOrigin (c : (C.flipFaces h h₂).Corner) : C.Corner ⊕ Bool :=
  Sum.map (fun c' : (C.mergeFaces h).Corner => C.mergeFacesCornerOrigin g₁ g₂
      ⟨c'.1, (finRotate _ ^ (c'.1.elim 1 fun _ => 0)) c'.2⟩) id
    (((C.mergeFaces h).rotateFaces fun g => g.elim 1 fun _ => 0).splitFaceCornerOrigin none
      ⟨C.sides g₁ - 1, sides_sub_one_lt_mergeFacesSides h₂⟩ c)

/-- A side of the flipped complex is attached along the dart of the side occurrence of `C` at its
position, or along the new dart. -/
theorem outgoing_flipFaces (c : (C.flipFaces h h₂).Corner) :
    Sum.map Subtype.val id ((C.flipFaces h h₂).outgoing c) =
      Sum.map C.outgoing id (flipFacesCornerOrigin h h₂ c) := by
  rw [outgoing_splitFace, flipFacesCornerOrigin, Sum.map_map, Sum.map_map]
  refine congrFun (congrArg₂ Sum.map (funext fun c' => ?_) rfl) _
  simp only [Function.comp_apply, outgoing_rotateFaces, coe_outgoing_mergeFaces]

/-- A position of the rotated merged face is the next position of the merged face. -/
private theorem flipFacesCornerOrigin_of_eq_inl {c : (C.flipFaces h h₂).Corner}
    {i : Fin (C.mergeFacesSides g₁ g₂ none)}
    (hc : ((C.mergeFaces h).rotateFaces fun g => g.elim 1 fun _ => 0).splitFaceCornerOrigin none
      ⟨C.sides g₁ - 1, sides_sub_one_lt_mergeFacesSides h₂⟩ c = .inl ⟨none, i⟩) :
    flipFacesCornerOrigin h h₂ c =
      .inl (C.mergeFacesCornerOrigin g₁ g₂ ⟨none, finRotate _ i⟩) := by
  rw [flipFacesCornerOrigin, hc]
  simp

omit h in
include h₂ in
/-- At a position of the merged face before its last position on `g₁`, the rotation adds one. -/
private theorem coe_finRotate_mergeFacesSides_of_lt_pred
    (i : Fin (C.mergeFacesSides g₁ g₂ none)) (hi : (i : ℕ) < C.sides g₁ - 1) :
    (finRotate _ i : ℕ) = i + 1 := by
  have := C.mergeFacesSides_none g₁ g₂
  exact Fin.coe_finRotate_of_add_one_lt (by omega)

/-- The sides `x₁ ⋯ xₐ₋₁` of the face `.inr true` of the flipped complex are those of `g₁` one
position further. -/
theorem flipFacesCornerOrigin_inr_true_of_lt {k : Fin (C.sides g₁ - 1 + 1)}
    (hk : (k : ℕ) + 1 < C.sides g₁ - 1) :
    flipFacesCornerOrigin h h₂ ⟨.inr true, k⟩ = .inl ⟨g₁, ⟨k + 1, by omega⟩⟩ := by
  have := sides_sub_one_lt_mergeFacesSides (g₁ := g₁) h₂
  rw [flipFacesCornerOrigin_of_eq_inl h h₂
    (splitFaceCornerOrigin_inr_true_of_lt (by dsimp only; omega)),
    mergeFacesCornerOrigin_none_of_lt
      (by rw [coe_finRotate_mergeFacesSides_of_lt_pred h₂ _ (by dsimp only; omega)]; exact hk)]
  refine congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext ?_)))
  exact coe_finRotate_mergeFacesSides_of_lt_pred h₂ _ (by dsimp only; omega)

/-- The side `y₀` of the face `.inr true` of the flipped complex is the second side of `g₂`. -/
theorem flipFacesCornerOrigin_inr_true_of_eq {k : Fin (C.sides g₁ - 1 + 1)}
    (hk : (k : ℕ) + 1 = C.sides g₁ - 1) :
    flipFacesCornerOrigin h h₂ ⟨.inr true, k⟩ = .inl ⟨g₂, ⟨1, h₂⟩⟩ := by
  have := sides_sub_one_lt_mergeFacesSides (g₁ := g₁) h₂
  rw [flipFacesCornerOrigin_of_eq_inl h h₂
    (splitFaceCornerOrigin_inr_true_of_lt (by dsimp only; omega)),
    mergeFacesCornerOrigin_none_of_not_lt
      (by
        rw [coe_finRotate_mergeFacesSides_of_lt_pred h₂ _ (by dsimp only; omega)]
        dsimp only
        omega)]
  refine congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext ?_)))
  dsimp only
  rw [coe_finRotate_mergeFacesSides_of_lt_pred h₂ _ (by dsimp only; omega)]
  dsimp only
  omega

/-- The last side of the face `.inr true` of the flipped complex is the new dart. -/
theorem flipFacesCornerOrigin_inr_true_of_not_lt {k : Fin (C.sides g₁ - 1 + 1)}
    (hk : ¬(k : ℕ) < C.sides g₁ - 1) :
    flipFacesCornerOrigin h h₂ ⟨.inr true, k⟩ = .inr true := by
  rw [flipFacesCornerOrigin, splitFaceCornerOrigin_inr_true_of_not_lt hk]
  rfl

/-- The first side of the face `.inr false` of the flipped complex is the reverse of the new
dart. -/
theorem flipFacesCornerOrigin_inr_false_of_eq_zero
    {k : Fin (C.sides g₁ + C.sides g₂ - 2 - (C.sides g₁ - 1) + 1)} (hk : (k : ℕ) = 0) :
    flipFacesCornerOrigin h h₂ ⟨.inr false, k⟩ = .inr false := by
  rw [flipFacesCornerOrigin, splitFaceCornerOrigin_inr_false_of_eq_zero hk]
  rfl

/-- Before the last position of the merged face, at the position `C.sides g₁ - 1 + k - 1` of the
side `k ≠ 0` of the face `.inr false`, the rotation adds one. -/
private theorem coe_finRotate_mergeFacesSides_of_lt {k : ℕ} (hk₀ : k ≠ 0)
    (hk : k + 1 < C.sides g₂) (i : Fin (C.mergeFacesSides g₁ g₂ none))
    (hi : (i : ℕ) = C.sides g₁ - 1 + k - 1) : (finRotate _ i : ℕ) = C.sides g₁ - 1 + k := by
  have := C.sides_pos g₁
  have := C.mergeFacesSides_none g₁ g₂
  rw [Fin.coe_finRotate_of_add_one_lt (by omega), hi]
  omega

/-- At the last position of the merged face, reached at the last side `k` of the face
`.inr false`, the rotation wraps around to `0`. -/
private theorem coe_finRotate_mergeFacesSides_of_eq {k : ℕ} (hk : k + 1 = C.sides g₂)
    (i : Fin (C.mergeFacesSides g₁ g₂ none)) (hi : (i : ℕ) = C.sides g₁ - 1 + k - 1) :
    (finRotate _ i : ℕ) = 0 := by
  have := C.sides_pos g₁
  have := C.mergeFacesSides_none g₁ g₂
  rw [Fin.coe_finRotate_eq_ite, ite_eq_left (by omega)]

/-- The sides `y₁ ⋯ y_b₋₁` of the face `.inr false` of the flipped complex are those of `g₂` one
position further. -/
theorem flipFacesCornerOrigin_inr_false_of_lt
    {k : Fin (C.sides g₁ + C.sides g₂ - 2 - (C.sides g₁ - 1) + 1)} (hk₀ : (k : ℕ) ≠ 0)
    (hk : (k : ℕ) + 1 < C.sides g₂) :
    flipFacesCornerOrigin h h₂ ⟨.inr false, k⟩ = .inl ⟨g₂, ⟨k + 1, hk⟩⟩ := by
  have := C.sides_pos g₁
  have hr := fun i hi => coe_finRotate_mergeFacesSides_of_lt (g₁ := g₁) hk₀ hk i hi
  rw [flipFacesCornerOrigin_of_eq_inl h h₂ (splitFaceCornerOrigin_inr_false_of_ne_zero hk₀),
    mergeFacesCornerOrigin_none_of_not_lt (by rw [hr _ rfl]; omega)]
  refine congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext ?_)))
  dsimp only
  rw [hr _ rfl]
  omega

/-- When `g₁` has at least two sides, the last side of the face `.inr false` of the flipped
complex is the first side `x₀` of `g₁`. -/
theorem flipFacesCornerOrigin_inr_false_of_eq
    {k : Fin (C.sides g₁ + C.sides g₂ - 2 - (C.sides g₁ - 1) + 1)}
    (hk : (k : ℕ) + 1 = C.sides g₂) (h₁ : 1 < C.sides g₁) :
    flipFacesCornerOrigin h h₂ ⟨.inr false, k⟩ = .inl ⟨g₁, ⟨0, C.sides_pos g₁⟩⟩ := by
  have hr := fun i hi => coe_finRotate_mergeFacesSides_of_eq (g₁ := g₁) hk i hi
  rw [flipFacesCornerOrigin_of_eq_inl h h₂
    (splitFaceCornerOrigin_inr_false_of_ne_zero (by omega)),
    mergeFacesCornerOrigin_none_of_lt (by rw [hr _ rfl]; omega)]
  exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext (hr _ rfl))))

/-- When `g₁ = d` has one side, the last side of the face `.inr false` of the flipped complex is
the side `y₀` of `g₂`. -/
theorem flipFacesCornerOrigin_inr_false_of_eq_of_sides_eq_one
    {k : Fin (C.sides g₁ + C.sides g₂ - 2 - (C.sides g₁ - 1) + 1)}
    (hk : (k : ℕ) + 1 = C.sides g₂) (h₁ : C.sides g₁ = 1) :
    flipFacesCornerOrigin h h₂ ⟨.inr false, k⟩ = .inl ⟨g₂, ⟨1, h₂⟩⟩ := by
  have hr := fun i hi => coe_finRotate_mergeFacesSides_of_eq (g₁ := g₁) hk i hi
  rw [flipFacesCornerOrigin_of_eq_inl h h₂
    (splitFaceCornerOrigin_inr_false_of_ne_zero (by omega)),
    mergeFacesCornerOrigin_none_of_not_lt (by rw [hr _ rfl]; omega)]
  refine congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext ?_)))
  dsimp only
  rw [hr _ rfl]
  omega

/-- The sides of a face of the flipped complex other than the two new ones are those of the
corresponding face of `C`. -/
theorem flipFacesCornerOrigin_inl (g : {g : C.Face // g ≠ g₁ ∧ g ≠ g₂}) (k : Fin (C.sides g.val)) :
    flipFacesCornerOrigin h h₂ ⟨.inl ⟨some g, Option.some_ne_none g⟩, k⟩ = .inl ⟨g.val, k⟩ := by
  rw [flipFacesCornerOrigin, splitFaceCornerOrigin_inl]
  simp

/-! ### The new edge -/

/-- A corner of the rotated merged face sits where the side of the merged face at the same
position ends. -/
private theorem src_side_rotateFaces_mergeFaces_none (i : Fin (C.mergeFacesSides g₁ g₂ none)) :
    ((C.mergeFaces h).rotateFaces fun g => g.elim 1 fun _ => 0).graph.src
        (((C.mergeFaces h).rotateFaces fun g => g.elim 1 fun _ => 0).side none i) =
      C.graph.tgt (C.outgoing (C.mergeFacesCornerOrigin g₁ g₂ ⟨none, i⟩)) := by
  rw [rotateFaces_side, Option.elim_none, pow_one, ← (C.mergeFaces h).tgt_side,
    ← outgoing_def _ ⟨_, _⟩]
  simp only [SerreGraph.restrict_tgt, coe_outgoing_mergeFaces]

/-- The new dart of the flipped complex starts where the second side `y₀` of `g₂` ends. -/
theorem src_flipFaces_inr_true :
    (C.flipFaces h h₂).graph.src (.inr true) = C.graph.tgt (C.side g₂ ⟨1, h₂⟩) := by
  have := C.sides_pos g₁
  rw [SerreGraph.addEdge_src_inr_true, src_side_rotateFaces_mergeFaces_none,
    mergeFacesCornerOrigin_none_of_not_lt (by dsimp only; omega), outgoing_def]
  refine congrArg (fun i => C.graph.tgt (C.side g₂ i)) (Fin.ext ?_)
  dsimp only
  omega

/-- When `g₁` has at least two sides, the new dart of the flipped complex ends where the first
side `x₀` of `g₁` ends. -/
theorem tgt_flipFaces_inr_true (h₁ : 1 < C.sides g₁) :
    (C.flipFaces h h₂).graph.tgt (.inr true) = C.graph.tgt (C.side g₁ ⟨0, C.sides_pos g₁⟩) := by
  rw [SerreGraph.addEdge_tgt_inr_true, src_side_rotateFaces_mergeFaces_none,
    mergeFacesCornerOrigin_none_of_lt (by dsimp only; omega), outgoing_def]

/-- A face of the flipped complex has as many sides as the face of `C` it corresponds to under
`splitFaceMergeFacesFaceEquiv`, which sends `.inr true` to `g₁`, `.inr false` to `g₂` and every
other face to itself. -/
theorem sides_flipFaces (f : (C.flipFaces h h₂).Face) :
    (C.flipFaces h h₂).sides f = C.sides (C.splitFaceMergeFacesFaceEquiv h h₂ f) := by
  refine Eq.trans ?_ (C.sides_splitFaceMergeFacesFaceEquiv h h₂ f).symm
  -- Rotating the merged face changes neither the faces nor their numbers of sides, so the split
  -- complexes with and without the rotation have the same `sides`. This is `rfl` only once the
  -- kind of face is known, because `splitFaceSides` is defined by cases on it.
  obtain g | _ | _ := f <;> rfl

/-- If every face of `C` has `n` sides, then so does every face of the flipped complex. In
particular a flip of two triangles in a complex whose faces are all triangles gives such a
complex. -/
theorem sides_flipFaces_eq {n : ℕ} (hn : ∀ f, C.sides f = n) (f : (C.flipFaces h h₂).Face) :
    (C.flipFaces h h₂).sides f = n := by
  rw [sides_flipFaces, hn]

/-- Flipping the common side of two faces does not change the Euler characteristic: the flipped
complex has the same vertices, and its edges and faces correspond bijectively to those of `C`. No
finiteness is needed. -/
@[simp] theorem eulerChar_flipFaces : (C.flipFaces h h₂).eulerChar = C.eulerChar := by
  have hE : Nat.card (C.flipFaces h h₂).graph.GeomEdge = Nat.card C.graph.GeomEdge :=
    SerreGraph.card_addEdge_deleteEdge_geomEdge ..
  have hF : Nat.card (C.flipFaces h h₂).Face = Nat.card C.Face :=
    Nat.card_congr (C.splitFaceMergeFacesFaceEquiv h h₂)
  rw [eulerChar_def, eulerChar_def, hE, hF]

/-- Flipping the common side of two faces keeps the surface links. -/
theorem HasSurfaceLink.flipFaces {v : C.graph.V} (hv : C.HasSurfaceLink v) :
    (C.flipFaces h h₂).HasSurfaceLink v :=
  HasSurfaceLink.splitFace _ _ <|
    (hasSurfaceLink_rotateFaces_iff (C := C.mergeFaces h) _ v).2 (hv.mergeFaces h)

end PolygonalComplex

namespace SurfaceModel

variable (S : SurfaceModel.{u, v, w}) {g₁ g₂ : S.Face} (h : S.IsMergeable g₁ g₂)
  (h₂ : 1 < S.sides g₂)

/-- The surface model obtained by flipping the common side of two mergeable faces of a surface
model. It is reducible, so that its underlying complex is seen to be
`S.toPolygonalComplex.flipFaces h h₂`. -/
abbrev flipFaces : SurfaceModel.{u, v, w} :=
  ((S.mergeFaces h).rotateFaces fun g => g.elim 1 fun _ => 0).splitFace none
    ⟨S.sides g₁ - 1, PolygonalComplex.sides_sub_one_lt_mergeFacesSides h₂⟩

/-- The underlying complex of a flipped surface model is the flipped complex, so the lemmas on
`PolygonalComplex.flipFaces` apply to it by rewriting. This is not a `simp` lemma: both sides are
reducible composites of the same three moves, so `simp` closes the goal by reflexivity. -/
theorem toPolygonalComplex_flipFaces :
    (S.flipFaces h h₂).toPolygonalComplex = S.toPolygonalComplex.flipFaces h h₂ := (rfl)

end SurfaceModel

end TauCeti

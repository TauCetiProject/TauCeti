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
ends are one corner further along the polygon: the two faces become `x₁ ⋯ xₐ₋₁ y₀ e` and
`e⁻¹ y₁ ⋯ y_b₋₁ x₀`. For two triangles `x₀ x₁ d` and `d⁻¹ y₀ y₁` these are the triangles
`x₁ y₀ e` and `e⁻¹ y₁ x₀`: the flip exchanges the two diagonals of a quadrilateral, the
two-triangle diagonal flip of a triangulated surface.

The flip is built from the moves already available: merge the two faces
(`PolygonalComplex.mergeFaces`), move the starting point of the merged face forward by one side
(`PolygonalComplex.rotateFaces`), and split it again at the corner where `y₀` ends
(`PolygonalComplex.splitFace`). Each of the three steps keeps the vertices, the Euler
characteristic, orientability and the surface links, so the flip does too. The two new faces have
as many sides as `g₁` and `g₂` respectively, and the other faces are unchanged, so a complex all
of whose faces are triangles stays one.

A flip need not preserve `PolygonalComplex.IsTriangulated`: when the two vertices opposite `d` are
already joined by an edge, the new diagonal is parallel to it.

## Main definitions

* `TauCeti.PolygonalComplex.flipFaces`: the complex obtained by flipping the common side of two
  mergeable faces.
* `TauCeti.PolygonalComplex.flipFacesOriginFace`: the face of the original complex to which a face
  of the flipped complex corresponds.
* `TauCeti.SurfaceModel.flipFaces`: the same for surface models.

## Main results

* `TauCeti.PolygonalComplex.flipFacesOriginFace_bijective`,
  `TauCeti.PolygonalComplex.sides_flipFaces`: the faces of the flipped complex correspond
  bijectively to those of the original, with the same numbers of sides.
* `TauCeti.PolygonalComplex.sides_flipFaces_eq`: if every face has `n` sides, so does every face
  of the flipped complex.
* `TauCeti.PolygonalComplex.eulerChar_flipFaces`: the Euler characteristic is unchanged, with no
  finiteness assumption.
* `TauCeti.PolygonalComplex.isOrientable_flipFaces_iff`: orientability is unchanged.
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
flipping their common side `d`: the two faces are replaced by `x₁ ⋯ xₐ₋₁ y₀ e` (the face
`.inr true`) and `e⁻¹ y₁ ⋯ y_b₋₁ x₀` (the face `.inr false`), where `e` is a new edge. It is the
merged complex, with the starting point of the merged face moved forward by one side, split at
the corner where `y₀` ends. It is reducible, so that its one-skeleton and faces are seen to be
those of this composite. -/
abbrev flipFaces : PolygonalComplex.{u, v, w} :=
  ((C.mergeFaces h).rotateFaces fun g => g.elim 1 fun _ => 0).splitFace none
    ⟨C.sides g₁ - 1, by
      have := C.sides_pos g₁
      change C.sides g₁ - 1 < C.sides g₁ + C.sides g₂ - 2
      omega⟩

/-- The face of `C` to which a face of the flipped complex corresponds: `.inr true` to `g₁`,
`.inr false` to `g₂`, and every other face to itself. -/
def flipFacesOriginFace : (C.flipFaces h h₂).Face → C.Face
  | .inl ⟨some g, _⟩ => g.val
  | .inl ⟨none, hg⟩ => absurd rfl hg
  | .inr b => cond b g₁ g₂

@[simp] theorem flipFacesOriginFace_inl (g : {g : C.Face // g ≠ g₁ ∧ g ≠ g₂}) :
    flipFacesOriginFace h h₂ (.inl ⟨some g, Option.some_ne_none g⟩) = g.val :=
  (rfl)

@[simp] theorem flipFacesOriginFace_inr_true : flipFacesOriginFace h h₂ (.inr true) = g₁ :=
  (rfl)

@[simp] theorem flipFacesOriginFace_inr_false : flipFacesOriginFace h h₂ (.inr false) = g₂ :=
  (rfl)

/-- The faces of the flipped complex correspond bijectively to the faces of `C`. -/
theorem flipFacesOriginFace_bijective : Function.Bijective (flipFacesOriginFace h h₂) := by
  refine ⟨?_, fun g => ?_⟩
  · rintro (⟨_ | g, hg⟩ | _ | _) (⟨_ | g', hg'⟩ | _ | _) hgg'
    any_goals exact absurd rfl ‹_›
    · exact congrArg Sum.inl (Subtype.ext (congrArg some (Subtype.ext hgg')))
    · exact absurd hgg' g.property.2
    · exact absurd hgg' g.property.1
    · exact absurd hgg'.symm g'.property.2
    · rfl
    · exact absurd hgg'.symm h.ne
    · exact absurd hgg'.symm g'.property.1
    · exact absurd hgg' h.ne
    · rfl
  · by_cases hg₁ : g = g₁
    · exact ⟨.inr true, hg₁.symm⟩
    by_cases hg₂ : g = g₂
    · exact ⟨.inr false, hg₂.symm⟩
    exact ⟨.inl ⟨some ⟨g, hg₁, hg₂⟩, Option.some_ne_none _⟩, rfl⟩

/-- A face of the flipped complex has as many sides as the face of `C` it corresponds to: the
two new faces `x₁ ⋯ xₐ₋₁ y₀ e` and `e⁻¹ y₁ ⋯ y_b₋₁ x₀` have as many sides as `g₁` and `g₂`. -/
theorem sides_flipFaces (f : (C.flipFaces h h₂).Face) :
    (C.flipFaces h h₂).sides f = C.sides (flipFacesOriginFace h h₂ f) := by
  have := C.sides_pos g₁
  obtain ⟨_ | g, hg⟩ | _ | _ := f
  · exact absurd rfl hg
  · rfl
  · change C.sides g₁ + C.sides g₂ - 2 - (C.sides g₁ - 1) + 1 = C.sides g₂
    omega
  · exact Nat.sub_add_cancel this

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
  classical
  have hE : Nat.card (C.flipFaces h h₂).graph.GeomEdge = Nat.card C.graph.GeomEdge :=
    Nat.card_congr <| (SerreGraph.addEdgeGeomEdgeEquiv ..).trans <|
      ((C.graph.deleteEdgeGeomEdgeEquiv _).sumCongr (Equiv.refl Unit)).trans <|
        (Equiv.optionEquivSumPUnit _).symm.trans (Equiv.optionSubtypeNe _)
  have hF : Nat.card (C.flipFaces h h₂).Face = Nat.card C.Face :=
    Nat.card_congr (Equiv.ofBijective _ (flipFacesOriginFace_bijective h h₂))
  rw [eulerChar_def, eulerChar_def, hE, hF]

/-- Flipping the common side of two faces does not change orientability. -/
@[simp] theorem isOrientable_flipFaces_iff : (C.flipFaces h h₂).IsOrientable ↔ C.IsOrientable := by
  rw [isOrientable_splitFace_iff, isOrientable_rotateFaces_iff, isOrientable_mergeFaces_iff]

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
abbrev flipFaces : SurfaceModel.{u, v, w} where
  toPolygonalComplex := S.toPolygonalComplex.flipFaces h h₂
  connected := (S.connected.deleteEdge h.nonempty_path_tgt_src).addEdge _ _
  hasSurfaceLink v := (S.hasSurfaceLink v).flipFaces h h₂

/-- Flipping the common side of two faces of a surface model does not change its Euler
characteristic. -/
theorem eulerChar_flipFaces : (S.flipFaces h h₂).eulerChar = S.eulerChar :=
  S.toPolygonalComplex.eulerChar_flipFaces h h₂

/-- Flipping the common side of two faces of a surface model does not change its
orientability. -/
theorem isOrientable_flipFaces_iff : (S.flipFaces h h₂).IsOrientable ↔ S.IsOrientable :=
  S.toPolygonalComplex.isOrientable_flipFaces_iff h h₂

end SurfaceModel

end TauCeti

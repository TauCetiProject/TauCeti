/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Pro.Reindex
public import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Basic
public import Mathlib.CategoryTheory.Limits.Final.Type

/-!
# Points of pro-simplicial sets

A point of a pro-simplicial set is a morphism from the constant zero-simplex.
For a cofiltered presentation, such morphisms are equivalent to compatible families
of actual vertices, rather than a vertex at just one stage. Compatible families
give diagrams of pointed simplicial sets and objects of the native undercategory.
These supply the basepoints used for levelwise homotopy groups.

The equivalence is natural in level maps and in reindexing. In particular initial
reindexing preserves points, including the obstruction to having any point.

## References

* D. C. Isaksen, *A model structure on the category of pro-simplicial sets*,
  §§4–6 (pointed pro-spaces).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace TauCeti

universe u

/-- The ordinary pro-category of simplicial sets, on the Ind-opposite carrier. -/
abbrev ProSSet := Pro SSet.{u}

/-- Pointed pro-simplicial sets, with a point of the entire pro-object. -/
abbrev PointedProSSet := Under (Pro.const.obj (Δ[0] : SSet.{u}))

namespace ProSSet

variable {I J : Type u} [SmallCategory I] [IsCofiltered I]
  [SmallCategory J] [IsCofiltered J]

/-- Compatible actual vertices of a cofiltered simplicial diagram. -/
abbrev Vertices (F : I ⥤ SSet.{u}) := (F ⋙ SSet.evaluation.obj (op ⦋0⦌)).sections

/-- The compatible vertices determined by a point of a presented pro-simplicial set. -/
def verticesOfPoint (F : I ⥤ SSet.{u})
    (p : Pro.const.obj (Δ[0] : SSet.{u}) ⟶ Pro.mk F) : Vertices F where
  val i := SSet.yonedaEquiv (Pro.const.preimage (p ≫ Pro.π F i))
  property {i j} f := by
    have h : Pro.const.preimage (p ≫ Pro.π F i) ≫ F.map f =
        Pro.const.preimage (p ≫ Pro.π F j) := by
      apply Pro.const.map_injective
      simp
    exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv h)

/-- Construct a point of the pro-object from compatible actual vertices. -/
def pointOfVertices (F : I ⥤ SSet.{u}) (x : Vertices F) :
    Pro.const.obj (Δ[0] : SSet.{u}) ⟶ Pro.mk F :=
  Pro.lift
    { pt := Pro.const.obj (Δ[0] : SSet.{u})
      π :=
        { app i := Pro.const.map (SSet.yonedaEquiv.symm (x.val i))
          naturality i j f := by
            dsimp
            rw [Category.id_comp, ← Pro.const.map_comp, SSet.yonedaEquiv_symm_comp]
            exact congrArg (fun z ↦ Pro.const.map (SSet.yonedaEquiv.symm z)) (x.property f).symm } }

/-- The point constructed from a vertex family has the specified stage maps. -/
@[reassoc (attr := simp)]
theorem pointOfVertices_π (F : I ⥤ SSet.{u}) (x : Vertices F) (i : I) :
    pointOfVertices F x ≫ Pro.π F i =
      Pro.const.map (SSet.yonedaEquiv.symm (x.val i)) :=
  Pro.lift_π _ i

@[simp]
theorem verticesOfPoint_pointOfVertices (F : I ⥤ SSet.{u}) (x : Vertices F) :
    verticesOfPoint F (pointOfVertices F x) = x := by
  ext i
  simp only [verticesOfPoint, pointOfVertices_π, Functor.preimage_map, Equiv.apply_symm_apply]

@[simp]
theorem pointOfVertices_verticesOfPoint (F : I ⥤ SSet.{u})
    (p : Pro.const.obj (Δ[0] : SSet.{u}) ⟶ Pro.mk F) :
    pointOfVertices F (verticesOfPoint F p) = p := by
  apply Pro.hom_ext
  intro i
  simp [verticesOfPoint]

/-- A point of a presented pro-simplicial set is exactly a compatible family of vertices. -/
def pointEquivVertices (F : I ⥤ SSet.{u}) :
    (Pro.const.obj (Δ[0] : SSet.{u}) ⟶ Pro.mk F) ≃ Vertices F where
  toFun := verticesOfPoint F
  invFun := pointOfVertices F
  left_inv := pointOfVertices_verticesOfPoint F
  right_inv := verticesOfPoint_pointOfVertices F

/-- The forward point correspondence records the compatible stage vertices. -/
@[simp]
theorem pointEquivVertices_apply (F : I ⥤ SSet.{u})
    (p : Pro.const.obj (Δ[0] : SSet.{u}) ⟶ Pro.mk F) :
    pointEquivVertices F p = verticesOfPoint F p := (rfl)

/-- The inverse point correspondence constructs the point from its vertices. -/
@[simp]
theorem pointEquivVertices_symm_apply (F : I ⥤ SSet.{u}) (x : Vertices F) :
    (pointEquivVertices F).symm x = pointOfVertices F x := (rfl)

/-- On a constant presentation, a constant point gives its ordinary vertex at every stage. -/
@[simp]
theorem verticesOfPoint_const {X : SSet.{u}} (p : Δ[0] ⟶ X) (i : I) :
    (verticesOfPoint ((Functor.const I).obj X)
      (Pro.const.map p ≫ (Pro.mkConstIso X).inv)).val i = SSet.yonedaEquiv p := by
  simp [verticesOfPoint, Pro.π_const]

/-- Points are determined by their actual vertices at every stage. -/
@[ext]
theorem point_ext (F : I ⥤ SSet.{u})
    {p q : Pro.const.obj (Δ[0] : SSet.{u}) ⟶ Pro.mk F}
    (h : ∀ i, (verticesOfPoint F p).val i = (verticesOfPoint F q).val i) : p = q :=
  (pointEquivVertices F).injective (Subtype.ext (funext h))

/-- Level maps act on the vertices of a pro-point by their degree-zero components. -/
@[simp]
theorem verticesOfPoint_lim_map {F G : I ⥤ SSet.{u}} (a : F ⟶ G)
    (p : Pro.const.obj (Δ[0] : SSet.{u}) ⟶ Pro.mk F) (i : I) :
    (verticesOfPoint G (p ≫ Pro.lim.map a)).val i =
      (a.app i).app _ ((verticesOfPoint F p).val i) := by
  dsimp [verticesOfPoint]
  rw [← SSet.yonedaEquiv_comp]
  congr 1
  apply Pro.const.map_injective
  simp

/-- Reindexing a pro-point restricts its compatible vertex family. -/
@[simp]
theorem verticesOfPoint_reindex (H : J ⥤ I) (F : I ⥤ SSet.{u})
    (p : Pro.const.obj (Δ[0] : SSet.{u}) ⟶ Pro.mk F) :
    verticesOfPoint (H ⋙ F) (p ≫ Pro.reindex H F) =
      H.sectionsPrecomp (verticesOfPoint F p) := by
  ext j
  simp [verticesOfPoint]

/-- Compatible vertices turn an unpointed diagram into a diagram of pointed simplicial sets. -/
def pointedDiagram (F : I ⥤ SSet.{u}) (x : Vertices F) : I ⥤ PointedSSet.{u} where
  obj i := Under.mk (SSet.yonedaEquiv.symm (x.val i))
  map f := Under.homMk (F.map f) (by
    dsimp
    rw [SSet.yonedaEquiv_symm_comp]
    exact congrArg SSet.yonedaEquiv.symm (x.property f))

omit [IsCofiltered I] in
@[simp]
theorem pointedDiagram_comp_forget (F : I ⥤ SSet.{u}) (x : Vertices F) :
    pointedDiagram F x ⋙ Under.forget (Δ[0] : SSet.{u}) = F := (rfl)

/-- The pointed pro-simplicial set presented by a diagram and compatible vertices. -/
-- Expose the underlying pro-object so based maps can be typed without equality transports.
@[expose]
def mkPointed (F : I ⥤ SSet.{u}) (x : Vertices F) : PointedProSSet.{u} :=
  Under.mk (pointOfVertices F x)

/-- The underlying pro-object of the pointed presentation. -/
@[simp]
theorem mkPointed_right (F : I ⥤ SSet.{u}) (x : Vertices F) :
    (mkPointed F x).right = Pro.mk F := (rfl)

/-- The pointing of the pointed presentation is the point specified by its vertices. -/
@[simp]
theorem mkPointed_hom (F : I ⥤ SSet.{u}) (x : Vertices F) :
    (mkPointed F x).hom = pointOfVertices F x := (rfl)

/-- Restricting compatible vertices along an initial index functor gives an isomorphic
pointed pro-simplicial set. -/
def reindexPointedIso (H : J ⥤ I) [H.Initial] (F : I ⥤ SSet.{u}) (x : Vertices F) :
    mkPointed F x ≅ mkPointed (H ⋙ F) (H.sectionsPrecomp x) := by
  let e : Pro.mk F ≅ Pro.mk (H ⋙ F) := asIso (Pro.reindex H F)
  exact Under.isoMk e (by
    apply (pointEquivVertices (H ⋙ F)).injective
    simp only [pointEquivVertices, Equiv.coe_fn_mk, mkPointed, Under.mk_hom, e, asIso_hom,
      verticesOfPoint_reindex, verticesOfPoint_pointOfVertices])

/-- The pointed reindexing comparison has the ordinary reindexing map underneath. -/
@[simp]
theorem reindexPointedIso_hom_right (H : J ⥤ I) [H.Initial]
    (F : I ⥤ SSet.{u}) (x : Vertices F) :
    (reindexPointedIso H F x).hom.right = Pro.reindex H F := (rfl)

end ProSSet
end TauCeti

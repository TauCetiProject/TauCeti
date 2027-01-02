/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Pro.Under
public import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Basic

/-!
# Points of pro-simplicial sets

A point of a pro-simplicial set is a morphism from the constant zero-simplex.
For a cofiltered presentation, such morphisms are equivalent to compatible families
of actual vertices, rather than a vertex at just one stage. Compatible families
give diagrams of pointed simplicial sets and objects of the native undercategory.
These supply the basepoints used for levelwise homotopy groups.

The equivalence is natural in level maps and in reindexing. In particular initial
reindexing preserves points, including the obstruction to having any point.

Under the equivalence `TauCeti.Pro.underEquivalence Δ[0]` between pro-objects of pointed
simplicial sets and pointed pro-simplicial sets, the pointed pro-simplicial set presented by
compatible vertices corresponds to the pro-object presented by the diagram of pointed simplicial
sets they determine (`TauCeti.ProSSet.underEquivalenceInverseObjMkPointedIso`). Levelwise
invariants of pointed simplicial sets therefore prolong to pointed pro-simplicial sets, with the
expected values on such presentations.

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

section

variable {I : Type*} [Category* I]

/-- Compatible actual vertices of a simplicial diagram. -/
abbrev Vertices (F : I ⥤ SSet.{u}) := (F ⋙ SSet.evaluation.obj (op ⦋0⦌)).sections

/-- Transition maps carry a compatible vertex to the vertex at the target stage. -/
@[simp]
theorem Vertices.map_val {F : I ⥤ SSet.{u}} (x : Vertices F) {i j : I} (f : i ⟶ j) :
    (F.map f).app (op ⦋0⦌) (x.val i) = x.val j :=
  x.property f

end

variable {I J : Type u} [SmallCategory I] [IsCofiltered I]
  [SmallCategory J] [IsCofiltered J]

/-- The compatible vertices determined by a point of a presented pro-simplicial set. -/
def verticesOfPoint (F : I ⥤ SSet.{u})
    (p : Pro.const.obj (Δ[0] : SSet.{u}) ⟶ Pro.mk F) : Vertices F where
  val i := SSet.yonedaEquiv ((Pro.constHomEquiv Δ[0] F p).val i)
  property {i j} f := by
    -- Evaluation of the diagram at degree zero computes to the component of its level map.
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      (congrArg SSet.yonedaEquiv ((Pro.constHomEquiv Δ[0] F p).property f))

/-- The vertex of a pro-point at a stage is the Yoneda image of its stage map. -/
-- Keep this unfolding explicit so simp retains the vertex naturality rules.
theorem verticesOfPoint_val (F : I ⥤ SSet.{u})
    (p : Pro.const.obj (Δ[0] : SSet.{u}) ⟶ Pro.mk F) (i : I) :
    (verticesOfPoint F p).val i = SSet.yonedaEquiv ((Pro.constHomEquiv Δ[0] F p).val i) := (rfl)

/-- The vertices of a pro-point recover its stage projections. -/
@[simp]
theorem const_map_verticesOfPoint (F : I ⥤ SSet.{u})
    (p : Pro.const.obj (Δ[0] : SSet.{u}) ⟶ Pro.mk F) (i : I) :
    Pro.const.map (SSet.const ((verticesOfPoint F p).val i)) = p ≫ Pro.π F i := by
  rw [← SSet.yonedaEquiv_symm_zero]
  simp only [verticesOfPoint_val, Pro.constHomEquiv_apply_val, Equiv.symm_apply_apply,
    Functor.map_preimage]

/-- Construct a point of the pro-object from compatible actual vertices. -/
def pointOfVertices (F : I ⥤ SSet.{u}) (x : Vertices F) :
    Pro.const.obj (Δ[0] : SSet.{u}) ⟶ Pro.mk F :=
  (Pro.constHomEquiv Δ[0] F).symm
    ⟨fun i ↦ SSet.yonedaEquiv.symm (x.val i), fun _ ↦ by simp⟩

/-- The point constructed from a vertex family has the specified stage maps. -/
@[reassoc (attr := simp)]
theorem pointOfVertices_π (F : I ⥤ SSet.{u}) (x : Vertices F) (i : I) :
    pointOfVertices F x ≫ Pro.π F i =
      Pro.const.map (SSet.yonedaEquiv.symm (x.val i)) :=
  Pro.constHomEquiv_symm_π _ _ _ i

@[simp]
theorem verticesOfPoint_pointOfVertices (F : I ⥤ SSet.{u}) (x : Vertices F) :
    verticesOfPoint F (pointOfVertices F x) = x := by
  ext i
  simp only [verticesOfPoint_val, Pro.constHomEquiv_apply_val, pointOfVertices_π,
    Functor.preimage_map, Equiv.apply_symm_apply]

@[simp]
theorem pointOfVertices_verticesOfPoint (F : I ⥤ SSet.{u})
    (p : Pro.const.obj (Δ[0] : SSet.{u}) ⟶ Pro.mk F) :
    pointOfVertices F (verticesOfPoint F p) = p := by
  apply Pro.hom_ext
  intro i
  simp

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
  simp only [verticesOfPoint_val, Pro.constHomEquiv_const]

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
  simp only [verticesOfPoint_val, Pro.constHomEquiv_lim_map, SSet.yonedaEquiv_comp]

/-- Reindexing a pro-point restricts its compatible vertex family. -/
@[simp]
theorem verticesOfPoint_reindex (H : J ⥤ I) (F : I ⥤ SSet.{u})
    (p : Pro.const.obj (Δ[0] : SSet.{u}) ⟶ Pro.mk F) :
    verticesOfPoint (H ⋙ F) (p ≫ Pro.reindex H F) =
      H.sectionsPrecomp (verticesOfPoint F p) := by
  ext j
  exact congrArg (fun x ↦ SSet.yonedaEquiv (x.val j)) (Pro.constHomEquiv_reindex Δ[0] H F p)

/-- Level maps carry the point of a vertex family to the point of its image family. -/
@[simp]
theorem pointOfVertices_lim_map {F G : I ⥤ SSet.{u}} (a : F ⟶ G) (x : Vertices F) :
    pointOfVertices F x ≫ Pro.lim.map a =
      pointOfVertices G
        ((Functor.sectionsFunctor I).map
          (Functor.whiskerRight a (SSet.evaluation.obj (op ⦋0⦌))) x) := by
  apply point_ext
  intro i
  -- Normalize the sections functor's object types before using the vertex correspondence.
  dsimp only [Functor.sectionsFunctor]
  simp only [verticesOfPoint_lim_map, verticesOfPoint_pointOfVertices]
  rfl

/-- Reindexing carries the point of a vertex family to the point of its restriction. -/
@[simp]
theorem pointOfVertices_reindex (H : J ⥤ I) (F : I ⥤ SSet.{u}) (x : Vertices F) :
    pointOfVertices F x ≫ Pro.reindex H F =
      pointOfVertices (H ⋙ F) (H.sectionsPrecomp x) := by
  apply point_ext
  intro j
  simp only [verticesOfPoint_reindex, verticesOfPoint_pointOfVertices]

/-- Compatible vertices turn an unpointed diagram into a diagram of pointed simplicial sets. -/
-- Expose the levels so their pointing maps can be compared without equality transports.
@[expose]
def pointedDiagram (F : I ⥤ SSet.{u}) (x : Vertices F) : I ⥤ PointedSSet.{u} :=
  F.toUnder Δ[0] (fun i ↦ SSet.yonedaEquiv.symm (x.val i))
    (fun _ ↦ by simp)

omit [IsCofiltered I] in
/-- Forgetting the pointings recovers the original simplicial diagram. -/
@[simp]
theorem pointedDiagram_comp_forget (F : I ⥤ SSet.{u}) (x : Vertices F) :
    pointedDiagram F x ⋙ Under.forget Δ[0] = F :=
  Functor.toUnder_comp_forget ..

omit [IsCofiltered I] in
/-- The underlying simplicial set at a stage of the pointed diagram. -/
@[simp]
theorem pointedDiagram_obj_right (F : I ⥤ SSet.{u}) (x : Vertices F) (i : I) :
    ((pointedDiagram F x).obj i).right = F.obj i := (rfl)

omit [IsCofiltered I] in
/-- The pointing at a stage is the map corresponding to its chosen vertex. -/
@[simp]
theorem pointedDiagram_obj_hom (F : I ⥤ SSet.{u}) (x : Vertices F) (i : I) :
    ((pointedDiagram F x).obj i).hom = SSet.yonedaEquiv.symm (x.val i) := (rfl)

omit [IsCofiltered I] in
/-- The maps of the pointed diagram have the original level maps underneath. -/
@[simp]
theorem pointedDiagram_map_right (F : I ⥤ SSet.{u}) (x : Vertices F) {i j : I} (f : i ⟶ j) :
    ((pointedDiagram F x).map f).right = F.map f := (rfl)

omit [IsCofiltered I] in
/-- The degree-zero basepoint of each level is the specified compatible vertex. -/
@[simp]
theorem pointedDiagram_obj_point (F : I ⥤ SSet.{u}) (x : Vertices F) (i : I) :
    PointedSSet.point ((pointedDiagram F x).obj i) (op ⦋0⦌) = x.val i := by
  -- Identify the level as an undercategory object to use the public point computation.
  change PointedSSet.point (Under.mk (SSet.yonedaEquiv.symm (x.val i))) _ = _
  rw [PointedSSet.point_mk, SSet.yonedaEquiv_symm_zero]
  simp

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

/-- An existing point gives the pointed presentation associated to its compatible vertices. -/
@[simp]
theorem mkPointed_verticesOfPoint (F : I ⥤ SSet.{u})
    (p : Pro.const.obj (Δ[0] : SSet.{u}) ⟶ Pro.mk F) :
    mkPointed F (verticesOfPoint F p) = Under.mk p := by
  simp [mkPointed]

/-- The point given by the structure maps of the pointed diagram is the point specified by the
compatible vertices. -/
@[simp]
theorem pointOfUnder_pointedDiagram (F : I ⥤ SSet.{u}) (x : Vertices F) :
    Pro.pointOfUnder (pointedDiagram F x) = pointOfVertices F x :=
  -- `pointedDiagram F x ⋙ Under.forget Δ[0]` is `F`, and its structure maps are the vertices.
  Pro.hom_ext fun i ↦ (Pro.pointOfUnder_π _ i).trans (pointOfVertices_π F x i).symm

/-- The pointed pro-simplicial set presented by compatible vertices corresponds, under the
equivalence of pointed pro-simplicial sets with pro-objects of pointed simplicial sets, to the
pro-object presented by the pointed diagram. -/
def underEquivalenceInverseObjMkPointedIso (F : I ⥤ SSet.{u}) (x : Vertices F) :
    (Pro.underEquivalence Δ[0]).inverse.obj (mkPointed F x) ≅ Pro.mk (pointedDiagram F x) :=
  -- `Iso.refl (Pro.mk F)` is an isomorphism onto `Pro.mk (pointedDiagram F x ⋙ Under.forget Δ[0])`
  -- because `pointedDiagram_comp_forget` holds by unfolding (`Functor.toUnder_comp_forget`).
  (Pro.underEquivalence Δ[0]).inverse.mapIso
      (Under.isoMk (f := mkPointed F x) (g := Under.mk (Pro.pointOfUnder (pointedDiagram F x)))
        (Iso.refl (Pro.mk F))
        ((Category.comp_id _).trans (pointOfUnder_pointedDiagram F x).symm)) ≪≫
    Pro.underEquivalenceInverseObjMkIso (pointedDiagram F x)

/-- Read in pro-simplicial sets through the levelwise comparison, the image of
`underEquivalenceInverseObjMkPointedIso F x` is the underlying map of the counit of
`Pro.underEquivalence Δ[0]`: the identification of the underlying pro-simplicial sets is the
identity of `Pro.mk F`. -/
@[reassoc (attr := simp)]
theorem mapPro_map_underEquivalenceInverseObjMkPointedIso_hom_comp
    (F : I ⥤ SSet.{u}) (x : Vertices F) :
    (Under.forget Δ[0]).mapPro.map (underEquivalenceInverseObjMkPointedIso F x).hom ≫
        ((Under.forget Δ[0]).limCompMapProIso.hom.app (pointedDiagram F x) : _ ⟶ Pro.mk F) =
      ((Pro.underEquivalence Δ[0]).counit.app (mkPointed F x) :
        (Pro.toUnder Δ[0]).obj ((Pro.underEquivalence Δ[0]).inverse.obj _) ⟶ _).right := by
  -- Naturality of the counit, with its functor written as `Pro.toUnder Δ[0]`.
  have h {P Q R : PointedProSSet.{u}} (f : P ⟶ Q) (g : Q ⟶ R) :
      (Pro.toUnder Δ[0]).map ((Pro.underEquivalence Δ[0]).inverse.map f) ≫
        ((Pro.underEquivalence Δ[0]).counit.app Q :
          (Pro.toUnder Δ[0]).obj ((Pro.underEquivalence Δ[0]).inverse.obj Q) ⟶ Q) ≫ g =
        ((Pro.underEquivalence Δ[0]).counit.app P :
          (Pro.toUnder Δ[0]).obj ((Pro.underEquivalence Δ[0]).inverse.obj P) ⟶ P) ≫ f ≫ g :=
    (Pro.underEquivalence Δ[0]).counit_naturality_assoc f g
  rw [← Pro.toUnder_map_right, underEquivalenceInverseObjMkPointedIso, Iso.trans_hom,
    Functor.map_comp, Pro.toUnder_map_underEquivalenceInverseObjMkIso_hom, Functor.mapIso_hom]
  refine (congrArg (fun φ ↦ Under.Hom.right φ ≫ _) (h _ _)).trans ?_
  simp only [Under.comp_right, Pro.toUnderObjMkIso_inv_right]
  -- The underlying map of `Under.isoMk (Iso.refl (Pro.mk F)) _` is the identity, and the
  -- levelwise comparisons cancel. Its type is `Pro.mk F ⟶ Pro.mk (pointedDiagram F x ⋙ _)`
  -- only up to unfolding `pointedDiagram_comp_forget`, so `simp` and `rw` cannot match the
  -- composite and `erw` is needed.
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Category.comp_id]

/-- Restricting compatible vertices along an initial index functor gives an isomorphic
pointed pro-simplicial set. -/
def reindexPointedIso (H : J ⥤ I) [H.Initial] (F : I ⥤ SSet.{u}) (x : Vertices F) :
    mkPointed F x ≅ mkPointed (H ⋙ F) (H.sectionsPrecomp x) := by
  let e : Pro.mk F ≅ Pro.mk (H ⋙ F) := asIso (Pro.reindex H F)
  exact Under.isoMk e (pointOfVertices_reindex H F x)

/-- The pointed reindexing comparison has the ordinary reindexing map underneath. -/
@[simp]
theorem reindexPointedIso_hom_right (H : J ⥤ I) [H.Initial]
    (F : I ⥤ SSet.{u}) (x : Vertices F) :
    (reindexPointedIso H F x).hom.right = Pro.reindex H F := (rfl)

/-- The inverse pointed reindexing comparison has the inverse reindexing map underneath. -/
@[simp]
theorem reindexPointedIso_inv_right (H : J ⥤ I) [H.Initial]
    (F : I ⥤ SSet.{u}) (x : Vertices F) :
    (reindexPointedIso H F x).inv.right = inv (Pro.reindex H F) := (rfl)

end ProSSet
end TauCeti

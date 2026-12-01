/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Op
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Op

/-!
# The classifying space of the opposite category

The classifying space `B(Cᵒᵖ)` of the opposite of a category `C` is canonically homeomorphic to
`BC` (`TauCeti.CategoryTheory.classifyingSpace.opHomeomorph`). A string of composable arrows of
`Cᵒᵖ` is the reversed string of composable arrows of `C` (`CategoryTheory.nerve.opIso`), and the
homeomorphism sends the point of such a string with barycentric coordinates `w` to the point of
the reversed string with the reversed coordinates (`SSet.toTopOpIso`). No functor between `C` and
`Cᵒᵖ` is involved. The homeomorphism

* sends the vertex `[op X]` to the vertex `[X]` (`classifyingSpace.opHomeomorph_vertex`);
* sends the edge path of `f.op` to the edge path of `f` traversed backwards
  (`classifyingSpace.opHomeomorph_edge`, `classifyingSpace.opHomeomorph_symm_edge`);
* is natural in functors: it intertwines `B(F.op)` with `BF`
  (`classifyingSpace.opHomeomorph_classifyingSpaceMap_op`).

This lets statements about classifying spaces proved for one variance, such as the contractibility
of comma categories over an object, be transported to the dual variance.

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Math. 341 (1973), §1, formula (3),
  p. 91.
* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145 (2013), Chapter IV, p. IV.25.
-/

public section

open CategoryTheory Opposite Simplicial Convexity

universe v u

namespace TauCeti.CategoryTheory.classifyingSpace

variable (C : Type u) [Category.{v} C]

/-- The classifying space of the opposite `Cᵒᵖ` of a category is homeomorphic to the classifying
space of `C`: a point of the realized string of composable arrows `G` of `Cᵒᵖ` with barycentric
coordinates `w` corresponds to the point of the reversed string of arrows of `C` with the reversed
coordinates. -/
noncomputable def opHomeomorph : classifyingSpace Cᵒᵖ ≃ₜ classifyingSpace C :=
  TopCat.homeoOfIso (SSet.toTop.mapIso (nerve.opIso C) ≪≫ SSet.toTopOpIso (nerve C))

variable {C}

/-- The homeomorphism `B(Cᵒᵖ) ≃ₜ BC` sends the point of a string `G` of composable arrows of `Cᵒᵖ`
with barycentric coordinates `w` to the point of the reversed string of arrows of `C` with the
reversed coordinates. -/
lemma opHomeomorph_toTopObjMk {n : ℕ} (G : (nerve Cᵒᵖ) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    opHomeomorph C (SSet.toTopObjMk G w) =
      SSet.toTopObjMk ((nerve C).opObjEquiv ((nerve.opIso C).hom.app _ G)) (w.map Fin.rev) := by
  rw [opHomeomorph, TopCat.homeoOfIso_apply, Iso.trans_hom, Functor.mapIso_hom,
    ConcreteCategory.comp_apply, SSet.toTop_map_toTopObjMk, SSet.toTopOpIso_hom_toTopObjMk]

/-- The homeomorphism `B(Cᵒᵖ) ≃ₜ BC` sends the vertex `[op X]` to the vertex `[X]`. -/
@[simp]
lemma opHomeomorph_vertex (X : C) : opHomeomorph C (vertex (op X)) = vertex X := by
  rw [opHomeomorph, TopCat.homeoOfIso_apply, Iso.trans_hom, Functor.mapIso_hom,
    ConcreteCategory.comp_apply]
  refine (congrArg (SSet.toTopOpIso (nerve C)).hom (SSet.toTop_map_toTopPoint _ _)).trans ?_
  rw [nerve.opIso_hom_app_nerveEquiv_symm, SSet.toTopOpIso_hom_toTopPoint]
  exact congrArg SSet.toTopPoint ((nerve C).opObjEquiv.apply_symm_apply _)

/-- The inverse homeomorphism `BC ≃ₜ B(Cᵒᵖ)` sends the vertex `[X]` to the vertex `[op X]`. -/
@[simp]
lemma opHomeomorph_symm_vertex (X : C) : (opHomeomorph C).symm (vertex X) = vertex (op X) :=
  (opHomeomorph C).symm_apply_eq.2 (opHomeomorph_vertex X).symm

/-- The homeomorphism `B(Cᵒᵖ) ≃ₜ BC` sends the edge path of the opposite `f.op` of an arrow to the
edge path of `f` traversed backwards. -/
@[simp]
lemma opHomeomorph_edge {X Y : C} (f : X ⟶ Y) (t : unitInterval) :
    opHomeomorph C (edge f.op t) = (edge f).symm t := by
  simp only [edge_eq_toTopPath, _root_.Path.symm_apply, Function.comp_apply]
  -- Both edge paths are given by the points of `1`-simplices of nerves.
  refine (congrArg (opHomeomorph C) ((nerve.edgeMk f.op).toTopPath_apply t)).trans
    (Eq.trans ?_ ((nerve.edgeMk f).toTopPath_apply _).symm)
  rw [opHomeomorph_toTopObjMk, nerve.opIso_hom_app_edgeMk_edge,
    StdSimplex.map_fin_rev_homeomorphI_symm]

/-- The inverse homeomorphism `BC ≃ₜ B(Cᵒᵖ)` sends the edge path of an arrow `f` to the edge path
of its opposite `f.op` traversed backwards. -/
@[simp]
lemma opHomeomorph_symm_edge {X Y : C} (f : X ⟶ Y) (t : unitInterval) :
    (opHomeomorph C).symm (edge f t) = (edge f.op).symm t := by
  rw [Homeomorph.symm_apply_eq, _root_.Path.symm_apply, Function.comp_apply, opHomeomorph_edge,
    _root_.Path.symm_apply, Function.comp_apply, unitInterval.symm_symm]

variable {D : Type u} [Category.{v} D]

/-- The homeomorphisms `B(Cᵒᵖ) ≃ₜ BC` are natural in functors: they intertwine the classifying
space of the opposite `F.op` of a functor with the classifying space of `F`. -/
lemma opHomeomorph_classifyingSpaceMap_op (F : C ⥤ D) (p : classifyingSpace Cᵒᵖ) :
    opHomeomorph D (F.op.classifyingSpaceMap p) = F.classifyingSpaceMap (opHomeomorph C p) := by
  simp only [opHomeomorph, TopCat.homeoOfIso_apply, Iso.trans_hom, Functor.mapIso_hom,
    ← ConcreteCategory.comp_apply, Category.assoc, ← SSet.toTopOpIso_hom_naturality,
    ← SSet.toTop.map_comp_assoc, nerve.opIso_hom_naturality]

end TauCeti.CategoryTheory.classifyingSpace

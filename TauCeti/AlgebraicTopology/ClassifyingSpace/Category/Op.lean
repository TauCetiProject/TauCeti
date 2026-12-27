/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Homotopy
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Op
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Op
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Prod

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
  (`classifyingSpace.opHomeomorph_classifyingSpaceMap_op`), so `B(F.op)` is a weak homotopy
  equivalence exactly when `BF` is
  (`CategoryTheory.Functor.isWeakHomotopyEquivalence_classifyingSpaceMap_op_iff`);
* reverses the homotopy induced by a natural transformation
  (`classifyingSpace.opHomeomorph_classifyingSpaceHomotopy_op`).

This lets statements about classifying spaces proved for one variance, such as the contractibility
of comma categories over an object, be transported to the dual variance.

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Math. 341 (1973), §1, formula (3),
  p. 91.
* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145 (2013), Chapter IV, p. IV.25.
-/

public section

open CategoryTheory Opposite Simplicial Convexity unitInterval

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

/-- The homeomorphism `B(Cᵒᵖ) ≃ₜ BC` is the realization of `nerve.opIso C` followed by the
homeomorphism `SSet.toTopOpIso (nerve C)`. -/
lemma opHomeomorph_apply (p : classifyingSpace Cᵒᵖ) :
    opHomeomorph C p = (SSet.toTopOpIso (nerve C)).hom (SSet.toTop.map (nerve.opIso C).hom p) := by
  rw [opHomeomorph, TopCat.homeoOfIso_apply, Iso.trans_hom, Functor.mapIso_hom,
    ConcreteCategory.comp_apply]

/-- The realization of `nerve.opIso C` carries the edge path of the opposite `f.op` of an arrow to
the path of the opposite edge of `nerve.edgeMk f`. -/
lemma toTop_map_opIso_hom_edge {X Y : C} (f : X ⟶ Y) (t : unitInterval) :
    SSet.toTop.map (nerve.opIso C).hom (edge f.op t) =
      (SSet.Edge.opEquiv (nerve.edgeMk f)).toTopPath t := by
  rw [edge_eq_toTopPath]
  -- `rw` cannot unfold the edge path here: its endpoints are typed as composable arrows, so the
  -- motive is not type correct.
  refine (congrArg _ ((nerve.edgeMk f.op).toTopPath_apply t)).trans ?_
  rw [SSet.toTop_map_toTopObjMk, SSet.Edge.toTopPath_apply]
  exact congrArg (SSet.toTopObjMk · _)
    (((nerve C).opObjEquiv.eq_symm_apply.2 (nerve.opIso_hom_app_edgeMk_edge C f)).trans
      (SSet.Edge.opEquiv_edge _).symm)

/-- The homeomorphism `B(Cᵒᵖ) ≃ₜ BC` sends the point of a string `G` of composable arrows of `Cᵒᵖ`
with barycentric coordinates `w` to the point of the reversed string of arrows of `C` with the
reversed coordinates. -/
@[simp]
lemma opHomeomorph_toTopObjMk {n : ℕ} (G : (nerve Cᵒᵖ) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    opHomeomorph C (SSet.toTopObjMk G w) =
      SSet.toTopObjMk ((nerve C).opObjEquiv ((nerve.opIso C).hom.app _ G)) (w.map Fin.rev) := by
  rw [opHomeomorph_apply, SSet.toTop_map_toTopObjMk, SSet.toTopOpIso_hom_toTopObjMk]

/-- The inverse homeomorphism `BC ≃ₜ B(Cᵒᵖ)` sends the point of a string `G` of composable arrows
of `C` with barycentric coordinates `w` to the point of the reversed string of arrows of `Cᵒᵖ`
with the reversed coordinates. -/
@[simp]
lemma opHomeomorph_symm_toTopObjMk {n : ℕ} (G : (nerve C) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    (opHomeomorph C).symm (SSet.toTopObjMk G w) =
      SSet.toTopObjMk ((nerve.opIso C).inv.app _ ((nerve C).opObjEquiv.symm G))
        (w.map Fin.rev) := by
  rw [Homeomorph.symm_apply_eq, opHomeomorph_toTopObjMk, Iso.inv_hom_id_app_apply,
    Equiv.apply_symm_apply, StdSimplex.map_finRev_map_finRev]

/-- The homeomorphism `B(Cᵒᵖ) ≃ₜ BC` sends the vertex `[op X]` to the vertex `[X]`. -/
@[simp]
lemma opHomeomorph_vertex (X : C) : opHomeomorph C (vertex (op X)) = vertex X := by
  rw [opHomeomorph_apply]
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
  rw [opHomeomorph_apply, toTop_map_opIso_hom_edge, edge_eq_toTopPath]
  exact SSet.toTopOpIso_hom_opEquiv_toTopPath _ (nerve.edgeMk f) t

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
  simp only [opHomeomorph_apply, ← ConcreteCategory.comp_apply, Category.assoc,
    ← SSet.toTopOpIso_hom_naturality, ← SSet.toTop.map_comp_assoc, nerve.opIso_hom_naturality]

/-- The opposite of a functor `F` induces a weak homotopy equivalence of classifying spaces if and
only if `F` does. -/
lemma _root_.CategoryTheory.Functor.isWeakHomotopyEquivalence_classifyingSpaceMap_op_iff
    (F : C ⥤ D) : F.op.classifyingSpaceMap.hom.IsWeakHomotopyEquivalence ↔
      F.classifyingSpaceMap.hom.IsWeakHomotopyEquivalence := by
  rw [← (opHomeomorph D).isWeakHomotopyEquivalence.postcomp_iff,
    ← (opHomeomorph C).isWeakHomotopyEquivalence.precomp_iff]
  exact iff_of_eq (congrArg _ (ContinuousMap.ext (opHomeomorph_classifyingSpaceMap_op F)))

section Slide

variable (C) {W : Type u} [Category.{v} W] {w w' : W}

/-- An arrow `h : w ⟶ w'` of `W` gives a transformation between the inclusions of `C` in `W × C` as
the slices at `w` and at `w'`. -/
private def slideTransformation (h : w ⟶ w') : Prod.sectR w C ⟶ Prod.sectR w' C where
  app c := (h, 𝟙 c)

/-- Every transformation between functors out of `C` is obtained from the transformation given by an
arrow of a category `W`, by a functor out of `W × C`. We take for `W` the ordered category `0 < 1`,
lifted to the universes of `C`. -/
private lemma exists_eq_whiskerRight_slide {F G : C ⥤ D} (η : F ⟶ G) :
    ∃ (W : Type u) (_ : Category.{v} W) (w w' : W) (h : w ⟶ w') (H : W × C ⥤ D)
      (hF : Prod.sectR w C ⋙ H = F) (hG : Prod.sectR w' C ⋙ H = G),
      η = eqToHom hF.symm ≫ Functor.whiskerRight (slideTransformation C h) H ≫ eqToHom hG := by
  let _ : Category (ULift.{u} (Fin 2)) := uliftCategory (Fin 2)
  let R : ULiftHom.{v} (ULift.{u} (Fin 2)) ⥤ Fin 2 := ULiftHom.down ⋙ ULift.downFunctor
  let H : ULiftHom.{v} (ULift.{u} (Fin 2)) × C ⥤ D :=
    Functor.uncurry.obj (R ⋙ ComposableArrows.mk₁ η)
  let w (i : Fin 2) : ULiftHom.{v} (ULift.{u} (Fin 2)) := ULiftHom.objUp ⟨i⟩
  let h : w 0 ⟶ w 1 := ULiftHom.up.map (ULift.upFunctor.map (homOfLE (by simp)))
  -- `H` sends `(w 0, X)` to `F.obj X` and `(w 1, X)` to `G.obj X` by definition, and is given on
  -- morphisms by the components of `𝟙 F`, `η` and `𝟙 G`.
  have hF : Prod.sectR (w 0) C ⋙ H = F :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ by
      change (𝟙 F : F ⟶ F).app X ≫ F.map f = 𝟙 _ ≫ F.map f ≫ 𝟙 _
      simp
  have hG : Prod.sectR (w 1) C ⋙ H = G :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ by
      change (𝟙 G : G ⟶ G).app X ≫ G.map f = 𝟙 _ ≫ G.map f ≫ 𝟙 _
      simp
  refine ⟨_, inferInstance, w 0, w 1, h, H, hF, hG, ?_⟩
  ext c
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
  change _ = 𝟙 _ ≫ (η.app c ≫ G.map (𝟙 c)) ≫ 𝟙 _
  simp

/-- The homotopy of the transformation given by an arrow of `W` is reversed by passing to opposite
categories. Points of `B(W × C)` are determined by their projections to `BW`, where the homotopy
traces the edge path of the arrow, and to `BC`, where it is constant. -/
private lemma opHomeomorph_slide (h : w ⟶ w') (t : I) (p : classifyingSpace Cᵒᵖ) :
    opHomeomorph (W × C) ((NatTrans.op (slideTransformation C h)).classifyingSpaceHomotopy (t, p)) =
      (slideTransformation C h).classifyingSpaceHomotopy (σ t, opHomeomorph C p) := by
  apply (prodMap_bijective (C := W) (D := C)).injective
  simp only [prodMap_apply, mapOfFunctor_eq_classifyingSpaceMap]
  refine Prod.ext_iff.2 ⟨?_, ?_⟩
  · -- The first components of the transformation are `h`, and the second ones are identities.
    have hfst : Functor.whiskerRight (slideTransformation C h) (CategoryTheory.Prod.fst W C) =
        (Functor.const C).map h := rfl
    refine (opHomeomorph_classifyingSpaceMap_op _ _).symm.trans ?_
    rw [← NatTrans.classifyingSpaceHomotopy_whiskerRight_apply,
      ← NatTrans.classifyingSpaceHomotopy_whiskerRight_apply, hfst]
    refine (congrArg _ (NatTrans.classifyingSpaceHomotopy_const_map_apply h.op t p)).trans ?_
    refine (opHomeomorph_edge h t).trans ?_
    exact (NatTrans.classifyingSpaceHomotopy_const_map_apply h (σ t) (opHomeomorph C p)).symm
  · have hsnd : Functor.whiskerRight (slideTransformation C h) (CategoryTheory.Prod.snd W C) =
        𝟙 (𝟭 C) := rfl
    have hsnd' : Functor.whiskerRight (NatTrans.op (slideTransformation C h))
        (CategoryTheory.Prod.snd W C).op = 𝟙 (𝟭 Cᵒᵖ) := rfl
    refine (opHomeomorph_classifyingSpaceMap_op _ _).symm.trans ?_
    refine .trans ?_ (NatTrans.classifyingSpaceHomotopy_whiskerRight_apply _ _ _ _)
    rw [← NatTrans.classifyingSpaceHomotopy_whiskerRight_apply, hsnd, hsnd']
    refine (congrArg (opHomeomorph C) (DFunLike.congr_fun
      (NatTrans.classifyingSpaceHomotopy_id (𝟭 Cᵒᵖ)) (t, p))).trans <| .trans ?_
      (DFunLike.congr_fun (NatTrans.classifyingSpaceHomotopy_id (𝟭 C)) (σ t, _)).symm
    simp

end Slide

/-- The homeomorphisms `B(Cᵒᵖ) ≃ₜ BC` carry the homotopy induced by the opposite `NatTrans.op η` of
a natural transformation to the homotopy induced by `η`, traversed backwards. -/
lemma opHomeomorph_classifyingSpaceHomotopy_op {F G : C ⥤ D} (η : F ⟶ G) (t : I)
    (p : classifyingSpace Cᵒᵖ) :
    opHomeomorph D ((NatTrans.op η).classifyingSpaceHomotopy (t, p)) =
      η.classifyingSpaceHomotopy (σ t, opHomeomorph C p) := by
  obtain ⟨W, _, w, w', h, H, rfl, rfl, rfl⟩ := exists_eq_whiskerRight_slide C η
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [NatTrans.classifyingSpaceHomotopy_whiskerRight_apply, ← opHomeomorph_slide,
    ← opHomeomorph_classifyingSpaceMap_op, ← NatTrans.classifyingSpaceHomotopy_whiskerRight_apply]
  -- Whiskering commutes with passing to opposites, by definition.
  rfl

end TauCeti.CategoryTheory.classifyingSpace

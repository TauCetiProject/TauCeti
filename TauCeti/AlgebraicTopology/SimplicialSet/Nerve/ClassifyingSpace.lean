/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Skeletal
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Basic
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Homotopy
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Properties
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Homotopy
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Op
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.PiZero
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Prism
import TauCeti.CategoryTheory.EqToHom

/-!
# Classifying spaces of categories: opposites, path components, and cross-universe homotopies

Building on `TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Basic`,
`TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Homotopy`, and
`TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Properties`, this file develops further
properties and homotopical functoriality for classifying spaces:

* actions on vertices, edges, and `1`-simplices (`classifyingSpace.toTopObjMk_single`,
  `classifyingSpace.map_edge_apply`, `classifyingSpace.mapOfFunctor_edge`);
* structural homeomorphism for opposite categories (`classifyingSpace.opIso`,
  `classifyingSpace.opHomeomorph`);
* identification of path components with categorical connected components
  (`classifyingSpace.zerothHomotopyEquivConnectedComponents`,
  `classifyingSpace.pathConnectedSpace_iff`);
* whiskering of classifying-space homotopies (`NatTrans.whiskerLeft_classifyingSpaceHomotopy_apply`,
  `NatTrans.whiskerRight_classifyingSpaceHomotopy_apply`,
  `NatTrans.whiskerLeft_mapOfFunctorHomotopy_apply`,
  `NatTrans.whiskerRight_mapOfFunctorHomotopy_apply`) and homotopy equivalences for skeletons and
  small models (`classifyingSpace.skeletonHomotopyEquiv`,
  `classifyingSpace.smallModelHomotopyEquiv`).

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Math. 341, Springer, 1973, §1.
* C. A. Weibel, *An Introduction to Algebraic K-Theory*, AMS, 2013, Chapter IV, §§3.1–3.3.
-/

public section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite Simplicial Convexity
open TauCeti.CategoryTheory

universe w v u v₁ u₁ v₂ u₂ v₃ u₃

namespace TauCeti.CategoryTheory.classifyingSpace

section VerticesAndEdges

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]

lemma toTopObjMk_single {n : ℕ} (σ : (nerve C) _⦋n⦌) (i : Fin (n + 1)) :
    SSet.toTopObjMk (X := nerve C) σ (StdSimplex.single i) = vertex (σ.obj i) := by
  rw [SSet.toTopObjMk_single]
  exact congrArg (SSet.toTopPoint (X := nerve C)) (ComposableArrows.ext₀ rfl)

@[simp] lemma map_edge_apply (F : C ⥤ D) {x y : C} (f : x ⟶ y) (t : unitInterval) :
    F.classifyingSpaceMap (edge f t) = edge (F.map f) t := by
  rw [edge_apply, Functor.classifyingSpaceMap_toTopObjMk, nerve.nerveMap_app_objEquiv_symm,
    Functor.mapComposableArrows_obj_mk₁, edge_apply]

@[simp] lemma mapOfFunctor_edge_apply {C₁ : Type u₁} [Category.{v₁} C₁]
    {D₁ : Type u₂} [Category.{v₂} D₁] (F : C₁ ⥤ D₁) {x y : C₁} (f : x ⟶ y) (t : unitInterval) :
    mapOfFunctor F (edge f t) = edge (F.map f) t := by
  rw [edge_apply, mapOfFunctor_toTopObjMk, Equiv.apply_symm_apply,
    Functor.mapComposableArrows_obj_mk₁, edge_apply]

lemma mapOfFunctor_edge {C₁ : Type u₁} [Category.{v₁} C₁] {D₁ : Type u₂} [Category.{v₂} D₁]
    (F : C₁ ⥤ D₁) {x y : C₁} (f : x ⟶ y) :
    (edge f).map (mapOfFunctor F).continuous =
      (edge (F.map f)).cast (mapOfFunctor_vertex F x) (mapOfFunctor_vertex F y) :=
  _root_.Path.ext (funext (mapOfFunctor_edge_apply F f))

end VerticesAndEdges

/-! ### Opposite categories -/

section Opposite

variable (C : Type u) [Category.{v} C]

/-- Isomorphism `classifyingSpace Cᵒᵖ ≅ classifyingSpace C` from `nerve.opIso` and
`SSet.opFunctorCompToTopIso`. -/
noncomputable def opIso : classifyingSpace Cᵒᵖ ≅ classifyingSpace C :=
  SSet.toTop.mapIso (nerve.opIso C) ≪≫ SSet.opFunctorCompToTopIso.app (nerve C)

/-- Homeomorphism `classifyingSpace Cᵒᵖ ≃ₜ classifyingSpace C` reversing barycentric coordinates. -/
noncomputable def opHomeomorph : classifyingSpace Cᵒᵖ ≃ₜ classifyingSpace C :=
  TopCat.homeoOfIso (opIso C)

lemma homeoOfIso_opIso : TopCat.homeoOfIso (opIso C) = opHomeomorph C := (rfl)

lemma opIso_hom_naturality {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D) :
    F.op.classifyingSpaceMap ≫ (opIso D).hom = (opIso C).hom ≫ F.classifyingSpaceMap := by
  simp only [opIso, Iso.trans_hom, Functor.mapIso_hom, ← CategoryTheory.Functor.map_comp_assoc,
    nerve.opIso_hom_naturality]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc, Iso.app_hom]
  exact congrArg (SSet.toTop.map (nerve.opIso C).hom ≫ ·)
    (SSet.opFunctorCompToTopIso.hom.naturality (nerveMap F))

@[simp] lemma opHomeomorph_toTopObjMk {n : ℕ} (σ : (nerve Cᵒᵖ) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    opHomeomorph C (SSet.toTopObjMk (X := nerve Cᵒᵖ) σ w) = SSet.toTopObjMk (X := nerve C)
      ((nerve C).opObjEquiv ((nerve.opIso C).hom.app (op ⦋n⦌) σ)) (StdSimplex.map Fin.rev w) :=
  (congrArg (SSet.opFunctorCompToTopIso.hom.app (nerve C))
    (SSet.toTop_map_toTopObjMk (nerve.opIso C).hom σ w)).trans
    (SSet.opFunctorCompToTopIso_hom_app_toTopObjMk (nerve C) _ w)

@[simp] lemma opHomeomorph_symm_toTopObjMk {n : ℕ} (σ : (nerve C) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    (opHomeomorph C).symm (SSet.toTopObjMk (X := nerve C) σ w) = SSet.toTopObjMk (X := nerve Cᵒᵖ)
      ((nerve.opIso C).inv.app (op ⦋n⦌) ((nerve C).opObjEquiv.symm σ)) (StdSimplex.map Fin.rev w) :=
  (congrArg (SSet.toTop.map (nerve.opIso C).inv)
    (SSet.opFunctorCompToTopIso_inv_app_toTopObjMk (nerve C) σ w)).trans
    (SSet.toTop_map_toTopObjMk (nerve.opIso C).inv _ _)

@[simp] lemma opHomeomorph_vertex (x : Cᵒᵖ) : opHomeomorph C (vertex x) = vertex x.unop := by
  rw [vertex_eq_toTopObjMk x default, opHomeomorph_toTopObjMk C _ default]
  have h : (nerve C).opObjEquiv ((nerve.opIso C).hom.app (op ⦋0⦌)
      (nerve.objEquiv.symm (nerveEquiv.symm x))) =
      nerve.objEquiv.symm (nerveEquiv.symm x.unop) := by
    rw [nerve.objEquiv_symm_eq, nerve.objEquiv_symm_eq, nerve.opIso_hom_app_nerveEquiv_symm]
    exact Equiv.apply_symm_apply (SSet.opObjEquiv (X := nerve C) (n := op ⦋0⦌)) _
  rw [h, ← vertex_eq_toTopObjMk]

@[simp] lemma opHomeomorph_symm_vertex (x : C) : (opHomeomorph C).symm (vertex x) = vertex (op x) :=
  (opHomeomorph C).injective (by simp)

lemma opHomeomorph_edge {x y : C} (f : x ⟶ y) :
    (edge f.op).map (opHomeomorph C).continuous =
      (edge f).symm.cast (opHomeomorph_vertex C (op y)) (opHomeomorph_vertex C (op x)) := by
  ext t
  have h₁ : SSet.toTop.map (nerve.opIso C).hom (edge f.op t) =
      (SSet.Edge.opEquiv (nerve.edgeMk f)).toTopPath t := by
    have hm := congrArg (fun p : _root_.Path _ _ ↦ p t)
      (SSet.Edge.map_toTopPath (nerve.edgeMk f.op) (nerve.opIso C).hom)
    rw [_root_.Path.map_coe, Function.comp_apply, _root_.Path.cast_coe,
      ← edge_eq_toTopPath] at hm
    exact hm.trans (SSet.Edge.toTopPath_apply_eq_of_edge_eq
      ((SSet.Edge.map_edge _ _).trans
        ((nerve.opIso_hom_app_mk₁ C f).trans (SSet.Edge.opEquiv_edge (nerve.edgeMk f)).symm)) t)
  simp only [_root_.Path.map_coe, Function.comp_apply, _root_.Path.cast_coe]
  rw [opHomeomorph, TopCat.homeoOfIso_apply, opIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.app_hom, ConcreteCategory.comp_apply, ← SSet.toTopOpHomeomorph_apply, h₁]
  exact (SSet.Edge.toTopOpHomeomorph_toTopPath_apply (nerve.edgeMk f) t).trans
    (by rw [edge_eq_toTopPath])

@[simp] lemma opHomeomorph_edge_apply {x y : C} (f : x ⟶ y) (t : unitInterval) :
    opHomeomorph C (edge f.op t) = (edge f).symm t :=
  congrArg (fun p : _root_.Path _ _ ↦ p t) (opHomeomorph_edge C f)

lemma opHomeomorph_naturality_apply {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) (z : classifyingSpace Cᵒᵖ) :
    opHomeomorph D (F.op.classifyingSpaceMap z) = F.classifyingSpaceMap (opHomeomorph C z) :=
  ConcreteCategory.congr_hom (opIso_hom_naturality F) z

lemma opHomeomorph_mapOfFunctor_apply {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) (z : classifyingSpace Cᵒᵖ) :
    opHomeomorph D (mapOfFunctor F.op z) = mapOfFunctor F (opHomeomorph C z) := by
  obtain ⟨n, σ, w, rfl⟩ := SSet.exists_toTopObjMk (X := nerve Cᵒᵖ) z
  rw [mapOfFunctor_toTopObjMk, opHomeomorph_toTopObjMk D _ w,
    opHomeomorph_toTopObjMk C σ w, mapOfFunctor_toTopObjMk F]
  refine congrArg (SSet.toTopObjMk (X := nerve D) · _) (nerve.objEquiv.injective ?_)
  rw [Equiv.apply_symm_apply]
  refine CategoryTheory.Functor.hext (fun i ↦ ?_) fun i j g ↦ ?_
  · rw [nerve.objEquiv_obj, nerve.opIso_hom_app_obj, nerve.objEquiv_symm_obj,
      Functor.mapComposableArrows_obj_obj, nerve.objEquiv_obj, Functor.mapComposableArrows_obj_obj,
      nerve.objEquiv_obj, nerve.opIso_hom_app_obj]
    rfl
  · obtain ⟨h, rfl⟩ : ∃ h : i ≤ j, g = homOfLE h := ⟨leOfHom g, Subsingleton.elim _ _⟩
    let h' := homOfLE (Fin.rev_le_rev.2 h)
    have hL₁ : HEq ((nerve.objEquiv ((nerve D).opObjEquiv ((nerve.opIso D).hom.app (op ⦋n⦌)
        (nerve.objEquiv.symm ((F.op.mapComposableArrows n).obj (nerve.objEquiv σ)))))).map
        (homOfLE h))
        (F.map (σ.map h').unop) := by
      refine (ComposableArrows.map_heq (homOfLE h) (nerve.objEquiv_eq _)).trans ?_
      rw [nerve.opIso_hom_app_map D _ h]
      refine ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans ?_
      refine (TauCeti.unop_map_heq (nerve.objEquiv_symm_obj _ _) (nerve.objEquiv_symm_obj _ _)
        (ComposableArrows.map_heq h' (nerve.objEquiv_symm_eq _))).trans ?_
      rw [Functor.mapComposableArrows_obj_map F.op]
      exact Functor.map_heq F (congrArg unop (nerve.objEquiv_obj σ i.rev))
        (congrArg unop (nerve.objEquiv_obj σ j.rev))
        (TauCeti.unop_map_heq (nerve.objEquiv_obj σ j.rev) (nerve.objEquiv_obj σ i.rev)
          (ComposableArrows.map_heq h' (nerve.objEquiv_eq σ)))
    have hR₁ : HEq (((F.mapComposableArrows n).obj
        (nerve.objEquiv ((nerve C).opObjEquiv ((nerve.opIso C).hom.app (op ⦋n⦌) σ)))).map
        (homOfLE h))
        (F.map (σ.map h').unop) := by
      rw [Functor.mapComposableArrows_obj_map F]
      refine Functor.map_heq F
        ((nerve.objEquiv_obj _ i).trans (nerve.opIso_hom_app_obj C σ i))
        ((nerve.objEquiv_obj _ j).trans (nerve.opIso_hom_app_obj C σ j)) ?_
      refine (ComposableArrows.map_heq (homOfLE h) (nerve.objEquiv_eq _)).trans ?_
      rw [nerve.opIso_hom_app_map C σ h]
      exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
    exact hL₁.trans hR₁.symm

end Opposite

/-! ### Path components and categorical connected components -/

section PathComponents

variable (C : Type u) [Category.{v} C]

/-- The path components `ZerothHomotopy (classifyingSpace C)` correspond canonically to
`CategoryTheory.ConnectedComponents C`. -/
noncomputable def zerothHomotopyEquivConnectedComponents :
    ZerothHomotopy (classifyingSpace C) ≃ CategoryTheory.ConnectedComponents C :=
  (SSet.π₀EquivZerothHomotopy (nerve C)).symm.trans (nerve.π₀EquivConnectedComponents C)

@[simp] lemma zerothHomotopyEquivConnectedComponents_mk_vertex (c : C) :
    zerothHomotopyEquivConnectedComponents C (ZerothHomotopy.mk (vertex c)) =
      CategoryTheory.ConnectedComponents.mk c := by
  rw [← SSet.π₀EquivZerothHomotopy_mk (X := nerve C) (nerveEquiv.symm c)]
  simp [zerothHomotopyEquivConnectedComponents]

@[simp] lemma zerothHomotopyEquivConnectedComponents_symm_mk (c : C) :
    (zerothHomotopyEquivConnectedComponents C).symm (CategoryTheory.ConnectedComponents.mk c) =
      ZerothHomotopy.mk (vertex c) :=
  (zerothHomotopyEquivConnectedComponents C).injective (by simp)

/-- `classifyingSpace C` is path-connected if and only if `C` is a connected category. -/
theorem pathConnectedSpace_iff :
    PathConnectedSpace (classifyingSpace C) ↔ CategoryTheory.IsConnected C :=
  (SSet.pathConnectedSpace_toTop_iff (nerve C)).trans (nerve.isConnected_iff C)

instance [CategoryTheory.IsConnected C] : PathConnectedSpace (classifyingSpace C) :=
  (pathConnectedSpace_iff C).2 ‹_›

end PathComponents

@[simp] lemma zerothHomotopyEquivConnectedComponents_mk_mapOfFunctor
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D)
    (z : classifyingSpace C) :
    zerothHomotopyEquivConnectedComponents D (ZerothHomotopy.mk (mapOfFunctor F z)) =
      F.mapConnectedComponents
        (zerothHomotopyEquivConnectedComponents C (ZerothHomotopy.mk z)) := by
  obtain ⟨c, hc⟩ := exists_joined_vertex z
  rw [(ZerothHomotopy.sound hc.somePath).symm,
    (ZerothHomotopy.sound (hc.somePath.map (mapOfFunctor F).continuous)).symm]
  simp

@[simp] lemma zerothHomotopyEquivConnectedComponents_mk_classifyingSpaceMap {C D : Type u}
    [Category.{v} C] [Category.{v} D] (F : C ⥤ D) (z : classifyingSpace C) :
    zerothHomotopyEquivConnectedComponents D (ZerothHomotopy.mk (F.classifyingSpaceMap z)) =
      F.mapConnectedComponents
        (zerothHomotopyEquivConnectedComponents C (ZerothHomotopy.mk z)) := by
  rw [show F.classifyingSpaceMap z = mapOfFunctor F z from
    congrArg (· z) (mapOfFunctor_eq_classifyingSpaceMap F).symm]
  simp

end classifyingSpace

end TauCeti.CategoryTheory

/-! ### Homotopies from natural transformations and zigzags -/

namespace CategoryTheory

namespace NatTrans

section SameUniverse

variable {B C D E : Type u} [Category.{v} B] [Category.{v} C] [Category.{v} D] [Category.{v} E]
  {F₀ F₁ : C ⥤ D} (η : F₀ ⟶ F₁)

@[simp] lemma whiskerLeft_classifyingSpaceHomotopy_apply (K : B ⥤ C) (t : unitInterval)
    (z : classifyingSpace B) :
    (Functor.whiskerLeft K η).classifyingSpaceHomotopy (t, z) =
      η.classifyingSpaceHomotopy (t, K.classifyingSpaceMap z) := by
  rw [classifyingSpaceHomotopy_def, SSet.Homotopy.toTop_apply_of_h
    (H₁ := η.nerveHomotopy.precomp (nerveMap K))
    ((whiskerLeft_nerveHomotopy_h K η).trans (SSet.Homotopy.precomp_h _ _).symm),
    SSet.Homotopy.toTop_precomp_apply, ← classifyingSpaceHomotopy_def]

@[simp] lemma whiskerRight_classifyingSpaceHomotopy_apply (G : D ⥤ E) (t : unitInterval)
    (z : classifyingSpace C) :
    (Functor.whiskerRight η G).classifyingSpaceHomotopy (t, z) =
      G.classifyingSpaceMap (η.classifyingSpaceHomotopy (t, z)) := by
  rw [classifyingSpaceHomotopy_def, SSet.Homotopy.toTop_apply_of_h
    (H₁ := η.nerveHomotopy.postcomp (nerveMap G))
    ((whiskerRight_nerveHomotopy_h η G).trans (SSet.Homotopy.postcomp_h _ _).symm),
    SSet.Homotopy.toTop_postcomp_apply, ← classifyingSpaceHomotopy_def]

private lemma classifyingSpaceHomotopy_toTopObjMk_of_prism {p n : ℕ} (σ : (nerve C) _⦋p⦌)
    (s : StdSimplex ℝ (Fin (p + 1))) (t : unitInterval) (α : ⦋n⦌ ⟶ ⦋p⦌) (β : ⦋n⦌ ⟶ ⦋1⦌)
    (w : StdSimplex ℝ (Fin (n + 1)))
    (hprism : SSet.prodStdSimplex₁.prism.{max u v} p (s, t) =
      SSet.toTopObjMk (X := (Δ[p] ⊗ Δ[1] : SSet.{max u v}))
        (SSet.stdSimplex.objEquiv.symm α, SSet.stdSimplex.objEquiv.symm β) w) :
    η.classifyingSpaceHomotopy (t, SSet.toTopObjMk (X := nerve C) σ s) =
      SSet.toTopObjMk (X := nerve D)
        (nerve.objEquiv.symm (η.mapNerveCylinderObj
          ((nerve.objEquiv σ).whiskerLeft (SimplexCategory.toCat.map α).toFunctor) β)) w := by
  rw [classifyingSpaceHomotopy_def, SSet.Homotopy.toTop_apply,
    SSet.toTopCylinder_toTopObjMk_of_prism (X := nerve C) σ s t hprism]
  let p₀ : (nerve C ⊗ Δ[1] : SSet.{max u v}) _⦋n⦌ :=
    ((nerve C).map α.op σ, SSet.stdSimplex.objEquiv.symm β)
  refine (SSet.toTop_map_toTopObjMk η.nerveHomotopy.h p₀ w).trans
    (congrArg (SSet.toTopObjMk (X := nerve D) · w) (nerve.objEquiv.injective ?_))
  rw [Equiv.apply_symm_apply, nerve.objEquiv_eq, nerveHomotopy_h_app_eq_mapNerveCylinderObj,
    Equiv.apply_symm_apply, ← nerve.objEquiv_map α σ, nerve.objEquiv_eq]

end SameUniverse

section CrossUniverse

variable {B : Type u₁} [Category.{v₁} B] {C : Type u₂} [Category.{v₂} C]
  {D : Type u₃} [Category.{v₃} D]

private lemma mapOfFunctorHomotopy_toTopObjMk_of_prism {F₀ F₁ : C ⥤ D} (η : F₀ ⟶ F₁)
    {p n : ℕ} (σ : (nerve C) _⦋p⦌) (s : StdSimplex ℝ (Fin (p + 1))) (t : unitInterval)
    (α : ⦋n⦌ ⟶ ⦋p⦌) (β : ⦋n⦌ ⟶ ⦋1⦌) (w : StdSimplex ℝ (Fin (n + 1)))
    (hprism : SSet.prodStdSimplex₁.prism.{max (max u₂ v₂) (max u₃ v₃)} p (s, t) =
      SSet.toTopObjMk (X := (Δ[p] ⊗ Δ[1] : SSet.{max (max u₂ v₂) (max u₃ v₃)}))
        (SSet.stdSimplex.objEquiv.symm α, SSet.stdSimplex.objEquiv.symm β) w) :
    η.mapOfFunctorHomotopy (t, SSet.toTopObjMk (X := nerve C) σ s) =
      SSet.toTopObjMk (X := nerve D)
        (nerve.objEquiv.symm (η.mapNerveCylinderObj
          ((nerve.objEquiv σ).whiskerLeft (SimplexCategory.toCat.map α).toFunctor) β)) w := by
  rw [mapOfFunctorHomotopy_apply, classifyingSpace.asSmallHomeomorph_toTopObjMk,
    classifyingSpaceHomotopy_toTopObjMk_of_prism _ _ s t α β w hprism,
    classifyingSpace.asSmallHomeomorph_symm_toTopObjMk, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, whiskerLeft_mapNerveCylinderObj, whiskerRight_mapNerveCylinderObj]
  refine congrArg (SSet.toTopObjMk (X := nerve D) · w) (congrArg nerve.objEquiv.symm ?_)
  simp only [Functor.mapComposableArrows_obj, ComposableArrows.whiskerLeft]
  -- `AsSmall.up ⋙ AsSmall.down` is definitionally `id` on objects and morphisms; `Functor.hext`
  -- avoids transparency mismatches with `SimplexCategory.toCat.obj` in `Functor.assoc` rewrites.
  exact congrArg (η.mapNerveCylinderObj · β) (Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ .rfl)

@[simp] lemma whiskerLeft_mapOfFunctorHomotopy_apply (K : B ⥤ C) {F₀ F₁ : C ⥤ D}
    (η : F₀ ⟶ F₁) (t : unitInterval) (z : classifyingSpace B) :
    (Functor.whiskerLeft K η).mapOfFunctorHomotopy (t, z) =
      η.mapOfFunctorHomotopy (t, classifyingSpace.mapOfFunctor K z) := by
  obtain ⟨p, σ, s, rfl⟩ := SSet.exists_toTopObjMk (X := nerve B) z
  obtain ⟨n, α, β, w, h₁, h₂⟩ := SSet.prodStdSimplex₁.exists_prism_eq_toTopObjMk.{
    max (max u₁ v₁) (max u₃ v₃), max (max u₂ v₂) (max u₃ v₃)} p s t
  rw [classifyingSpace.mapOfFunctor_toTopObjMk,
    mapOfFunctorHomotopy_toTopObjMk_of_prism _ σ s t α β w h₁,
    mapOfFunctorHomotopy_toTopObjMk_of_prism _ _ s t α β w h₂,
    whiskerLeft_mapNerveCylinderObj]
  refine congrArg (SSet.toTopObjMk (X := nerve D) · w) (congrArg nerve.objEquiv.symm ?_)
  rw [Equiv.apply_symm_apply]
  exact congrArg (η.mapNerveCylinderObj · β)
    (CategoryTheory.Functor.assoc _ (nerve.objEquiv σ) K)

@[simp] lemma whiskerRight_mapOfFunctorHomotopy_apply {F₀ F₁ : B ⥤ C} (η : F₀ ⟶ F₁)
    (G : C ⥤ D) (t : unitInterval) (z : classifyingSpace B) :
    (Functor.whiskerRight η G).mapOfFunctorHomotopy (t, z) =
      classifyingSpace.mapOfFunctor G (η.mapOfFunctorHomotopy (t, z)) := by
  obtain ⟨p, σ, s, rfl⟩ := SSet.exists_toTopObjMk (X := nerve B) z
  obtain ⟨n, α, β, w, h₁, h₂⟩ := SSet.prodStdSimplex₁.exists_prism_eq_toTopObjMk.{
    max (max u₁ v₁) (max u₃ v₃), max (max u₁ v₁) (max u₂ v₂)} p s t
  rw [mapOfFunctorHomotopy_toTopObjMk_of_prism _ σ s t α β w h₁,
    mapOfFunctorHomotopy_toTopObjMk_of_prism _ σ s t α β w h₂,
    classifyingSpace.mapOfFunctor_toTopObjMk, Equiv.apply_symm_apply,
    whiskerRight_mapNerveCylinderObj]

end CrossUniverse

lemma mapOfFunctorHomotopy_eq_classifyingSpaceHomotopy_apply {C D : Type u} [Category.{v} C]
    [Category.{v} D] {F₀ F₁ : C ⥤ D} (η : F₀ ⟶ F₁) (t : unitInterval) (z : classifyingSpace C) :
    η.mapOfFunctorHomotopy (t, z) = η.classifyingSpaceHomotopy (t, z) := by
  obtain ⟨p, σ, s, rfl⟩ := SSet.exists_toTopObjMk (X := nerve C) z
  obtain ⟨n, α, β, w, h₁, h₂⟩ :=
    SSet.prodStdSimplex₁.exists_prism_eq_toTopObjMk.{max u v, max u v} p s t
  rw [mapOfFunctorHomotopy_toTopObjMk_of_prism η σ s t α β w h₁,
    classifyingSpaceHomotopy_toTopObjMk_of_prism η σ s t α β w h₂]

end NatTrans

end CategoryTheory

/-! ### Skeletons and small models -/

namespace TauCeti.CategoryTheory.classifyingSpace

variable (C : Type u) [Category.{v} C]

/-- Passing to a skeleton `Skeleton C` preserves the homotopy type of `classifyingSpace C`. -/
noncomputable def skeletonHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (classifyingSpace (Skeleton C)) (classifyingSpace C) :=
  (skeletonEquivalence C).classifyingSpaceHomotopyEquiv

@[simp] lemma skeletonHomotopyEquiv_toFun : (skeletonHomotopyEquiv C).toFun =
    mapOfFunctor (skeletonEquivalence C).functor :=
  ContinuousMap.ext ((skeletonEquivalence C).classifyingSpaceHomotopyEquiv_apply)

@[simp] lemma skeletonHomotopyEquiv_invFun : (skeletonHomotopyEquiv C).invFun =
    mapOfFunctor (skeletonEquivalence C).inverse :=
  ContinuousMap.ext ((skeletonEquivalence C).classifyingSpaceHomotopyEquiv_symm_apply)

/-- An essentially `w`-small category `C` has classifying space homotopy equivalent to that of its
small model `SmallModel.{w} C`. -/
noncomputable def smallModelHomotopyEquiv [EssentiallySmall.{w} C] :
    ContinuousMap.HomotopyEquiv (classifyingSpace (SmallModel.{w} C)) (classifyingSpace C) :=
  (equivSmallModel.{w} C).symm.classifyingSpaceHomotopyEquiv

@[simp] lemma smallModelHomotopyEquiv_toFun [EssentiallySmall.{w} C] :
    (smallModelHomotopyEquiv.{w} C).toFun =
      mapOfFunctor (equivSmallModel.{w} C).inverse :=
  ContinuousMap.ext ((equivSmallModel.{w} C).symm.classifyingSpaceHomotopyEquiv_apply)

@[simp] lemma smallModelHomotopyEquiv_invFun [EssentiallySmall.{w} C] :
    (smallModelHomotopyEquiv.{w} C).invFun =
      mapOfFunctor (equivSmallModel.{w} C).functor :=
  ContinuousMap.ext ((equivSmallModel.{w} C).symm.classifyingSpaceHomotopyEquiv_symm_apply)

end TauCeti.CategoryTheory.classifyingSpace

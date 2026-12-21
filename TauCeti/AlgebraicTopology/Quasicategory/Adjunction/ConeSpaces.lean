/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.MappingSpace
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.DiagramTransport
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.TwoMorphism
import TauCeti.CategoryTheory.Bicategory.Adjunction.Strict

/-!
# Adjunctions and cone spaces

The mapping-space adjunction extends to the spaces of cones over an arbitrary diagram.
Applying the right adjoint and precomposing in the cone apex with the unit gives the
comparison, and applying the left adjoint and composing the diagram with the counit
provides its inverse in the homotopy category of spaces.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
  SSet SSet.slice SSet.QCat TauCeti SimplicialHomotopyCategory

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
  {F : C ⟶ D} {G : D ⟶ C} {K : SSet.{u}} (p : K ⟶ D) (x : C _⦋0⦌)
  (η : Homotopy (𝟙 C) (F ≫ G)) (ε : Homotopy (G ≫ F) (𝟙 D))

private lemma coneComparison_comp_eq_id_right
    (h : diagramTransportClass (η.precomp (p ≫ G)) x ≫
      diagramTransportClass ((ε.precomp p).postcomp G) x = 𝟙 _) :
    (pushforwardClass (p := p ≫ G) F rfl x ≫
      diagramTransportClass (ε.precomp p) (F.app _ x)) ≫
      (pushforwardClass (p := p) G rfl (F.app _ x) ≫
        RightFibration.transportClass (π (p ≫ G)) (η.component x)) = 𝟙 _ := by
  rw [Category.assoc, diagramTransportClass_comp_pushforwardClass_assoc,
    pushforwardClass_comp_assoc]
  have h₂ := transportClass_comp_diagramTransportClass ((ε.precomp p).postcomp G) (η.component x)
  erw [← h₂]
  rw [← Category.assoc]
  have h₃ := pushforwardClass_comp_diagramTransportClass (p := p ≫ G) η x
  erw [← h₃, pushforwardClass_id, Category.id_comp, h]
  rfl

private lemma coneComparison_comp_eq_id_left
    (h : HomotopyCategory.homMk ((η.component x).map F) ≫
      HomotopyCategory.homMk (ε.component (F.app _ x)) = 𝟙 _) :
    (pushforwardClass (p := p) G rfl (F.app _ x) ≫
      RightFibration.transportClass (π (p ≫ G)) (η.component x)) ≫
      (pushforwardClass (p := p ≫ G) F rfl x ≫
        diagramTransportClass (ε.precomp p) (F.app _ x)) = 𝟙 _ := by
  let e : Edge x (G.app _ (F.app _ x)) := η.component x
  let d : Edge (F.app _ (G.app _ (F.app _ x))) (F.app _ x) := ε.component (F.app _ x)
  change (pushforwardClass (p := p) G rfl (F.app _ x) ≫
    RightFibration.transportClass (π (p ≫ G)) e) ≫
    (pushforwardClass (p := p ≫ G) F rfl x ≫
      diagramTransportClass (ε.precomp p) (F.app _ x)) = 𝟙 _
  rw [Category.assoc, transportClass_comp_pushforwardClass_assoc, pushforwardClass_comp_assoc,
    transportClass_comp_diagramTransportClass, ← Category.assoc]
  have h₃ := pushforwardClass_comp_diagramTransportClass (p := p) ε (F.app _ x)
  change _ = pushforwardClass (p := p) (𝟙 D) rfl (F.app _ x) ≫
    RightFibration.transportClass (π p) d at h₃
  erw [h₃, pushforwardClass_id, Category.id_comp]
  have h' : HomotopyCategory.homMk (e.map F) ≫ HomotopyCategory.homMk d = 𝟙 _ := h
  obtain ⟨t⟩ := (HomotopyCategory.homMk_comp_homMk_eq_iff (e.map F) d (Edge.id (F.app _ x))).1
    (h'.trans (HomotopyCategory.homMk_id _).symm)
  change RightFibration.transportClass (π p) d ≫ RightFibration.transportClass (π p) (e.map F) = 𝟙 _
  rw [RightFibration.transportClass_comp _ t, RightFibration.transportClass_id]

/-- The comparison on the cone spaces given by the unit is invertible when the two
triangle comparisons hold. -/
private lemma isIso_coneComparison_of_components
    (hl : HomotopyCategory.homMk ((η.component x).map F) ≫
      HomotopyCategory.homMk (ε.component (F.app _ x)) = 𝟙 _)
    (hr : diagramTransportClass (η.precomp (p ≫ G)) x ≫
      diagramTransportClass ((ε.precomp p).postcomp G) x = 𝟙 _) :
    IsIso (pushforwardClass (p := p) G rfl (F.app _ x) ≫
      RightFibration.transportClass (π (p ≫ G)) (η.component x)) :=
  ⟨⟨pushforwardClass (p := p ≫ G) F rfl x ≫ diagramTransportClass (ε.precomp p) (F.app _ x),
    coneComparison_comp_eq_id_left p x η ε hl, coneComparison_comp_eq_id_right p x η ε hr⟩⟩

/-- The cone-space comparison is invertible whenever the unit and counit homotopies
satisfy the two triangle identities in the homotopy categories of functor quasicategories. -/
private lemma isIso_coneComparison_of_triangles {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ C} (H : Homotopy (𝟙 C) (F ≫ G)) (J : Homotopy (G ≫ F) (𝟙 D))
    (hl : HomotopyCategory.homMk ((ihomEdgeEquiv F (F ≫ G ≫ F)).symm (H.postcomp F)) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv (F ≫ G ≫ F) F).symm (J.precomp F)) = 𝟙 _)
    (hr : HomotopyCategory.homMk ((ihomEdgeEquiv G (G ≫ F ≫ G)).symm (H.precomp G)) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv (G ≫ F ≫ G) G).symm (J.postcomp G)) = 𝟙 _)
    {K : SSet.{u}} (p : K ⟶ D) (x : C _⦋0⦌) :
    IsIso (pushforwardClass (p := p) G rfl (F.app _ x) ≫
      RightFibration.transportClass (π (p ≫ G)) (H.component x)) := by
  have hl' := Homotopy.component_homMk_comp_eq_id _ _ hl x
  erw [Homotopy.component_postcomp, Homotopy.component_precomp] at hl'
  have hr' := diagramTransportClass_comp_precomp_eq_id _ _ hr p x
  have he₁ : (H.precomp G).precomp p = H.precomp (p ≫ G) := by
    apply RelativeMorphism.Homotopy.ext
    rw [Homotopy.precomp_h, Homotopy.precomp_h, Homotopy.precomp_h]
    have h : (p ≫ G) ▷ Δ[1] = p ▷ Δ[1] ≫ G ▷ Δ[1] :=
      MonoidalCategory.comp_whiskerRight p G Δ[1]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ H.h) h.symm)
  have he₂ : (J.postcomp G).precomp p = (J.precomp p).postcomp G := by
    apply RelativeMorphism.Homotopy.ext
    rw [Homotopy.precomp_h, Homotopy.postcomp_h, Homotopy.postcomp_h, Homotopy.precomp_h,
      Category.assoc]
  erw [he₁, he₂] at hr'
  exact isIso_coneComparison_of_components p x H J hl' hr'

/-- Reversing the triangle comparisons gives the cone-space comparison on opposites. -/
private lemma isIso_coneComparison_of_triangles_op {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ C} (H : Homotopy (𝟙 C) (F ≫ G)) (J : Homotopy (G ≫ F) (𝟙 D))
    (hl : HomotopyCategory.homMk ((ihomEdgeEquiv F (F ≫ G ≫ F)).symm (H.postcomp F)) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv (F ≫ G ≫ F) F).symm (J.precomp F)) = 𝟙 _)
    (hr : HomotopyCategory.homMk ((ihomEdgeEquiv G (G ≫ F ≫ G)).symm (H.precomp G)) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv (G ≫ F ≫ G) G).symm (J.postcomp G)) = 𝟙 _)
    {K : SSet.{u}} (p : K ⟶ C.op) (x : D.op _⦋0⦌) :
    IsIso (pushforwardClass (p := p) (opFunctor.map F) rfl ((opFunctor.map G).app _ x) ≫
      RightFibration.transportClass (π (p ≫ opFunctor.map F)) (J.op.component x)) := by
  have hl' := (Homotopy.homMk_comp_eq_id_iff (J.precomp F).op (H.postcomp F).op).2
    (Homotopy.exists_triangle_id_op _ _ ((Homotopy.homMk_comp_eq_id_iff _ _).1 hl))
  have hr' := (Homotopy.homMk_comp_eq_id_iff (J.postcomp G).op (H.precomp G).op).2
    (Homotopy.exists_triangle_id_op _ _ ((Homotopy.homMk_comp_eq_id_iff _ _).1 hr))
  erw [Homotopy.op_precomp, Homotopy.op_postcomp] at hl'
  erw [Homotopy.op_postcomp, Homotopy.op_precomp] at hr'
  exact isIso_coneComparison_of_triangles (F := opFunctor.map G) (G := opFunctor.map F)
    J.op H.op hr' hl' p x

section bicategory

open Bicategory in
private lemma right_triangle_homotopyClass₂ {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Bicategory.Adjunction F G)
    (H : Homotopy (𝟙 C.obj) (F.hom ≫ G.hom)) (J : Homotopy (G.hom ≫ F.hom) (𝟙 D.obj))
    (hH : homotopyClass₂ (f := 𝟙 C) (g := F ≫ G) H = adj.unit)
    (hJ : homotopyClass₂ (f := G ≫ F) (g := 𝟙 D) J = adj.counit) :
    homotopyClass₂ (f := G) (g := G ≫ F ≫ G) (H.precomp G.hom) ≫
      homotopyClass₂ (f := G ≫ F ≫ G) (g := G) (J.postcomp G.hom) = 𝟙 G := by
  have h₁ := homotopyClass₂_precomp (f := 𝟙 C) (g := F ≫ G) H G
  have h₂ := homotopyClass₂_postcomp (f := G ≫ F) (g := 𝟙 D) J G
  rw [hH] at h₁
  rw [hJ] at h₂
  have ht := adj.rightZigzag_eq_eqToHom
  -- The strict associator and unitors are equality morphisms.
  simp only [rightZigzag, bicategoricalComp] at ht
  erw [BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
    Iso.trans_hom, Iso.refl_hom] at ht
  have hti : G ◁ adj.unit ≫ adj.counit ▷ G = 𝟙 G := by
    -- All associativity equalities of the underlying simplicial maps are definitional.
    have hi : (α_ G F G).inv = 𝟙 (G ≫ F ≫ G) := by
      erw [Strict.associator_eqToIso, eqToIso.inv]
      rfl
    have he : (𝟙 (G ≫ F ≫ G) ≫ (α_ G F G).inv) ≫ adj.counit ▷ G = adj.counit ▷ G :=
      (Category.assoc _ _ _).trans ((Category.id_comp _).trans
        ((congrArg (· ≫ adj.counit ▷ G) hi).trans (Category.id_comp _)))
    exact (congrArg (G ◁ adj.unit ≫ ·) he).symm.trans ht
  exact (congrArg₂ (· ≫ ·) h₁ h₂).trans hti

open Bicategory in
private lemma left_triangle_homotopyClass₂ {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Bicategory.Adjunction F G)
    (H : Homotopy (𝟙 C.obj) (F.hom ≫ G.hom)) (J : Homotopy (G.hom ≫ F.hom) (𝟙 D.obj))
    (hH : homotopyClass₂ (f := 𝟙 C) (g := F ≫ G) H = adj.unit)
    (hJ : homotopyClass₂ (f := G ≫ F) (g := 𝟙 D) J = adj.counit) :
    homotopyClass₂ (f := F) (g := F ≫ G ≫ F) (H.postcomp F.hom) ≫
      homotopyClass₂ (f := F ≫ G ≫ F) (g := F) (J.precomp F.hom) = 𝟙 F := by
  have h₁ := homotopyClass₂_postcomp (f := 𝟙 C) (g := F ≫ G) H F
  have h₂ := homotopyClass₂_precomp (f := G ≫ F) (g := 𝟙 D) J F
  rw [hH] at h₁
  rw [hJ] at h₂
  have ht := adj.leftZigzag_eq_eqToHom
  -- The strict associator and unitors are equality morphisms.
  simp only [leftZigzag, bicategoricalComp] at ht
  erw [BicategoricalCoherence.assoc_iso, BicategoricalCoherence.refl_iso,
    Iso.trans_hom, Iso.refl_hom] at ht
  have hti : adj.unit ▷ F ≫ F ◁ adj.counit = 𝟙 F := by
    -- All associativity equalities of the underlying simplicial maps are definitional.
    have hi : (α_ F G F).hom = 𝟙 (F ≫ G ≫ F) := by
      erw [Strict.associator_eqToIso, eqToIso.hom]
      rfl
    have he : ((α_ F G F).hom ≫ 𝟙 (F ≫ G ≫ F)) ≫ F ◁ adj.counit = F ◁ adj.counit :=
      (congrArg (· ≫ F ◁ adj.counit) (Category.comp_id _)).trans
        ((congrArg (· ≫ F ◁ adj.counit) hi).trans (Category.id_comp _))
    exact (congrArg (adj.unit ▷ F ≫ ·) he).symm.trans ht
  exact (congrArg₂ (· ≫ ·) h₁ h₂).trans hti

/-- The comparison on spaces of cones over an arbitrary diagram in the target of an
adjunction, given by applying the right adjoint and transporting along a homotopy
representing the unit, is invertible in the homotopy category of spaces. -/
theorem isIso_coneComparison {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Bicategory.Adjunction F G)
    (H : Homotopy (𝟙 C.obj) (F.hom ≫ G.hom))
    (hH : homotopyClass₂ (f := 𝟙 C) (g := F ≫ G) H = adj.unit)
    {K : SSet.{u}} (p : K ⟶ D.obj) (x : C.obj _⦋0⦌) :
    IsIso (pushforwardClass (p := p) G.hom rfl (F.hom.app _ x) ≫
      RightFibration.transportClass (π (p ≫ G.hom)) (H.component x)) := by
  obtain ⟨J, hJ⟩ := homotopyClass₂_surjective (f := G ≫ F) (g := 𝟙 D) adj.counit
  have hl := homMk_comp_eq_id_of_homotopyClass₂_comp (f := F) (g := F ≫ G ≫ F)
    (H.postcomp F.hom) (J.precomp F.hom) (left_triangle_homotopyClass₂ adj H J hH hJ)
  have hr := homMk_comp_eq_id_of_homotopyClass₂_comp (f := G) (g := G ≫ F ≫ G)
    (H.precomp G.hom) (J.postcomp G.hom) (right_triangle_homotopyClass₂ adj H J hH hJ)
  exact isIso_coneComparison_of_triangles H J hl hr p x

/-- The cone-space comparison for the reversed adjunction on opposite quasicategories,
using a homotopy representing the counit of the original adjunction. -/
theorem isIso_coneComparison_op {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Bicategory.Adjunction F G)
    (J : Homotopy (G.hom ≫ F.hom) (𝟙 D.obj))
    (hJ : homotopyClass₂ (f := G ≫ F) (g := 𝟙 D) J = adj.counit)
    {K : SSet.{u}} (p : K ⟶ C.obj.op) (x : D.obj.op _⦋0⦌) :
    IsIso (pushforwardClass (p := p) (opFunctor.map F.hom) rfl ((opFunctor.map G.hom).app _ x) ≫
      RightFibration.transportClass (π (p ≫ opFunctor.map F.hom)) (J.op.component x)) := by
  obtain ⟨H, hH⟩ := homotopyClass₂_surjective (f := 𝟙 C) (g := F ≫ G) adj.unit
  have hl := homMk_comp_eq_id_of_homotopyClass₂_comp (f := F) (g := F ≫ G ≫ F)
    (H.postcomp F.hom) (J.precomp F.hom) (left_triangle_homotopyClass₂ adj H J hH hJ)
  have hr := homMk_comp_eq_id_of_homotopyClass₂_comp (f := G) (g := G ≫ F ≫ G)
    (H.precomp G.hom) (J.postcomp G.hom) (right_triangle_homotopyClass₂ adj H J hH hJ)
  exact isIso_coneComparison_of_triangles_op H J hl hr p x

end bicategory

end CategoryTheory.Bicategory.Adjunction

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Triangle
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.DiagramTransport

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
  SSet SSet.slice SSet.QCat SSet.Homotopy SSet.Edge TauCeti SimplicialHomotopyCategory

namespace CategoryTheory.Bicategory.Adjunction

/-- Apply a functor to a cone and transport its apex backwards along an edge.
For the unit of an adjunction, this is the comparison on cone spaces. -/
noncomputable def coneComparison {C D K : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (G : D ⟶ C) (p : K ⟶ D) (d : D _⦋0⦌) {x : C _⦋0⦌} (e : Edge x (G.app _ d)) :
    of (RightFibration.fiberSpace (π p) d) ⟶ of (RightFibration.fiberSpace (π (p ≫ G)) x) :=
  pushforwardClass G rfl d ≫ RightFibration.transportClass (π (p ≫ G)) e

/-- The comparison factors as pushforward of cones followed by transport of the apex. -/
lemma coneComparison_def {C D K : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (G : D ⟶ C) (p : K ⟶ D) (d : D _⦋0⦌) {x : C _⦋0⦌} (e : Edge x (G.app _ d)) :
    coneComparison G p d e = pushforwardClass G rfl d ≫
      RightFibration.transportClass (π (p ≫ G)) e := by rfl

/-- The comparison depends only on the class of the edge at the apex. -/
lemma coneComparison_congr {C D K : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (G : D ⟶ C) (p : K ⟶ D) (d : D _⦋0⦌) {x : C _⦋0⦌} {e e' : Edge x (G.app _ d)}
    (h : HomotopyCategory.homMk e = HomotopyCategory.homMk e') :
    coneComparison G p d e = coneComparison G p d e' := by
  rw [coneComparison_def, coneComparison_def, ← RightFibration.homotopyPresheaf_map_homMk,
    ← RightFibration.homotopyPresheaf_map_homMk, h]

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
  {F : C ⟶ D} {G : D ⟶ C} {K : SSet.{u}} (p : K ⟶ D) (x : C _⦋0⦌)
  (η : Homotopy (𝟙 C) (F ≫ G)) (ε : Homotopy (G ≫ F) (𝟙 D))

private lemma coneComparison_comp_eq_id_right
    (h : diagramTransportClass (η.precomp (p ≫ G)) x ≫
      diagramTransportClass ((ε.precomp p).postcomp G) x = 𝟙 _) :
    (pushforwardClass (p := p ≫ G) F rfl x ≫
      diagramTransportClass (ε.precomp p) (F.app _ x)) ≫
      coneComparison G p (F.app _ x) (η.component x) = 𝟙 _ := by
  rw [coneComparison_def, Category.assoc, diagramTransportClass_comp_pushforwardClass_assoc,
    pushforwardClass_comp_assoc]
  have h₂ := transportClass_comp_diagramTransportClass ((ε.precomp p).postcomp G) (η.component x)
  -- Associate the diagram composites before transporting the apex.
  erw [← h₂]
  rw [← Category.assoc]
  have h₃ := pushforwardClass_comp_diagramTransportClass (p := p ≫ G) η x
  -- The composite diagram using the identity functor has the same underlying map.
  erw [← h₃, pushforwardClass_id, Category.id_comp, h]
  rfl

private lemma coneComparison_comp_eq_id_left
    (h : HomotopyCategory.homMk ((η.component x).map F) ≫
      HomotopyCategory.homMk (ε.component (F.app _ x)) = 𝟙 _) :
    (coneComparison G p (F.app _ x) (η.component x)) ≫
      (pushforwardClass (p := p ≫ G) F rfl x ≫
        diagramTransportClass (ε.precomp p) (F.app _ x)) = 𝟙 _ := by
  let e : Edge x (G.app _ (F.app _ x)) := η.component x
  let d : Edge (F.app _ (G.app _ (F.app _ x))) (F.app _ x) := ε.component (F.app _ x)
  rw [coneComparison_def]
  -- Name the component edge with endpoints expressed by the individual functors.
  change (pushforwardClass (p := p) G rfl (F.app _ x) ≫
    RightFibration.transportClass (π (p ≫ G)) e) ≫
    (pushforwardClass (p := p ≫ G) F rfl x ≫
      diagramTransportClass (ε.precomp p) (F.app _ x)) = 𝟙 _
  rw [Category.assoc, transportClass_comp_pushforwardClass_assoc, pushforwardClass_comp_assoc,
    transportClass_comp_diagramTransportClass, ← Category.assoc]
  have h₃ := pushforwardClass_comp_diagramTransportClass (p := p) ε (F.app _ x)
  -- The unit of composition is definitionally the original diagram, and the counit
  -- component has the endpoints of d.
  change _ = pushforwardClass (p := p) (𝟙 D) rfl (F.app _ x) ≫
    RightFibration.transportClass (π p) d at h₃
  -- The two associations of the same composite diagram agree definitionally.
  erw [h₃, pushforwardClass_id, Category.id_comp]
  -- Replace the component expressions by the named edges with their explicit endpoints.
  have h' : HomotopyCategory.homMk (e.map F) ≫ HomotopyCategory.homMk d = 𝟙 _ := h
  obtain ⟨t⟩ := (HomotopyCategory.homMk_comp_homMk_eq_iff (e.map F) d (Edge.id (F.app _ x))).1
    (h'.trans (HomotopyCategory.homMk_id _).symm)
  -- After cancelling the identity pushforward, both maps are transport in the same slice.
  change RightFibration.transportClass (π p) d ≫ RightFibration.transportClass (π p) (e.map F) = 𝟙 _
  rw [RightFibration.transportClass_comp _ t, RightFibration.transportClass_id]

/-- The comparison on the cone spaces given by the unit is invertible when the two
triangle comparisons hold. -/
private lemma isIso_coneComparison_of_components
    (hl : HomotopyCategory.homMk ((η.component x).map F) ≫
      HomotopyCategory.homMk (ε.component (F.app _ x)) = 𝟙 _)
    (hr : diagramTransportClass (η.precomp (p ≫ G)) x ≫
      diagramTransportClass ((ε.precomp p).postcomp G) x = 𝟙 _) :
    IsIso (coneComparison G p (F.app _ x) (η.component x)) :=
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
    IsIso (coneComparison G p (F.app _ x) (H.component x)) := by
  have hl' := Homotopy.component_homMk_comp_eq_id _ _ hl x
  -- The whiskered homotopies have definitionally the same composite endpoints.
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
  -- Reassociate the endpoints of the precomposed homotopies.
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
    IsIso (coneComparison (opFunctor.map F) p ((opFunctor.map G).app _ x) (J.op.component x)) := by
  have hl' := (Homotopy.homMk_comp_eq_id_iff (J.precomp F).op (H.postcomp F).op).2
    (Homotopy.exists_triangle_id_op _ _ ((Homotopy.homMk_comp_eq_id_iff _ _).1 hl))
  have hr' := (Homotopy.homMk_comp_eq_id_iff (J.postcomp G).op (H.precomp G).op).2
    (Homotopy.exists_triangle_id_op _ _ ((Homotopy.homMk_comp_eq_id_iff _ _).1 hr))
  -- Passing to opposites commutes definitionally with composition of the simplicial maps.
  erw [Homotopy.op_precomp, Homotopy.op_postcomp] at hl'
  -- The same pointwise identification applies to the other triangle.
  erw [Homotopy.op_postcomp, Homotopy.op_precomp] at hr'
  exact isIso_coneComparison_of_triangles (F := opFunctor.map G) (G := opFunctor.map F)
    J.op H.op hr' hl' p x

section bicategory

/-- The comparison on spaces of cones over an arbitrary diagram in the target of an
adjunction, given by applying the right adjoint and transporting along a homotopy
representing the unit, is invertible in the homotopy category of spaces. -/
private theorem isIso_coneComparison_of_unit_homotopy {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Bicategory.Adjunction F G)
    (H : Homotopy (𝟙 C.obj) (F.hom ≫ G.hom))
    (hH : homotopyClass₂ (f := 𝟙 C) (g := F ≫ G) H = adj.unit)
    {K : SSet.{u}} (p : K ⟶ D.obj) (x : C.obj _⦋0⦌) :
    IsIso (coneComparison G.hom p (F.hom.app _ x) (H.component x)) := by
  obtain ⟨J, hJ⟩ := homotopyClass₂_surjective (f := G ≫ F) (g := 𝟙 D) adj.counit
  have hl := (homotopyClass₂_comp_eq_id_iff (f := F) (g := F ≫ G ≫ F)
    (H.postcomp F.hom) (J.precomp F.hom)).1 (left_triangle_homotopyClass₂ adj H J hH hJ)
  have hr := (homotopyClass₂_comp_eq_id_iff (f := G) (g := G ≫ F ≫ G)
    (H.precomp G.hom) (J.postcomp G.hom)).1 (right_triangle_homotopyClass₂ adj H J hH hJ)
  exact isIso_coneComparison_of_triangles H J hl hr p x

/-- The cone-space comparison for the reversed adjunction on opposite quasicategories,
using a homotopy representing the counit of the original adjunction. -/
private theorem isIso_coneComparison_of_counit_homotopy {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Bicategory.Adjunction F G)
    (J : Homotopy (G.hom ≫ F.hom) (𝟙 D.obj))
    (hJ : homotopyClass₂ (f := G ≫ F) (g := 𝟙 D) J = adj.counit)
    {K : SSet.{u}} (p : K ⟶ C.obj.op) (x : D.obj.op _⦋0⦌) :
    IsIso (coneComparison (opFunctor.map F.hom) p ((opFunctor.map G.hom).app _ x)
      (J.op.component x)) := by
  obtain ⟨H, hH⟩ := homotopyClass₂_surjective (f := 𝟙 C) (g := F ≫ G) adj.unit
  have hl := (homotopyClass₂_comp_eq_id_iff (f := F) (g := F ≫ G ≫ F)
    (H.postcomp F.hom) (J.precomp F.hom)).1 (left_triangle_homotopyClass₂ adj H J hH hJ)
  have hr := (homotopyClass₂_comp_eq_id_iff (f := G) (g := G ≫ F ≫ G)
    (H.precomp G.hom) (J.postcomp G.hom)).1 (right_triangle_homotopyClass₂ adj H J hH hJ)
  exact isIso_coneComparison_of_triangles_op H J hl hr p x

/-- The comparison on cone spaces is invertible for any edge representing the component
of the unit of an adjunction at the apex. -/
theorem isIso_coneComparison {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Bicategory.Adjunction F G) {K : SSet.{u}} (p : K ⟶ D.obj) (x : C.obj _⦋0⦌)
    (e : Edge x (G.hom.app _ (F.hom.app _ x)))
    (he : HomotopyCategory.homMk e =
      (homotopyCategoryMap₂ adj.unit).toNatTrans.app (HomotopyCategory.mk x)) :
    IsIso (coneComparison G.hom p (F.hom.app _ x) e) := by
  obtain ⟨H, hH⟩ := homotopyClass₂_surjective (f := 𝟙 C) (g := F ≫ G) adj.unit
  -- The unit endpoints are composites in the bicategory, definitionally the same simplicial maps.
  erw [← hH, homotopyCategoryMap₂_homotopyClass₂_app] at he
  rw [coneComparison_congr _ _ _ he]
  exact isIso_coneComparison_of_unit_homotopy adj H hH p x

/-- The comparison on opposite cone spaces is invertible for any edge whose reversal
represents the component of the counit of an adjunction at the apex. -/
theorem isIso_coneComparison_op {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Bicategory.Adjunction F G) {K : SSet.{u}} (p : K ⟶ C.obj.op) (x : D.obj.op _⦋0⦌)
    (e : Edge x ((opFunctor.map F.hom).app _ ((opFunctor.map G.hom).app _ x)))
    (he : HomotopyCategory.homMk e.unop =
      (homotopyCategoryMap₂ adj.counit).toNatTrans.app
        (HomotopyCategory.mk (D.obj.opObjEquiv x))) :
    IsIso (coneComparison (opFunctor.map F.hom) p ((opFunctor.map G.hom).app _ x) e) := by
  obtain ⟨J, hJ⟩ := homotopyClass₂_surjective (f := G ≫ F) (g := 𝟙 D) adj.counit
  -- The counit endpoints are composites in the bicategory, definitionally the same simplicial maps.
  erw [← hJ, homotopyCategoryMap₂_homotopyClass₂_app] at he
  obtain ⟨t⟩ := (HomotopyCategory.homMk_eq_homMk_iff _ _).1 he
  have h := HomotopyCategory.homMk_comp_homMk t.op
  rw [Edge.op_unop] at h
  -- The opposite triangle has the identity as its second side.
  let y := (opFunctor.map F.hom).app _ ((opFunctor.map G.hom).app _ x)
  have hid : (Edge.id (D.obj.opObjEquiv y)).op = Edge.id y := by
    ext
    -- Opposite and the double-opposite vertex equivalence are pointwise.
    erw [Edge.op_edge, Edge.id_edge, Edge.id_edge, SSet.op_σ]
    rfl
  -- The double-opposite endpoint identifications are definitional.
  erw [hid, HomotopyCategory.homMk_id, Category.comp_id, ← Homotopy.component_op] at h
  -- The composite opposite maps give definitionally the endpoints of the reversed component.
  erw [coneComparison_congr _ _ _ h]
  exact isIso_coneComparison_of_counit_homotopy adj J hJ p x

end bicategory

end CategoryTheory.Bicategory.Adjunction

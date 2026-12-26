/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Triangle
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Pseudofunctor
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.DiagramTransport
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Op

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

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
  {F : C ⟶ D} {G : D ⟶ C} {K : SSet.{u}} (p : K ⟶ D)

/-- Applying `F` and `G` to cones and transporting the apex along the unit is transport of the
diagram along the unit. -/
private lemma pushforwardClass_comp_transportClass_unit {q : K ⟶ C} (η : Homotopy (𝟙 C) (F ≫ G))
    (H : Homotopy q ((q ≫ F) ≫ G)) (hH : H.h = q ▷ Δ[1] ≫ η.h) (x : C _⦋0⦌)
    (e : Edge x (G.app _ (F.app _ x))) (he : e = η.component x) :
    pushforwardClass F rfl x ≫ pushforwardClass G rfl (F.app _ x) ≫
      RightFibration.transportClass (π ((q ≫ F) ≫ G)) e = diagramTransportClass H x := by
  subst he
  have h := pushforwardClass_comp_diagramTransportClass η x H hH (Category.comp_id q)
    (Category.assoc q F G).symm
  rw [pushforwardClass_id] at h
  rw [pushforwardClass_comp_assoc]
  -- The apexes agree by definition: `𝟙 C` sends `x` to `x`, and the value of `F ≫ G` at `x` is the
  -- value of `G` at `F x`.
  exact h.symm.trans (Category.id_comp _)

/-- Applying `G` and `F` to cones and transporting the diagram along the counit is transport of
the apex along the counit. -/
private lemma pushforwardClass_comp_diagramTransportClass_counit (ε : Homotopy (G ≫ F) (𝟙 D))
    (J : Homotopy ((p ≫ G) ≫ F) p) (hJ : J.h = p ▷ Δ[1] ≫ ε.h) (y : D _⦋0⦌)
    (d : Edge (F.app _ (G.app _ y)) y) (hd : d = ε.component y) :
    pushforwardClass G rfl y ≫ pushforwardClass F rfl (G.app _ y) ≫
      diagramTransportClass J (F.app _ (G.app _ y)) = RightFibration.transportClass (π p) d := by
  subst hd
  have h := pushforwardClass_comp_diagramTransportClass ε y J hJ (Category.assoc p G F).symm
    (Category.comp_id p)
  rw [pushforwardClass_id] at h
  rw [pushforwardClass_comp_assoc]
  -- The apexes agree by definition: `𝟙 D` sends `y` to `y`, and the value of `G ≫ F` at `y` is the
  -- value of `F` at `G y`.
  exact h.trans (Category.id_comp _)

variable {p} {x : C _⦋0⦌} {e : Edge x (G.app _ (F.app _ x))}
  {d : Edge (F.app _ (G.app _ (F.app _ x))) (F.app _ x)} {J : Homotopy ((p ≫ G) ≫ F) p}

private lemma coneComparison_comp_eq_id_right {H : Homotopy (p ≫ G) (((p ≫ G) ≫ F) ≫ G)}
    (he : pushforwardClass F rfl x ≫ pushforwardClass G rfl (F.app _ x) ≫
      RightFibration.transportClass (π (((p ≫ G) ≫ F) ≫ G)) e = diagramTransportClass H x)
    (h : diagramTransportClass H x ≫ diagramTransportClass (J.postcomp G) x = 𝟙 _) :
    (pushforwardClass F rfl x ≫ diagramTransportClass J (F.app _ x)) ≫
      coneComparison G p (F.app _ x) e = 𝟙 _ := by
  rw [coneComparison_def, Category.assoc, diagramTransportClass_comp_pushforwardClass_assoc,
    ← transportClass_comp_diagramTransportClass, ← h, ← he]
  simp only [Category.assoc]

private lemma coneComparison_comp_eq_id_left
    (hd : pushforwardClass G rfl (F.app _ x) ≫ pushforwardClass F rfl (G.app _ (F.app _ x)) ≫
      diagramTransportClass J (F.app _ (G.app _ (F.app _ x))) =
        RightFibration.transportClass (π p) d)
    (h : HomotopyCategory.homMk (e.map F) ≫ HomotopyCategory.homMk d = 𝟙 _) :
    coneComparison G p (F.app _ x) e ≫
      pushforwardClass F rfl x ≫ diagramTransportClass J (F.app _ x) = 𝟙 _ := by
  rw [← HomotopyCategory.homMk_id, HomotopyCategory.homMk_comp_homMk_eq_iff] at h
  obtain ⟨t⟩ := h
  rw [coneComparison_def, Category.assoc, transportClass_comp_pushforwardClass_assoc,
    transportClass_comp_diagramTransportClass, ← RightFibration.transportClass_id,
    ← RightFibration.transportClass_comp _ t, ← hd]
  simp only [Category.assoc]

-- The hypotheses use the whiskered homotopies with the endpoints of the triangles, such as
-- `F ≫ G ≫ F` for `(F ≫ G) ≫ F` and `F` for `𝟙 C ≫ F`: composition of simplicial maps is
-- definitionally unital and associative.
/-- The cone-space comparison is invertible whenever the unit and counit homotopies
satisfy the two triangle identities in the homotopy categories of functor quasicategories. -/
private lemma isIso_coneComparison_of_triangles
    (H : Homotopy (𝟙 C) (F ≫ G)) (J : Homotopy (G ≫ F) (𝟙 D))
    (hl : HomotopyCategory.homMk ((ihomEdgeEquiv F (F ≫ G ≫ F)).symm (H.postcomp F)) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv (F ≫ G ≫ F) F).symm (J.precomp F)) = 𝟙 _)
    (hr : HomotopyCategory.homMk ((ihomEdgeEquiv G (G ≫ F ≫ G)).symm (H.precomp G)) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv (G ≫ F ≫ G) G).symm (J.postcomp G)) = 𝟙 _)
    (p : K ⟶ D) (x : C _⦋0⦌) :
    IsIso (coneComparison G p (F.app _ x) (H.component x)) := by
  -- The whiskered transformations of diagrams, with the endpoints occurring in the comparison.
  let H' : Homotopy (p ≫ G) (((p ≫ G) ≫ F) ≫ G) := H.precomp (p ≫ G)
  let J' : Homotopy ((p ≫ G) ≫ F) p := J.precomp p
  have hH' : H'.h = (p ≫ G) ▷ Δ[1] ≫ H.h := H.precomp_h (p ≫ G)
  have hJ' : J'.h = p ▷ Δ[1] ≫ J.h := J.precomp_h p
  have hr' := diagramTransportClass_comp_eq_id_of_h_eq _ _ hr p H' (J'.postcomp G)
    (by simp [hH']) (by simp [hJ']) x
  have hl' : HomotopyCategory.homMk ((H.component x).map F) ≫
      HomotopyCategory.homMk (J.component (F.app _ x)) = 𝟙 _ := by
    rw [← Homotopy.component_postcomp, ← Homotopy.component_precomp]
    -- The endpoints agree by definition: components of identities and composites of simplicial
    -- maps are identities and composites of components.
    exact Homotopy.homMk_component_comp_homMk_component_eq_id _ _ hl x
  -- By the same identification, `H.component x` is an edge from `x` to the value of `G` at `F x`.
  exact ⟨_, coneComparison_comp_eq_id_left
      (pushforwardClass_comp_diagramTransportClass_counit p J J' hJ' _ _ rfl) hl',
    coneComparison_comp_eq_id_right
      (pushforwardClass_comp_transportClass_unit H H' hH' x _ rfl) hr'⟩

-- The hypotheses use the whiskered homotopies with the endpoints of the triangles, such as
-- `F ≫ G ≫ F` for `(F ≫ G) ≫ F` and `F` for `𝟙 C ≫ F`: composition of simplicial maps is
-- definitionally unital and associative.
/-- Reversing the triangle comparisons gives the cone-space comparison on opposites. -/
private lemma isIso_coneComparison_of_triangles_op
    (H : Homotopy (𝟙 C) (F ≫ G)) (J : Homotopy (G ≫ F) (𝟙 D))
    (hl : HomotopyCategory.homMk ((ihomEdgeEquiv F (F ≫ G ≫ F)).symm (H.postcomp F)) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv (F ≫ G ≫ F) F).symm (J.precomp F)) = 𝟙 _)
    (hr : HomotopyCategory.homMk ((ihomEdgeEquiv G (G ≫ F ≫ G)).symm (H.precomp G)) ≫
      HomotopyCategory.homMk ((ihomEdgeEquiv (G ≫ F ≫ G) G).symm (J.postcomp G)) = 𝟙 _)
    (p : K ⟶ C.op) (x : D.op _⦋0⦌) :
    IsIso (coneComparison (opFunctor.map F) p ((opFunctor.map G).app _ x) (J.op.component x)) := by
  obtain ⟨S, hS₂, hS₀, hS₁⟩ :=
    Homotopy.exists_triangle_id_op _ _ ((Homotopy.homMk_comp_eq_id_iff _ _).1 hl)
  obtain ⟨T, hT₂, hT₀, hT₁⟩ :=
    Homotopy.exists_triangle_id_op _ _ ((Homotopy.homMk_comp_eq_id_iff _ _).1 hr)
  -- The reversed unit and counit, with the endpoints of an adjunction between opposites:
  -- `opFunctor` preserves identities and composites by definition. The same identification of
  -- endpoints is used for the whiskered homotopies in the two triangles below.
  let J' : Homotopy (𝟙 D.op) (opFunctor.map G ≫ opFunctor.map F) := J.op
  let H' : Homotopy (opFunctor.map F ≫ opFunctor.map G) (𝟙 C.op) := H.op
  exact isIso_coneComparison_of_triangles J' H'
    ((Homotopy.homMk_comp_eq_id_iff _ _).2 ⟨T,
      hT₂.trans (congrArg (·.h) (Homotopy.op_postcomp J G)),
      hT₀.trans (congrArg (·.h) (Homotopy.op_precomp H G)), hT₁⟩)
    ((Homotopy.homMk_comp_eq_id_iff _ _).2 ⟨S,
      hS₂.trans (congrArg (·.h) (Homotopy.op_precomp J F)),
      hS₀.trans (congrArg (·.h) (Homotopy.op_postcomp H F)), hS₁⟩) p x

section bicategory

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
  {K : SSet.{u}}

-- The hypotheses use the whiskered homotopies with the endpoints of the triangles, such as
-- `F ≫ G ≫ F` for `(F ≫ G) ≫ F` and `F` for `𝟙 C ≫ F`: composition of simplicial maps is
-- definitionally unital and associative.
/-- The two triangle identities, for the edge classes of homotopies representing the unit
and the counit. -/
private lemma homMk_triangles (H : Homotopy (𝟙 C.obj) (F.hom ≫ G.hom))
    (J : Homotopy (G.hom ≫ F.hom) (𝟙 D.obj))
    (hH : homotopyClass₂ (f := 𝟙 C) (g := F ≫ G) H = adj.unit)
    (hJ : homotopyClass₂ (f := G ≫ F) (g := 𝟙 D) J = adj.counit) :
    HomotopyCategory.homMk
        ((ihomEdgeEquiv F.hom (F.hom ≫ G.hom ≫ F.hom)).symm (H.postcomp F.hom)) ≫
      HomotopyCategory.homMk
        ((ihomEdgeEquiv (F.hom ≫ G.hom ≫ F.hom) F.hom).symm (J.precomp F.hom)) = 𝟙 _ ∧
    HomotopyCategory.homMk
        ((ihomEdgeEquiv G.hom (G.hom ≫ F.hom ≫ G.hom)).symm (H.precomp G.hom)) ≫
      HomotopyCategory.homMk
        ((ihomEdgeEquiv (G.hom ≫ F.hom ≫ G.hom) G.hom).symm (J.postcomp G.hom)) = 𝟙 _ :=
  ⟨(homotopyClass₂_comp_eq_id_iff (f := F) (g := F ≫ G ≫ F)
      (H.postcomp F.hom) (J.precomp F.hom)).1 (left_triangle_homotopyClass₂ adj H J hH hJ),
    (homotopyClass₂_comp_eq_id_iff (f := G) (g := G ≫ F ≫ G)
      (H.precomp G.hom) (J.postcomp G.hom)).1 (right_triangle_homotopyClass₂ adj H J hH hJ)⟩

/-- The comparison on spaces of cones over an arbitrary diagram in the target of an
adjunction, given by applying the right adjoint and transporting along a homotopy
representing the unit, is invertible in the homotopy category of spaces. -/
theorem isIso_coneComparison_of_homotopyClass₂_eq_unit
    (H : Homotopy (𝟙 C.obj) (F.hom ≫ G.hom))
    (hH : homotopyClass₂ (f := 𝟙 C) (g := F ≫ G) H = adj.unit)
    (p : K ⟶ D.obj) (x : C.obj _⦋0⦌) :
    IsIso (coneComparison G.hom p (F.hom.app _ x) (H.component x)) := by
  obtain ⟨J, hJ⟩ := homotopyClass₂_surjective (f := G ≫ F) (g := 𝟙 D) adj.counit
  obtain ⟨hl, hr⟩ := adj.homMk_triangles H J hH hJ
  exact isIso_coneComparison_of_triangles H J hl hr p x

-- The edge `J.op.component x` starts at `(opFunctor.map (𝟙 _)).app _ x` and ends at the value of
-- `opFunctor.map (G.hom ≫ F.hom)` at `x`. These are the endpoints expected by the comparison
-- because `opFunctor` preserves identities and composites by definition.
/-- The cone-space comparison for the reversed adjunction on opposite quasicategories,
given by a homotopy representing the counit of the original adjunction, is invertible in the
homotopy category of spaces. -/
theorem isIso_coneComparison_op_of_homotopyClass₂_eq_counit
    (J : Homotopy (G.hom ≫ F.hom) (𝟙 D.obj))
    (hJ : homotopyClass₂ (f := G ≫ F) (g := 𝟙 D) J = adj.counit)
    (p : K ⟶ C.obj.op) (x : D.obj.op _⦋0⦌) :
    IsIso (coneComparison (opFunctor.map F.hom) p ((opFunctor.map G.hom).app _ x)
      (J.op.component x)) := by
  obtain ⟨H, hH⟩ := homotopyClass₂_surjective (f := 𝟙 C) (g := F ≫ G) adj.unit
  obtain ⟨hl, hr⟩ := adj.homMk_triangles H J hH hJ
  exact isIso_coneComparison_of_triangles_op H J hl hr p x

/-- The comparison on cone spaces is invertible for any edge representing the component
of the unit of an adjunction at the apex. -/
theorem isIso_coneComparison (p : K ⟶ D.obj) (x : C.obj _⦋0⦌)
    (e : Edge x (G.hom.app _ (F.hom.app _ x)))
    (he : HomotopyCategory.homMk e =
      (homotopyCategoryMap₂ adj.unit).toNatTrans.app (HomotopyCategory.mk x)) :
    IsIso (coneComparison G.hom p (F.hom.app _ x) e) := by
  obtain ⟨H, hH⟩ := homotopyClass₂_surjective (f := 𝟙 C) (g := F ≫ G) adj.unit
  have h : HomotopyCategory.homMk e = HomotopyCategory.homMk (H.component x) := by
    rw [he, ← hH]
    -- The value of `𝟙 C` at `x` is `x`, and that of `F ≫ G` is the value of `G` at `F x`, by
    -- definition.
    exact homotopyCategoryMap₂_homotopyClass₂_app (f := 𝟙 C) (g := F ≫ G) H x
  rw [coneComparison_congr _ _ _ h]
  exact adj.isIso_coneComparison_of_homotopyClass₂_eq_unit H hH p x

/-- The comparison on opposite cone spaces is invertible for any edge whose reversal
represents the component of the counit of an adjunction at the apex. -/
theorem isIso_coneComparison_op (p : K ⟶ C.obj.op) (x : D.obj.op _⦋0⦌)
    (e : Edge x ((opFunctor.map F.hom).app _ ((opFunctor.map G.hom).app _ x)))
    (he : HomotopyCategory.homMk e.unop =
      (homotopyCategoryMap₂ adj.counit).toNatTrans.app
        (HomotopyCategory.mk (D.obj.opObjEquiv x))) :
    IsIso (coneComparison (opFunctor.map F.hom) p ((opFunctor.map G.hom).app _ x) e) := by
  obtain ⟨J, hJ⟩ := homotopyClass₂_surjective (f := G ≫ F) (g := 𝟙 D) adj.counit
  have h : HomotopyCategory.homMk e.unop =
      HomotopyCategory.homMk (J.component (D.obj.opObjEquiv x)) := by
    rw [he, ← hJ]
    -- The value of `𝟙 D` at a vertex `y` is `y`, and that of `G ≫ F` is the value of `F` at `G y`,
    -- by definition.
    exact homotopyCategoryMap₂_homotopyClass₂_app (f := G ≫ F) (g := 𝟙 D) J _
  have h' : HomotopyCategory.homMk e = HomotopyCategory.homMk (J.op.component x) :=
    (congrArg HomotopyCategory.homMk (Edge.op_unop e)).symm.trans
      ((HomotopyCategory.homMk_op_congr h).trans
        (congrArg HomotopyCategory.homMk (Homotopy.component_op J x).symm))
  rw [coneComparison_congr _ _ _ h']
  exact adj.isIso_coneComparison_op_of_homotopyClass₂_eq_counit J hJ p x

end bicategory

end CategoryTheory.Bicategory.Adjunction

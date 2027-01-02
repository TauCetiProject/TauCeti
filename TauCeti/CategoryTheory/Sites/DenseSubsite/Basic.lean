/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Ulift

import TauCeti.CategoryTheory.Sites.Sieves.Basic

/-!
# Sheaves along cover-dense functors

This file collects facts about a functor `G : C ⥤ D` that is cover dense for a Grothendieck
topology `K` on `D`. Morphisms from presheaves to sheaves on `D` are determined by their
components at the objects `G.obj Y`, and precomposing `G` with an essentially surjective
functor, such as the inverse of the equivalence between an essentially small category and its
small model, keeps it cover dense. To prove that `G` is cover dense, it suffices to give, for every
object of `D`, a covering family by objects in the image of `G`.

When `G` is moreover locally full, a sheaf is the right Kan extension of its restriction along `G`.

Let `G : C ⥤ D` be locally full and cover dense for a Grothendieck topology `K` on `D`.
A sheaf `ℱ` on `D`, with the identity as counit, is the pointwise right Kan extension of
its restriction `G.op ⋙ ℱ` along `G.op`. For every object `X` of `D`, the value
`ℱ.obj (op X)` is the limit of the values `ℱ.obj (op (G.obj Y))` over the arrows
`G.obj Y ⟶ X`, with the restriction maps of `ℱ` as the legs. No topology on `C`, local
faithfulness of `G`, or completeness assumption on the value category is needed.

For the inclusion of a basis of a topological space into its opens, this says that a sheaf is
determined on every open `V` by its values on the basic opens contained in `V`: it is the
adaptedness of `TopCat.Presheaf.IsAdapted` for every sheaf.

## Main results

* `CategoryTheory.Functor.isCoverDense_of_exists_ofArrows_mem`: a functor `G : C ⥤ D` is cover
  dense if every object of `D` has a covering family by objects in the image of `G`.
* `CategoryTheory.Functor.IsCoverDense.hom_ext`: morphisms from a presheaf to a sheaf that agree
  at the objects `G.obj Y` are equal.
* `CategoryTheory.Functor.IsCoverDense.comp_of_essSurj`: precomposing a cover-dense functor with an
  essentially surjective functor gives a cover-dense functor.
* `CategoryTheory.Functor.IsCoverDense.isRightKanExtension`: a sheaf, with the identity as
  counit, is a right Kan extension of its restriction along a locally full, cover-dense functor.
* `CategoryTheory.Functor.IsCoverDense.isPointwiseRightKanExtension`: this extension is pointwise.
* `CategoryTheory.Functor.IsCoverDense.isIso_ranAdjunction_unit_app`: when restriction admits
  a right Kan extension functor, its adjunction unit is an isomorphism at a sheaf.
* `CategoryTheory.Functor.IsDenseSubsite.sheafEquivFunctorIso`: when restriction along a dense
  subsite is an equivalence of categories of sheaves, the extension of a sheaf restricts to it.

## References

* P. T. Johnstone, *Sketches of an Elephant*, C2.2, the comparison lemma. The gluing of
  morphisms used here is Mathlib's `CategoryTheory.Functor.IsCoverDense.restrictHomEquivHom`.
-/

public section

universe w w' v₁ v₂ u₁ u₂

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (G : C ⥤ D)
  (K : GrothendieckTopology D)

/-- A functor `G : C ⥤ D` is cover-dense if every object of `D` has a covering family by objects in
the image of `G`. -/
theorem isCoverDense_of_exists_ofArrows_mem
    (hG : ∀ X : D, ∃ (ι : Type*) (U : ι → C) (f : ∀ i, G.obj (U i) ⟶ X),
      Sieve.ofArrows _ f ∈ K X) : G.IsCoverDense K where
  is_cover X :=
    have ⟨_, _, f, hf⟩ := hG X
    K.superset_covering (Sieve.ofArrows_le_iff.2 fun i ↦ Presieve.in_coverByImage _ (f i)) hf

end CategoryTheory.Functor

namespace CategoryTheory.Functor.IsCoverDense

section

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (G : C ⥤ D)
  {K : GrothendieckTopology D} [G.IsCoverDense K]

/-- Two morphisms from a presheaf to a sheaf along a cover-dense functor `G` are equal when their
components at the objects `G.obj Y` are equal. -/
theorem hom_ext {A : Type w} [Category.{w'} A] {ℱ : Dᵒᵖ ⥤ A} {ℱ' : Sheaf K A} {f g : ℱ ⟶ ℱ'.obj}
    (h : ∀ Y : C, f.app (op (G.obj Y)) = g.app (op (G.obj Y))) : f = g := by
  ext X : 2
  refine Presheaf.IsSheaf.hom_ext ℱ'.property
    (⟨_, G.is_cover_of_isCoverDense K X.unop⟩ : K.Cover X.unop) _ _ fun I ↦ ?_
  obtain ⟨s⟩ := I.hf
  rw [← s.fac, op_comp, Functor.map_comp, ← f.naturality_assoc, ← g.naturality_assoc, h]

/-- Precomposing a cover-dense functor with an essentially surjective functor gives a cover-dense
functor. -/
instance comp_of_essSurj {E : Type*} [Category* E] (F : E ⥤ C) [F.EssSurj] :
    (F ⋙ G).IsCoverDense K where
  is_cover X := by
    refine K.superset_covering (S := Sieve.coverByImage G X) (fun Z k hk ↦ ?_)
      (G.is_cover_of_isCoverDense K X)
    obtain ⟨s⟩ := hk
    exact ⟨{
      obj := F.objPreimage s.obj
      lift := s.lift ≫ G.map (F.objObjPreimageIso s.obj).inv
      map := G.map (F.objObjPreimageIso s.obj).hom ≫ s.map
      fac := by simp [← G.map_comp_assoc] }⟩

end

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (G : C ⥤ D)
  (K : GrothendieckTopology D) {A : Type w} [Category.{w'} A]
  [G.IsCoverDense K] [G.IsLocallyFull K]

/-- A sheaf `ℱ`, with the identity as counit, is a right Kan extension of its restriction
along a locally full, cover-dense functor. -/
theorem isRightKanExtension (ℱ : Sheaf K A) :
    ℱ.obj.IsRightKanExtension (𝟙 (G.op ⋙ ℱ.obj)) := by
  refine ⟨⟨IsTerminal.ofUniqueHom (fun E ↦ CostructuredArrow.homMk
    (sheafHom E.hom) (by simp [sheafHom_restrict_eq])) ?_⟩⟩
  intro E f
  apply CostructuredArrow.hom_ext
  rw [← sheafHom_eq G f.left]
  congr 1
  simpa using CostructuredArrow.w f

/-- A sheaf is the pointwise right Kan extension of its restriction along a locally full,
cover-dense functor. For every object `X` of `D`, its restriction maps exhibit `ℱ.obj (op X)`
as the limit of the values `ℱ.obj (op (G.obj Y))` over the arrows `G.obj Y ⟶ X`.
This holds without any completeness assumption on the value category. -/
noncomputable def isPointwiseRightKanExtension (ℱ : Sheaf K A) :
    (RightExtension.mk ℱ.obj (𝟙 (G.op ⋙ ℱ.obj))).IsPointwiseRightKanExtension := by
  intro Y
  apply coyonedaJointlyReflectsLimits
  intro X
  -- Lift hom sets to a universe large enough for the comma-category limits. The hom functors
  -- and universe lift preserve the sheaf condition and jointly reflect the desired limit.
  let U := uliftFunctor.{max u₁ v₁ v₂, w'}
  let F : Sheaf K (Type (max u₁ v₁ v₂ w')) :=
    ⟨ℱ.obj ⋙ coyoneda.obj X ⋙ U,
      Presheaf.isSheaf_comp_of_isSheaf K ℱ.obj _ ℱ.property⟩
  haveI := isRightKanExtension G K F
  let h := isPointwiseRightKanExtensionOfIsRightKanExtension F.obj
    (𝟙 (G.op ⋙ F.obj)) Y
  apply isLimitOfReflects U
  exact IsLimit.ofIsoLimit h (Cone.ext (Iso.refl _) (by
    intro j
    simp [F, U, RightExtension.coneAt]))

/-- When restriction along a locally full, cover-dense functor admits a right Kan extension
functor, the unit of that adjunction is an isomorphism at every sheaf. -/
theorem isIso_ranAdjunction_unit_app [∀ F : Cᵒᵖ ⥤ A, G.op.HasRightKanExtension F]
    (ℱ : Sheaf K A) : IsIso ((G.op.ranAdjunction A).unit.app ℱ.obj) :=
  (G.op.isIso_ranAdjunction_unit_app_iff ℱ.obj).mpr (isRightKanExtension G K ℱ)

end CategoryTheory.Functor.IsCoverDense

namespace CategoryTheory.Functor.IsDenseSubsite

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (G : C ⥤ D) {A : Type w}
  [Category.{w'} A] [G.IsDenseSubsite J K] [(G.sheafPushforwardContinuous A J K).IsEquivalence]

/-- If restriction along a dense subsite `G : (C, J) ⥤ (D, K)` is an equivalence of categories of
sheaves, the extension of a sheaf `P` on `C` to `D` restricts to `P`. -/
noncomputable def sheafEquivFunctorIso (P : Sheaf J A) :
    G.op ⋙ ((sheafEquiv J K G A).functor.obj P).obj ≅ P.obj :=
  (sheafToPresheaf _ _).mapIso ((sheafEquiv J K G A).unitIso.symm.app P)

/-- The morphism from the restriction of the extension of `P` to `P` is the inverse of the unit of
the equivalence `sheafEquiv`. -/
theorem sheafEquivFunctorIso_hom (P : Sheaf J A) :
    (sheafEquivFunctorIso (K := K) G P).hom = ((sheafEquiv J K G A).unitIso.inv.app P).hom :=
  (rfl)

/-- The morphism from `P` to the restriction of its extension is the unit of the equivalence
`sheafEquiv`. -/
theorem sheafEquivFunctorIso_inv (P : Sheaf J A) :
    (sheafEquivFunctorIso (K := K) G P).inv = ((sheafEquiv J K G A).unitIso.hom.app P).hom :=
  (rfl)

/-- The isomorphism `sheafEquivFunctorIso` is natural: the extension of a morphism of sheaves `φ`
restricts to `φ`. -/
@[reassoc]
theorem sheafEquivFunctorIso_hom_naturality {P P' : Sheaf J A} (φ : P ⟶ P') :
    whiskerLeft G.op ((sheafEquiv J K G A).functor.map φ).hom ≫
        (sheafEquivFunctorIso (K := K) G P').hom =
      (sheafEquivFunctorIso (K := K) G P).hom ≫ φ.hom :=
  congr($((sheafEquiv J K G A).unitIso.inv.naturality φ).hom)

end CategoryTheory.Functor.IsDenseSubsite

end

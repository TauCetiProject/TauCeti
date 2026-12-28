/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Sites.Limits

/-!
# Left exactness of left Kan extensions along representably flat functors

For a representably flat functor `F`, the categories computing `Lan F.op` pointwise are filtered.
If their colimit functors preserve finite limits, then so does `Lan F.op`. This version allows
the source, target and coefficient categories to have different universe levels, as needed
for presheaves on the étale and pro-étale sites of a scheme. The evaluation isomorphism and the
finite-limit theorem generalize Mathlib's `CategoryTheory.lanEvaluationIsoColim` and
`CategoryTheory.lan_preservesFiniteLimits_of_flat`, respectively.

Consequently, the inverse image of sheaves along a continuous representably flat functor preserves
finite limits when sheafification on the target site is left exact
(`CategoryTheory.Functor.preservesFiniteLimits_sheafPullback_of_representablyFlat`). Unlike
Mathlib's `CategoryTheory.Functor.sheafPullbackConstruction.preservesFiniteLimits`, this needs
neither sheafification on the source site nor left exactness of the left Kan extension as a
hypothesis.
-/

public section

open CategoryTheory CategoryTheory.Limits
universe u v u' v' w w'
namespace CategoryTheory.Functor
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
variable {A : Type w} [Category.{w'} A]

/-- Evaluation of a pointwise left Kan extension is naturally isomorphic to the colimit
over costructured arrows, including when the source and target are in different universes. -/
noncomputable def lanEvaluationIsoColimOfHasColimits (F : C ⥤ D) (X : D)
    [∀ X : D, HasColimitsOfShape (CostructuredArrow F X) A] :
    F.lan ⋙ (evaluation D A).obj X ≅
      (Functor.whiskeringLeft _ _ A).obj (CostructuredArrow.proj F X) ⋙ colim :=
  NatIso.ofComponents (fun G =>
    IsColimit.coconePointUniqueUpToIso
      (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G X)
      (colimit.isColimit _)) (fun {G₁ G₂} φ => by
    apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G₁ X).hom_ext
    intro T
    have h (G : C ⥤ A) :
        ((F.lanUnit.app G).app T.left ≫ (F.lan.obj G).map T.hom) ≫
          (IsColimit.coconePointUniqueUpToIso
            (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G X)
              (colimit.isColimit _)).hom =
        colimit.ι (CostructuredArrow.proj F X ⋙ G) T :=
      IsColimit.comp_coconePointUniqueUpToIso_hom
        (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G X)
        (colimit.isColimit _) T
    have h' : φ.app T.left ≫ (F.lanUnit.app G₂).app T.left =
        (F.lanUnit.app G₁).app T.left ≫ (F.lan.map φ).app (F.obj T.left) := by
      simpa only [Functor.id_map, Functor.comp_map, NatTrans.comp_app, whiskeringLeft_obj_map,
        whiskerLeft_app] using congr_app (F.lanUnit.naturality φ) T.left
    -- The pointwise Kan cocone leg is the unit at `T.left` followed by the image of `T.hom`.
    -- Write it using the Lan functor and express the colimit functor's map as `colimMap`.
    change ((F.lanUnit.app G₁).app T.left ≫ (F.lan.obj G₁).map T.hom) ≫
        (F.lan.map φ).app X ≫ _ =
      ((F.lanUnit.app G₁).app T.left ≫ (F.lan.obj G₁).map T.hom) ≫ _ ≫ colimMap _
    rw [← Category.assoc (f := (F.lanUnit.app G₁).app T.left ≫
      (F.lan.obj G₁).map T.hom) (h := colimMap _), h G₁, ι_colimMap]
    have hLeg : ((F.lanUnit.app G₁).app T.left ≫ (F.lan.obj G₁).map T.hom) ≫
        (F.lan.map φ).app X =
      φ.app T.left ≫ (F.lanUnit.app G₂).app T.left ≫ (F.lan.obj G₂).map T.hom := by
      simp only [Category.assoc, NatTrans.naturality, ← reassoc_of% h']
    calc
      _ = φ.app T.left ≫
          (((F.lanUnit.app G₂).app T.left ≫ (F.lan.obj G₂).map T.hom) ≫ _) := by
        simpa only [Category.assoc] using congrArg (· ≫ _) hLeg
      _ = _ := by
        rw [h G₂]
        rfl)

/-- The evaluation comparison sends a pointwise Kan cocone leg to the corresponding
colimit inclusion. -/
@[reassoc (attr := simp)]
theorem lanEvaluationIsoColimOfHasColimits_hom_app_ι (F : C ⥤ D) (X : D)
    [∀ X : D, HasColimitsOfShape (CostructuredArrow F X) A]
    (G : C ⥤ A) (T : CostructuredArrow F X) :
    (F.lanUnit.app G).app T.left ≫ (F.lan.obj G).map T.hom ≫
      (lanEvaluationIsoColimOfHasColimits F X).hom.app G =
        colimit.ι (CostructuredArrow.proj F X ⋙ G) T := by
  rw [← Category.assoc]
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G X) (colimit.isColimit _) T

/-- The inverse evaluation comparison sends a colimit inclusion to the pointwise Kan
cocone leg given by the unit and the costructured arrow. -/
@[reassoc (attr := simp)]
theorem lanEvaluationIsoColimOfHasColimits_inv_app_ι (F : C ⥤ D) (X : D)
    [∀ X : D, HasColimitsOfShape (CostructuredArrow F X) A]
    (G : C ⥤ A) (T : CostructuredArrow F X) :
    colimit.ι (CostructuredArrow.proj F X ⋙ G) T ≫
      (lanEvaluationIsoColimOfHasColimits F X).inv.app G =
        (F.lanUnit.app G).app T.left ≫ (F.lan.obj G).map T.hom := by
  exact IsColimit.comp_coconePointUniqueUpToIso_inv
    (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G X) (colimit.isColimit _) T

/-- Left Kan extension of presheaves along a representably flat functor preserves finite
limits when the colimits computing the extension are exact. -/
theorem lanOp_preservesFiniteLimits_of_representablyFlat (F : C ⥤ D) [RepresentablyFlat F]
    [∀ X : Dᵒᵖ, HasColimitsOfShape (CostructuredArrow F.op X) A] [HasFiniteLimits A]
    [∀ (X : Dᵒᵖ) [IsFiltered (CostructuredArrow F.op X)],
      HasExactColimitsOfShape (CostructuredArrow F.op X) A] :
    PreservesFiniteLimits (F.op.lan : (Cᵒᵖ ⥤ A) ⥤ Dᵒᵖ ⥤ A) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{max u v'}
  intro J _ _
  apply preservesLimitsOfShape_of_evaluation (F.op.lan : (Cᵒᵖ ⥤ A) ⥤ Dᵒᵖ ⥤ A) J
  intro X
  have : IsFiltered (CostructuredArrow F.op X) :=
    IsFiltered.of_equivalence (structuredArrowOpEquivalence F (Opposite.unop X))
  exact preservesLimitsOfShape_of_natIso (lanEvaluationIsoColimOfHasColimits _ _).symm

/-- The inverse image of sheaves along a continuous representably flat functor `F` preserves
finite limits, when the colimits computing the left Kan extension along `F` exist and are exact
and sheafification on the target site is left exact. -/
theorem preservesFiniteLimits_sheafPullback_of_representablyFlat (F : C ⥤ D) [RepresentablyFlat F]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) [F.IsContinuous J K]
    [(F.sheafPushforwardContinuous A J K).IsRightAdjoint]
    [∀ X : Dᵒᵖ, HasColimitsOfShape (CostructuredArrow F.op X) A] [HasFiniteLimits A]
    [∀ (X : Dᵒᵖ) [IsFiltered (CostructuredArrow F.op X)],
      HasExactColimitsOfShape (CostructuredArrow F.op X) A]
    [HasSheafify K A] :
    PreservesFiniteLimits (F.sheafPullback A J K) := by
  -- The inverse image is sheafification of the left Kan extension of the underlying presheaf.
  have := lanOp_preservesFiniteLimits_of_representablyFlat (A := A) F
  have : PreservesFiniteLimits (sheafPullbackConstruction.sheafPullback F A J K) :=
    comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_natIso (sheafPullbackConstruction.sheafPullbackIso F A J K).symm

end CategoryTheory.Functor

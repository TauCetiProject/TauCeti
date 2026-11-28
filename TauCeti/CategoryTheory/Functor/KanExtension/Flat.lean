/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Left exactness of left Kan extensions along representably flat functors

For a representably flat functor `F`, the categories computing `Lan F.op` pointwise are filtered.
If their colimit functors preserve finite limits, then so does `Lan F.op`. This version allows
the source, target and coefficient categories to have different universe levels, as needed
for presheaves on the étale and pro-étale sites of a scheme.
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
    have h' := congr_app (F.lanUnit.naturality φ) T.left
    change φ.app T.left ≫ (F.lanUnit.app G₂).app T.left =
      (F.lanUnit.app G₁).app T.left ≫ (F.lan.map φ).app (F.obj T.left) at h'
    change ((F.lanUnit.app G₁).app T.left ≫ (F.lan.obj G₁).map T.hom) ≫
        (F.lan.map φ).app X ≫ _ =
      ((F.lanUnit.app G₁).app T.left ≫ (F.lan.obj G₁).map T.hom) ≫ _ ≫ colimMap _
    rw [← Category.assoc (f := (F.lanUnit.app G₁).app T.left ≫
      (F.lan.obj G₁).map T.hom) (h := colimMap _), h G₁, ι_colimMap]
    simp only [Category.assoc]
    rw [NatTrans.naturality_assoc, ← reassoc_of% h']
    rw [← Category.assoc ((F.lanUnit.app G₂).app T.left), h G₂]
    rfl)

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
end CategoryTheory.Functor

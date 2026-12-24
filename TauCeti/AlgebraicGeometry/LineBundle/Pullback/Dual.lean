/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

/-!
# Pullback of the dual of a line bundle

For a morphism of schemes `f : X ⟶ Y` and a line bundle `L` on `Y`, the pullback of the dual
line bundle `L^∨ = 𝓗om(L, 𝒪_Y)` is the dual of the pullback: `f^*(L^∨) ≅ (f^* L)^∨`
(`InvertibleSheaf.pullbackDualIso`). A line bundle is a finite locally free sheaf, and its dual
as a line bundle is its dual as a finite locally free sheaf, so the comparison is the
internal-Hom base-change comparison `FiniteLocallyFreeSheaf.pullbackDualIso`.

Together with `InvertibleSheaf.pullbackTensorProductIso`, this computes the pullback of a line
bundle assembled from tensor products and duals, such as a canonical line twisted by the dual of
the ideal sheaf of an effective Cartier divisor.

The tensor and dual comparisons identify the pullback of `twistedToUnit A B a` with
the twist of the pulled-back map. The pulled-back twist is monic when the pulled-back map is monic.

## References

* The Stacks Project, Tag 0C6I (base change for sheaf Hom).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed
open Functor.OplaxMonoidal

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (L : InvertibleSheaf Y)

/-- The underlying sheaf of the pullback of `L^∨` is the pullback of the dual of `L` regarded as a
finite locally free sheaf. -/
private lemma pullback_dual_obj :
    ((pullback f).obj (dual L)).obj =
      ((FiniteLocallyFreeSheaf.pullback f).obj
        (FiniteLocallyFreeSheaf.dual ((toFiniteLocallyFree Y).obj L))).obj := by
  rw [pullback_obj_obj, dual_obj, FiniteLocallyFreeSheaf.pullback_obj_obj,
    FiniteLocallyFreeSheaf.dual_obj]
  rfl

/-- The underlying sheaf of the dual of `f^* L` is the dual of `f^* L` regarded as a finite locally
free sheaf. -/
private lemma dual_pullback_obj :
    (FiniteLocallyFreeSheaf.dual
        ((FiniteLocallyFreeSheaf.pullback f).obj ((toFiniteLocallyFree Y).obj L))).obj =
      (dual ((pullback f).obj L)).obj := by
  rw [dual_obj, pullback_obj_obj, FiniteLocallyFreeSheaf.dual_obj,
    FiniteLocallyFreeSheaf.pullback_obj_obj]
  rfl

/-- **Pullback commutes with duals of line bundles**: `f^*(L^∨) ≅ (f^* L)^∨`. It is the
internal-Hom base-change comparison of `L` as a finite locally free sheaf
(`FiniteLocallyFreeSheaf.pullbackDualIso`). -/
def pullbackDualIso : (pullback f).obj (dual L) ≅ dual ((pullback f).obj L) :=
  ObjectProperty.isoMk _ <|
    eqToIso (pullback_dual_obj f L) ≪≫
      (ObjectProperty.ι _).mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso f ((toFiniteLocallyFree Y).obj L)) ≪≫
      eqToIso (dual_pullback_obj f L)

/-- On underlying sheaves, the forward map of `pullbackDualIso` is that of the finite locally
free comparison `FiniteLocallyFreeSheaf.pullbackDualIso`. -/
@[simp]
lemma pullbackDualIso_hom_hom :
    (pullbackDualIso f L).hom.hom =
      eqToHom (by
          rw [pullback_obj_obj, dual_obj, FiniteLocallyFreeSheaf.pullback_obj_obj,
            FiniteLocallyFreeSheaf.dual_obj]
          rfl) ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f ((toFiniteLocallyFree Y).obj L)).hom.hom ≫
        eqToHom (by
          rw [dual_obj, pullback_obj_obj, FiniteLocallyFreeSheaf.dual_obj,
            FiniteLocallyFreeSheaf.pullback_obj_obj]
          rfl) :=
  (rfl)

/-- On underlying sheaves, the inverse map of `pullbackDualIso` is that of the finite locally
free comparison `FiniteLocallyFreeSheaf.pullbackDualIso`. -/
@[simp]
lemma pullbackDualIso_inv_hom :
    (pullbackDualIso f L).inv.hom =
      eqToHom (by
          rw [dual_obj, pullback_obj_obj, FiniteLocallyFreeSheaf.dual_obj,
            FiniteLocallyFreeSheaf.pullback_obj_obj]
          rfl) ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f ((toFiniteLocallyFree Y).obj L)).inv.hom ≫
        eqToHom (by
          rw [pullback_obj_obj, dual_obj, FiniteLocallyFreeSheaf.pullback_obj_obj,
            FiniteLocallyFreeSheaf.dual_obj]
          rfl) :=
  (rfl)

/-- The pullback of the tensor with the target dual is the tensor of the pulled-back
source with the dual of the pulled-back target. -/
def pullbackTwistedToUnitSourceIso (A : InvertibleSheaf Y) (f : X ⟶ Y) (B : InvertibleSheaf Y) :
    (Scheme.Modules.pullback f).obj (tensorProduct A B.dual).obj ≅
      (tensorProduct ((pullback f).obj A) ((pullback f).obj B).dual).obj :=
  (eqToIso (pullback_obj_obj f (tensorProduct A B.dual))).symm ≪≫
    (SheafOfModules.isInvertible X).ι.mapIso
      (pullbackTensorProductIso f A B.dual ≪≫
        tensorProductCongrRight (L := (pullback f).obj A) (pullbackDualIso f B))

section TwistedToUnit

variable (B : InvertibleSheaf Y)

local notation "G" => Scheme.Modules.pullback f
local notation "B'" => Functor.obj (pullback f) B

private theorem pullbackInternalDualComparison_transport {M N : Y.Modules} (h : M = N)
    {D E : X.Modules}
    (sM : D = (G).obj ((ihom M).obj (𝟙_ Y.Modules)))
    (sN : D = (G).obj ((ihom N).obj (𝟙_ Y.Modules)))
    (tM : (ihom ((G).obj M)).obj (𝟙_ X.Modules) = E)
    (tN : (ihom ((G).obj N)).obj (𝟙_ X.Modules) = E) :
    eqToHom sM ≫ f.pullbackInternalDualComparison M ≫ eqToHom tM =
      eqToHom sN ≫ f.pullbackInternalDualComparison N ≫ eqToHom tN := by
  subst N
  rfl

private theorem pullbackDualIso_hom_modules :
    eqToHom (pullback_obj_obj f B.dual).symm ≫ (pullbackDualIso f B).hom.hom =
      (G).map (eqToHom (InvertibleSheaf.dual_obj B)) ≫
        f.pullbackInternalDualComparison B.obj ≫
        eqToHom ((congrArg (fun M : X.Modules ↦ (ihom M).obj (𝟙_ X.Modules))
          (pullback_obj_obj f B).symm).trans (InvertibleSheaf.dual_obj (B')).symm) := by
  rw [eqToHom_map G (InvertibleSheaf.dual_obj B)]
  simp only [pullbackDualIso_hom_hom, FiniteLocallyFreeSheaf.pullbackDualIso_hom_hom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  simp only [← reassoc_of% Scheme.Hom.pullbackInternalDualComparison_def]
  exact pullbackInternalDualComparison_transport f
    (ObjectProperty.ιOfLE_obj_obj _ B) _ _ _ _

private theorem evaluation_pullback_transport (M : Y.Modules)
    {D : Y.Modules} {M' D' : X.Modules}
    (hD : D = (ihom M).obj (𝟙_ Y.Modules))
    (hM' : M' = (G).obj M) (hD' : D' = (ihom M').obj (𝟙_ X.Modules)) :
    δ (G) M D ≫
      (eqToHom hM'.symm ⊗ₘ
        ((G).map (eqToHom hD) ≫
          f.pullbackInternalDualComparison M ≫
          eqToHom ((congrArg (fun T : X.Modules ↦ (ihom T).obj (𝟙_ X.Modules))
            hM'.symm).trans hD'.symm))) ≫
      eqToHom (congrArg (M' ⊗ ·) hD') ≫ (ihom.ev M').app (𝟙_ X.Modules) =
    (G).map (eqToHom (congrArg (M ⊗ ·) hD) ≫ (ihom.ev M).app (𝟙_ Y.Modules)) ≫
      (Scheme.Modules.pullbackObjUnitIso f).hom := by
  subst D M' D'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id,
    id_tensorHom]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp]
  simpa only [id_tensorHom] using f.pullbackInternalDualComparison_evaluation M

/-- Evaluation of a pulled-back line bundle and its dual is pullback of evaluation,
through the tensor and unit comparisons. -/
@[reassoc]
theorem evaluationDualIso_pullback :
    δ (G) B.obj B.dual.obj ≫
        (eqToHom (pullback_obj_obj f B).symm ⊗ₘ
          (eqToHom (pullback_obj_obj f B.dual).symm ≫ (pullbackDualIso f B).hom.hom)) ≫
        (evaluationDualIso (B')).hom =
      (G).map (evaluationDualIso B).hom ≫ (Scheme.Modules.pullbackObjUnitIso f).hom := by
  rw [pullbackDualIso_hom_modules]
  simp only [evaluationDualIso_hom, evaluationDualIsoSheaf_hom, eqToIso.hom]
  exact evaluation_pullback_transport f B.obj (InvertibleSheaf.dual_obj B)
    (pullback_obj_obj f B) (InvertibleSheaf.dual_obj (B'))

end TwistedToUnit

/-- The monoidal evaluation of a pulled-back line bundle agrees with the pullback of evaluation
through the tensor, dual, and unit comparisons. -/
@[reassoc]
theorem tensorDualUnitIso_pullback (D : InvertibleSheaf Y) :
    δ (pullback f) D D.dual ≫ ((pullback f).obj D ◁ (pullbackDualIso f D).hom) ≫
        (tensorDualUnitIso ((pullback f).obj D)).hom =
      (pullback f).map (tensorDualUnitIso D).hom ≫ η (pullback f) := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, tensorDualUnitIso_hom_hom,
    pullback_δ_hom, pullback_map, pullback_η_hom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  -- The underlying whisker is the module whisker in the evaluation comparison.
  change eqToHom _ ≫ δ (Scheme.Modules.pullback f) D.obj D.dual.obj ≫
      (eqToHom (pullback_obj_obj f D).symm ⊗ₘ eqToHom (pullback_obj_obj f D.dual).symm) ≫
      (((pullback f).obj D).obj ◁ (pullbackDualIso f D).hom.hom) ≫
      (evaluationDualIso ((pullback f).obj D)).hom = _
  rw [tensorHom_comp_whiskerLeft_assoc, evaluationDualIso_pullback]

/-- The twist comparison on underlying modules is the tensor comparison followed by the
pullback comparison for the dual of the target. -/
@[reassoc]
theorem pullbackTwistedToUnitSourceIso_hom_comp_tensorProductObjIso_hom
    (A : InvertibleSheaf Y) (f : X ⟶ Y) (B : InvertibleSheaf Y) :
    (pullbackTwistedToUnitSourceIso A f B).hom ≫
      (tensorProductObjIso ((pullback f).obj A) ((pullback f).obj B).dual).hom =
      (Scheme.Modules.pullback f).map (tensorProductObjIso A B.dual).hom ≫
        δ (Scheme.Modules.pullback f) A.obj B.dual.obj ≫
        (eqToHom (pullback_obj_obj f A).symm ⊗ₘ
          (eqToHom (pullback_obj_obj f B.dual).symm ≫ (pullbackDualIso f B).hom.hom)) := by
  simp only [pullbackTwistedToUnitSourceIso, Iso.trans_hom, Iso.symm_hom, eqToIso.inv,
    CategoryTheory.Functor.mapIso_hom, ObjectProperty.ι_map,
    ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
    tensorProductCongrRight_hom_hom_comp_tensorProductObjIso_hom,
    pullbackTensorProductIso_hom_hom_comp_tensorProductObjIso_hom_assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    tensorHom_comp_whiskerLeft]

/-- Pulling back a twist is the twist of the pullback, through the tensor and dual comparisons. -/
theorem pullback_map_twistedToUnit_eq (A : InvertibleSheaf Y) (f : X ⟶ Y) (B : InvertibleSheaf Y)
    (a : A.obj ⟶ B.obj) :
    (pullbackTwistedToUnitSourceIso A f B).hom ≫
      twistedToUnit ((pullback f).obj A) ((pullback f).obj B)
        (((pullback f).map (ObjectProperty.homMk a : A ⟶ B)).hom) =
    (Scheme.Modules.pullback f).map (twistedToUnit A B a) ≫
      (Scheme.Modules.pullbackObjUnitIso f).hom := by
  simp only [twistedToUnit_def, CategoryTheory.Functor.map_comp, Category.assoc,
    pullbackTwistedToUnitSourceIso_hom_comp_tensorProductObjIso_hom_assoc, pullback_map,
    ObjectProperty.homMk_hom]
  rw [← evaluationDualIso_pullback f B, ← δ_natural_left_assoc]
  simp only [tensorHom_comp_whiskerRight_assoc, whiskerRight_comp_tensorHom_assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The pullback of a twisted functional is monic if the pulled-back morphism is monic. -/
theorem mono_pullback_map_twistedToUnit (A : InvertibleSheaf Y) (f : X ⟶ Y) (B : InvertibleSheaf Y)
    (a : A.obj ⟶ B.obj) [ha : Mono ((Scheme.Modules.pullback f).map a)] :
    Mono ((Scheme.Modules.pullback f).map (twistedToUnit A B a)) := by
  have hpull : Mono (((pullback f).map (ObjectProperty.homMk a : A ⟶ B)).hom) := by
    rw [pullback_map, ObjectProperty.homMk_hom]
    exact mono_comp' (IsIso.mono_of_iso _) (mono_comp' ha (IsIso.mono_of_iso _))
  have htwist := (mono_twistedToUnit_iff _ _ _).mpr hpull
  have h := mono_comp' (IsIso.mono_of_iso (pullbackTwistedToUnitSourceIso A f B).hom) htwist
  rw [pullback_map_twistedToUnit_eq] at h
  exact mono_of_mono _ (Scheme.Modules.pullbackObjUnitIso f).hom

end

end TauCeti.AlgebraicGeometry.InvertibleSheaf

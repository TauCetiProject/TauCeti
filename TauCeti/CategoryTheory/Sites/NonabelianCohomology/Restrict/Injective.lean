/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Restrict.Basic
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.CoverDense
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

/-!
# Injectivity of restriction of torsor classes

For a continuous, cocontinuous, representably flat functor, an equivariant map
of restricted torsors extends to a morphism of the original torsors.
-/

public noncomputable section

open CategoryTheory Opposite

universe v v₁ v₂ u₁ u₂

namespace CategoryTheory.Sheaf

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {F : C ⥤ D} [hContinuous : F.IsContinuous J K] [hCocontinuous : F.IsCocontinuous J K]
  {G : Sheaf K GrpCat.{v}} {P Q : Torsor G}
  (α : P.restrict J F ⟶ Q.restrict J F)

private abbrev basisApp (U : C) (p : P.sheaf.obj.obj (op (F.obj U))) :
    Q.sheaf.obj.obj (op (F.obj U)) :=
  α.hom.hom.app (op U) p

private lemma basisApp_smul (U : C) (a : G.obj.obj (op (F.obj U)))
    (p : P.sheaf.obj.obj (op (F.obj U))) :
    basisApp α U (a • p) = a • basisApp α U p :=
  α.map_smul (op U) a p

private lemma basisApp_naturality {U V : C} (f : U ⟶ V)
    (p : P.sheaf.obj.obj (op (F.obj V))) :
    Q.sheaf.obj.map (F.map f).op (basisApp α V p) =
      basisApp α U (P.sheaf.obj.map (F.map f).op p) :=
  (NatTrans.naturality_apply α.hom.hom f.op p).symm

private abbrev hasBasisSection (P : Torsor G) (F : C ⥤ D) : ObjectProperty D :=
  fun Y ↦ ∃ U : C, Nonempty (Y ⟶ F.obj U) ∧ Nonempty (P.sheaf.obj.obj (op (F.obj U)))

include hContinuous hCocontinuous in
private lemma hasBasisSection_isCoverDense [RepresentablyFlat F] :
    (hasBasisSection P F).ι.IsCoverDense K where
  is_cover Y := by
    obtain ⟨t⟩ := IsCofiltered.nonempty (C := StructuredArrow Y F)
    have h := (CoverPreserving.of_isContinuous (F := F) (J := J) (K := K)).cover_preserve
      ((P.restrict J F).coversTop t.right)
    refine K.superset_covering ?_ (K.pullback_stable t.hom h)
    rintro Z g ⟨U, f, a, ⟨⟨V, ⟨p⟩⟩, ⟨b⟩⟩, -⟩
    exact ⟨⟨⟨Z, ⟨V, ⟨a ≫ F.map b⟩, ⟨p⟩⟩⟩, 𝟙 Z, g, Category.id_comp g⟩⟩

private def localApp {Y : D} {U : C} (f : Y ⟶ F.obj U)
    (p : P.sheaf.obj.obj (op (F.obj U))) :
    P.sheaf.obj.obj (op Y) → Q.sheaf.obj.obj (op Y) :=
  P.translate (P.sheaf.obj.map f.op p) (Q.sheaf.obj.map f.op (basisApp α U p))

private lemma localApp_comp {Y : D} {U V : C} (f : Y ⟶ F.obj U) (g : U ⟶ V)
    (p : P.sheaf.obj.obj (op (F.obj V))) :
    localApp α (f ≫ F.map g) p = localApp α f (P.sheaf.obj.map (F.map g).op p) := by
  simp only [localApp, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  rw [basisApp_naturality]

private lemma localApp_eq [RepresentablyFlat F] {Y : D} {U V : C}
    (f : Y ⟶ F.obj U) (g : Y ⟶ F.obj V)
    (p : P.sheaf.obj.obj (op (F.obj U))) (q : P.sheaf.obj.obj (op (F.obj V))) :
    localApp α f p = localApp α g q := by
  obtain ⟨W, a, b, -⟩ := IsCofilteredOrEmpty.cone_objs
    (StructuredArrow.mk f) (StructuredArrow.mk g)
  have ha : W.hom ≫ F.map a.right = f := StructuredArrow.w a
  have hb : W.hom ≫ F.map b.right = g := StructuredArrow.w b
  rw [← ha, ← hb, localApp_comp, localApp_comp]
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq (G.obj.obj (op (F.obj W.right)))
    (P.sheaf.obj.map (F.map a.right).op p) (P.sheaf.obj.map (F.map b.right).op q)
  rw [← hc, localApp, localApp, basisApp_smul, P.map_smul, Q.map_smul, P.translate_eq_of_smul]

private def chosenBasis (Y : (hasBasisSection P F).FullSubcategory) :=
  Y.property.choose

private def chosenBasisMap (Y : (hasBasisSection P F).FullSubcategory) :
    Y.obj ⟶ F.obj (chosenBasis Y) :=
  Y.property.choose_spec.1.some

private def chosenBasisSection (Y : (hasBasisSection P F).FullSubcategory) :
    P.sheaf.obj.obj (op (F.obj (chosenBasis Y))) :=
  Y.property.choose_spec.2.some

private def localNaturalTransformation [RepresentablyFlat F] :
    (hasBasisSection P F).ι.op ⋙ P.sheaf.obj ⟶ (hasBasisSection P F).ι.op ⋙ Q.sheaf.obj where
  app Y := ↾localApp α (chosenBasisMap Y.unop) (chosenBasisSection Y.unop)
  naturality Y Z f := by
    ext p
    have h := P.map_translate f.unop.hom.op (Q.sheaf.obj.map f.unop.hom.op)
      (Q.map_smul f.unop.hom.op) (P.sheaf.obj.map (chosenBasisMap Y.unop).op
      (chosenBasisSection Y.unop)) p
      (Q.sheaf.obj.map (chosenBasisMap Y.unop).op (basisApp α _ (chosenBasisSection Y.unop)))
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp] at h
    have h' := congrFun (localApp_eq α (f.unop.hom ≫ chosenBasisMap Y.unop)
      (chosenBasisMap Z.unop) (chosenBasisSection Y.unop) (chosenBasisSection Z.unop))
      (P.sheaf.obj.map f.unop.hom.op p)
    exact (h.trans h').symm

private lemma localNaturalTransformation_smul [RepresentablyFlat F]
    (Z : (hasBasisSection P F).FullSubcategory) (a : G.obj.obj (op Z.obj))
    (p : P.sheaf.obj.obj (op Z.obj)) :
    let q : Q.sheaf.obj.obj (op Z.obj) := (localNaturalTransformation α).app (op Z) p
    (localNaturalTransformation α).app (op Z) (a • p) = a • q := by
  -- At a dense object, the component is translation by the chosen basis section.
  change localApp α (chosenBasisMap Z) (chosenBasisSection Z) (a • p) =
    a • localApp α (chosenBasisMap Z) (chosenBasisSection Z) p
  exact P.translate_smul _ _ a p

/-- An equivariant morphism of restricted torsors gives a morphism of the original torsors
when the restriction functor is continuous, cocontinuous and representably flat. -/
def Torsor.homOfRestrict [RepresentablyFlat F] : P ⟶ Q := by
  letI := hasBasisSection_isCoverDense (J := J) (F := F) (P := P)
  exact Torsor.homOfCoverDense (hasBasisSection P F) (localNaturalTransformation α)
    (localNaturalTransformation_smul α)

/-- The extension agrees with the supplied morphism on sections over each image object. -/
@[simp]
theorem Torsor.homOfRestrict_hom_app [RepresentablyFlat F] (U : C)
    (p : P.sheaf.obj.obj (op (F.obj U))) :
    (Torsor.homOfRestrict α).hom.hom.app (op (F.obj U)) p = α.hom.hom.app (op U) p := by
  have h : Torsor.restrictMap J F (Torsor.homOfRestrict α) = α := by
    refine Torsor.hom_ext_of_coversTop (P.restrict J F).coversTop
      (fun i ↦ i.property.some) ?_
    rintro ⟨V, hV⟩
    let q : P.sheaf.obj.obj (op (F.obj V)) := hV.some
    let Z : (hasBasisSection P F).FullSubcategory :=
      ⟨F.obj V, ⟨V, ⟨𝟙 _⟩, ⟨q⟩⟩⟩
    let := hasBasisSection_isCoverDense (J := J) (F := F) (P := P)
    have hq := Torsor.homOfCoverDense_app_restrict (hasBasisSection P F)
      (localNaturalTransformation α) (localNaturalTransformation_smul α) (V := Z)
      (𝟙 (F.obj V)) q
    rw [Torsor.restrictMap_hom, Functor.sheafPushforwardContinuous_map_hom_app]
    -- Restricting the extension evaluates its underlying natural transformation at the image.
    change (Torsor.homOfRestrict α).hom.hom.app (op (F.obj V)) q = basisApp α V q
    have hself : localApp α (𝟙 (F.obj V)) q q = basisApp α V q := by
      simp only [localApp, op_id, Functor.map_id, ConcreteCategory.id_apply]
      exact P.translate_self q _
    have he := congrFun (localApp_eq α (chosenBasisMap Z) (𝟙 (F.obj V))
      (chosenBasisSection Z) q) q
    -- The identity restriction in the cover-dense law evaluates the map at the chosen local basis.
    have hf : (Torsor.homOfRestrict α).hom.hom.app (op (F.obj V)) q =
        localApp α (chosenBasisMap Z) (chosenBasisSection Z) q := by
      -- The dense object has underlying object `F.obj V`, so the restriction is the identity.
      change Q.sheaf.obj.map (𝟙 (F.obj V)).op
          ((Torsor.homOfRestrict α).hom.hom.app (op (F.obj V)) q) =
        localApp α (chosenBasisMap Z) (chosenBasisSection Z)
          (P.sheaf.obj.map (𝟙 (F.obj V)).op q) at hq
      simpa only [op_id, Functor.map_id, ConcreteCategory.id_apply] using hq
    exact hf.trans (he.trans hself)
  have hU := congrArg (fun f : P.restrict J F ⟶ Q.restrict J F ↦ f.hom.hom.app (op U) p) h
  rw [Torsor.restrictMap_hom, Functor.sheafPushforwardContinuous_map_hom_app] at hU
  exact hU

/-- A continuous, cocontinuous, representably flat functor detects equality of torsor classes. -/
theorem NonabelianH1.restrict_injective [RepresentablyFlat F] :
    Function.Injective (NonabelianH1.restrict J F (G := G)) := by
  intro x y
  obtain ⟨P, rfl⟩ := NonabelianH1.mk_surjective x
  obtain ⟨Q, rfl⟩ := NonabelianH1.mk_surjective y
  rw [NonabelianH1.restrict_mk, NonabelianH1.restrict_mk, NonabelianH1.mk_eq_mk_iff]
  intro ⟨e⟩
  exact NonabelianH1.mk_eq_mk_of_hom (Torsor.homOfRestrict e.hom)

end CategoryTheory.Sheaf

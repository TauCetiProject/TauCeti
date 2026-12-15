/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import TauCeti.AlgebraicGeometry.Modules.Derived.ExtensionByZero.Basic
public import TauCeti.AlgebraicGeometry.Modules.Restriction.ExtensionByZero.MayerVietoris
import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import TauCeti.CategoryTheory.Triangulated.TriangleIso

/-!
# The extension-by-zero Mayer–Vietoris triangle

For two opens `U` and `V`, restricting a derived object and extending by zero gives a
distinguished triangle with terms indexed by `U ⊓ V`, the sum of the two opens, and `U ⊔ V`.
The first map uses the difference of the inclusion maps and the second uses their sum. This is
the triangle of the termwise short exact sequence of a cochain representative. For a pair of
opens covering the scheme, the third term identifies with the original derived object.

* [Stacks, Lemma 20.33.1](https://stacks.math.columbia.edu/tag/08BU).
-/

public noncomputable section

open CategoryTheory Limits DerivedCategory Pretriangulated

universe u w w'

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {U V W : X.Opens}

private abbrev cochainRestrictExtendByZeroMap (h : U ≤ V) :=
  (restrictExtendByZeroMap h).mapHomologicalComplex (.up ℤ)

private lemma cochainRestrictExtendByZeroCommSq (U V : X.Opens)
    (K : CochainComplex X.Modules ℤ) :
    CommSq ((cochainRestrictExtendByZeroMap (inf_le_left : U ⊓ V ≤ U)).app K)
      ((cochainRestrictExtendByZeroMap (inf_le_right : U ⊓ V ≤ V)).app K)
      ((cochainRestrictExtendByZeroMap (le_sup_left : U ≤ U ⊔ V)).app K)
      ((cochainRestrictExtendByZeroMap (le_sup_right : V ≤ U ⊔ V)).app K) := by
  constructor
  apply HomologicalComplex.hom_ext
  intro n
  exact (restrictExtendByZeroCommSq U V (K.X n)).w

private lemma cochainRestrictExtendByZero_shortExact (U V : X.Opens)
    (K : CochainComplex X.Modules ℤ) :
    (cochainRestrictExtendByZeroCommSq U V K).shortComplex.ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  exact ShortComplex.shortExact_of_iso
    ((cochainRestrictExtendByZeroCommSq U V K).shortComplexMapIso
      (F := HomologicalComplex.eval _ (.up ℤ) n)).symm
    (restrictExtendByZero_shortExact U V (K.X n))

variable [HasDerivedCategory.{w} X.Modules]

/-- Derived restriction to an open followed by extension by zero, computed termwise as an
endofunctor of the ambient derived category. -/
abbrev derivedRestrictExtendByZero (U : X.Opens) : DerivedCategory X.Modules ⥤
    DerivedCategory X.Modules :=
  (restrictExtendByZero U).mapDerivedCategory

/-- The termwise endofunctor agrees with derived restriction followed by derived extension by
zero, independently of the derived-category model on the open. -/
def derivedRestrictExtendByZeroIso (U : X.Opens) [HasDerivedCategory.{w'} U.toScheme.Modules] :
    U.ι.derivedRestrict ⋙ derivedExtendByZero U ≅ derivedRestrictExtendByZero U :=
  Functor.mapDerivedCategoryCompIso _ _

/-- Restriction to the full open followed by extension by zero recovers the original object. -/
def derivedRestrictExtendByZeroTopIso :
    derivedRestrictExtendByZero (⊤ : X.Opens) ≅ 𝟭 (DerivedCategory X.Modules) :=
  letI := HasDerivedCategory.standard (⊤ : X.Opens).toScheme.Modules
  (derivedRestrictExtendByZeroIso (⊤ : X.Opens)).symm ≪≫
    asIso (derivedExtendByZeroAdjunction (⊤ : X.Opens)).counit

/-- The inclusion of extended restrictions associated to a pair of nested opens. -/
abbrev derivedRestrictExtendByZeroMap (h : U ≤ V) :
    derivedRestrictExtendByZero U ⟶ derivedRestrictExtendByZero V :=
  (restrictExtendByZeroMap h).mapDerivedCategory

@[simp]
lemma derivedRestrictExtendByZeroMap_refl :
    derivedRestrictExtendByZeroMap (le_refl U) = 𝟙 _ := by
  simp [derivedRestrictExtendByZeroMap, NatTrans.mapDerivedCategory_id]

@[reassoc (attr := simp)]
lemma derivedRestrictExtendByZeroMap_app_comp (h : U ≤ V) (k : V ≤ W)
    (E : DerivedCategory X.Modules) :
    (derivedRestrictExtendByZeroMap h).app E ≫ (derivedRestrictExtendByZeroMap k).app E =
      (derivedRestrictExtendByZeroMap (h.trans k)).app E := by
  have hc : derivedRestrictExtendByZeroMap h ≫ derivedRestrictExtendByZeroMap k =
      derivedRestrictExtendByZeroMap (h.trans k) := by
    simp only [derivedRestrictExtendByZeroMap, ← NatTrans.mapDerivedCategory_comp,
      restrictExtendByZeroMap_comp]
  exact NatTrans.congr_app hc E

/-- The square of derived extended restrictions for two opens. -/
lemma derivedRestrictExtendByZeroCommSq (U V : X.Opens) (E : DerivedCategory X.Modules) :
    CommSq ((derivedRestrictExtendByZeroMap (inf_le_left : U ⊓ V ≤ U)).app E)
      ((derivedRestrictExtendByZeroMap (inf_le_right : U ⊓ V ≤ V)).app E)
      ((derivedRestrictExtendByZeroMap (le_sup_left : U ≤ U ⊔ V)).app E)
      ((derivedRestrictExtendByZeroMap (le_sup_right : V ≤ U ⊔ V)).app E) :=
  ⟨by simp⟩

private def derivedRestrictExtendByZeroFactors (U : X.Opens)
    {K : CochainComplex X.Modules ℤ} {E : DerivedCategory X.Modules} (e : Q.obj K ≅ E) :
    (derivedRestrictExtendByZero U).obj E ≅ Q.obj
      (((restrictExtendByZero U).mapHomologicalComplex (.up ℤ)).obj K) :=
  (derivedRestrictExtendByZero U).mapIso e.symm ≪≫
    ((restrictExtendByZero U).mapDerivedCategoryFactors.app K)

@[reassoc]
private lemma derivedRestrictExtendByZeroFactors_hom_naturality (h : U ≤ V)
    {K : CochainComplex X.Modules ℤ} {E : DerivedCategory X.Modules} (e : Q.obj K ≅ E) :
    (derivedRestrictExtendByZeroMap h).app E ≫ (derivedRestrictExtendByZeroFactors V e).hom =
      (derivedRestrictExtendByZeroFactors U e).hom ≫
        Q.map ((cochainRestrictExtendByZeroMap h).app K) := by
  simp only [derivedRestrictExtendByZeroFactors, Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc]
  rw [← NatTrans.naturality_assoc, NatTrans.mapDerivedCategory_app_Q_obj]
  simp

private def derivedRestrictExtendByZeroShortComplexIso (U V : X.Opens)
    {K : CochainComplex X.Modules ℤ} {E : DerivedCategory X.Modules} (e : Q.obj K ≅ E) :
    (derivedRestrictExtendByZeroCommSq U V E).shortComplex ≅
      ((cochainRestrictExtendByZeroCommSq U V K).shortComplex.map Q) :=
  ShortComplex.isoMk (S₂ := (Q.map_commSq (cochainRestrictExtendByZeroCommSq U V K)).shortComplex)
    (derivedRestrictExtendByZeroFactors (U ⊓ V) e)
    (biprod.mapIso (derivedRestrictExtendByZeroFactors U e)
      (derivedRestrictExtendByZeroFactors V e))
    (derivedRestrictExtendByZeroFactors (U ⊔ V) e)
    (by apply biprod.hom_ext <;> simp [derivedRestrictExtendByZeroFactors_hom_naturality])
    (by apply biprod.hom_ext' <;> simp [derivedRestrictExtendByZeroFactors_hom_naturality]) ≪≫
  ((cochainRestrictExtendByZeroCommSq U V K).shortComplexMapIso (F := Q)).symm

/-- The extension-by-zero Mayer–Vietoris triangle for two opens of a scheme. Its objects are the
extended restrictions to `U ⊓ V`, to `U` and `V` in direct sum, and to `U ⊔ V`. -/
def derivedRestrictExtendByZeroTriangle (U V : X.Opens) (E : DerivedCategory X.Modules) :
    Triangle (DerivedCategory X.Modules) :=
  let e := derivedRestrictExtendByZeroShortComplexIso U V (Q.objObjPreimageIso E)
  let h := cochainRestrictExtendByZero_shortExact U V (Q.objPreimage E)
  Triangle.mk (derivedRestrictExtendByZeroCommSq U V E).shortComplex.f
    (derivedRestrictExtendByZeroCommSq U V E).shortComplex.g
    (e.hom.τ₃ ≫ triangleOfSESδ h ≫ e.inv.τ₁⟦1⟧')

@[simp]
lemma derivedRestrictExtendByZeroTriangle_obj₁ (U V : X.Opens) (E : DerivedCategory X.Modules) :
    (derivedRestrictExtendByZeroTriangle U V E).obj₁ =
      (derivedRestrictExtendByZero (U ⊓ V)).obj E :=
  (rfl)

@[simp]
lemma derivedRestrictExtendByZeroTriangle_obj₂ (U V : X.Opens) (E : DerivedCategory X.Modules) :
    (derivedRestrictExtendByZeroTriangle U V E).obj₂ =
      ((derivedRestrictExtendByZero U).obj E ⊞ (derivedRestrictExtendByZero V).obj E) :=
  (rfl)

@[simp]
lemma derivedRestrictExtendByZeroTriangle_obj₃ (U V : X.Opens) (E : DerivedCategory X.Modules) :
    (derivedRestrictExtendByZeroTriangle U V E).obj₃ =
      (derivedRestrictExtendByZero (U ⊔ V)).obj E :=
  (rfl)

lemma derivedRestrictExtendByZeroTriangle_mor₁ (U V : X.Opens) (E : DerivedCategory X.Modules) :
    (derivedRestrictExtendByZeroTriangle U V E).mor₁ =
      eqToHom (derivedRestrictExtendByZeroTriangle_obj₁ U V E) ≫
        (derivedRestrictExtendByZeroCommSq U V E).shortComplex.f ≫
        eqToHom (derivedRestrictExtendByZeroTriangle_obj₂ U V E).symm := by
  dsimp only [derivedRestrictExtendByZeroTriangle]
  erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  rfl

lemma derivedRestrictExtendByZeroTriangle_mor₂ (U V : X.Opens) (E : DerivedCategory X.Modules) :
    (derivedRestrictExtendByZeroTriangle U V E).mor₂ =
      eqToHom (derivedRestrictExtendByZeroTriangle_obj₂ U V E) ≫
        (derivedRestrictExtendByZeroCommSq U V E).shortComplex.g ≫
        eqToHom (derivedRestrictExtendByZeroTriangle_obj₃ U V E).symm := by
  dsimp only [derivedRestrictExtendByZeroTriangle]
  erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  rfl

/-- The extension-by-zero Mayer–Vietoris triangle is distinguished. -/
theorem derivedRestrictExtendByZeroTriangle_distinguished (U V : X.Opens)
    (E : DerivedCategory X.Modules) :
    derivedRestrictExtendByZeroTriangle U V E ∈ distTriang (DerivedCategory X.Modules) := by
  let hS := cochainRestrictExtendByZero_shortExact U V (Q.objPreimage E)
  let S := (cochainRestrictExtendByZeroCommSq U V (Q.objPreimage E)).shortComplex.map Q
  let e := derivedRestrictExtendByZeroShortComplexIso U V (Q.objObjPreimageIso E)
  have h := distinguished_mk_of_iso (triangleOfSES_distinguished hS)
    (ShortComplex.π₁.mapIso e.symm) (ShortComplex.π₂.mapIso e.symm)
    (ShortComplex.π₃.mapIso e.symm)
  change Triangle.mk (e.hom.τ₁ ≫ S.f ≫ e.inv.τ₂) (e.hom.τ₂ ≫ S.g ≫ e.inv.τ₃)
    (e.hom.τ₃ ≫ triangleOfSESδ hS ≫ e.inv.τ₁⟦1⟧') ∈ _ at h
  have h₂ : e.hom.τ₂ ≫ e.inv.τ₂ = 𝟙 _ := (ShortComplex.π₂.mapIso e).hom_inv_id
  have h₃ : e.hom.τ₃ ≫ e.inv.τ₃ = 𝟙 _ := (ShortComplex.π₃.mapIso e).hom_inv_id
  rw [e.hom.comm₁₂_assoc, e.hom.comm₂₃_assoc, h₂, h₃, Category.comp_id, Category.comp_id] at h
  exact h

end AlgebraicGeometry.Scheme.Modules

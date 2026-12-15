/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import TauCeti.AlgebraicGeometry.Modules.Derived.ExtensionByZero.Basic
public import TauCeti.AlgebraicGeometry.Modules.Restriction.ExtensionByZero.MayerVietoris
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# The extension-by-zero Mayer–Vietoris triangle

For two opens `U` and `V`, restricting a derived object and extending by zero gives a
distinguished triangle with terms indexed by `U ⊓ V`, the sum of the two opens, and `U ⊔ V`.
The first map uses the difference of the inclusion maps and the second uses their sum. This is
the triangle of the termwise short exact sequence of a cochain representative; its connecting
map is computed from any representative (`derivedRestrictExtendByZeroTriangle_mor₃`). For a pair
of opens covering the scheme, the third term identifies with the original derived object through
`derivedRestrictExtendByZeroTopIso`.

* [Stacks, Lemma 20.33.1](https://stacks.math.columbia.edu/tag/08BU).
-/

public noncomputable section

open CategoryTheory Limits DerivedCategory Pretriangulated

universe u w w'

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {U V W : X.Opens}

/-- The Mayer–Vietoris square of the termwise extended restrictions of a cochain complex. -/
lemma restrictExtendByZero_mapHomologicalComplex_commSq (U V : X.Opens)
    (K : CochainComplex X.Modules ℤ) :
    CommSq (((restrictExtendByZeroMap (inf_le_left : U ⊓ V ≤ U)).mapHomologicalComplex
        (.up ℤ)).app K)
      (((restrictExtendByZeroMap (inf_le_right : U ⊓ V ≤ V)).mapHomologicalComplex (.up ℤ)).app K)
      (((restrictExtendByZeroMap (le_sup_left : U ≤ U ⊔ V)).mapHomologicalComplex (.up ℤ)).app K)
      (((restrictExtendByZeroMap (le_sup_right : V ≤ U ⊔ V)).mapHomologicalComplex
        (.up ℤ)).app K) := by
  constructor
  apply HomologicalComplex.hom_ext
  intro n
  exact (restrictExtendByZero_commSq U V (K.X n)).w

/-- The termwise extension-by-zero sequence of a cochain complex for two opens is short exact. -/
theorem restrictExtendByZero_mapHomologicalComplex_shortExact (U V : X.Opens)
    (K : CochainComplex X.Modules ℤ) :
    (restrictExtendByZero_mapHomologicalComplex_commSq U V K).shortComplex.ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  exact ShortComplex.shortExact_of_iso
    ((restrictExtendByZero_mapHomologicalComplex_commSq U V K).shortComplexMapIso
      (F := HomologicalComplex.eval _ (.up ℤ) n)).symm
    (restrictExtendByZero_shortExact U V (K.X n))

/-- A morphism of cochain complexes induces a morphism of the termwise sequences. -/
private def restrictExtendByZeroShortComplexHom (U V : X.Opens)
    {K K' : CochainComplex X.Modules ℤ} (φ : K ⟶ K') :
    (restrictExtendByZero_mapHomologicalComplex_commSq U V K).shortComplex ⟶
      (restrictExtendByZero_mapHomologicalComplex_commSq U V K').shortComplex :=
  ShortComplex.homMk (((restrictExtendByZero (U ⊓ V)).mapHomologicalComplex (.up ℤ)).map φ)
    (biprod.map (((restrictExtendByZero U).mapHomologicalComplex (.up ℤ)).map φ)
      (((restrictExtendByZero V).mapHomologicalComplex (.up ℤ)).map φ))
    (((restrictExtendByZero (U ⊔ V)).mapHomologicalComplex (.up ℤ)).map φ)
    (by apply biprod.hom_ext <;> simp [← NatTrans.naturality])
    (by apply biprod.hom_ext' <;> simp [NatTrans.naturality])

variable [HasDerivedCategory.{w} X.Modules]

/-- The square of derived extended restrictions for two opens. -/
lemma derivedRestrictExtendByZero_commSq (U V : X.Opens) (E : DerivedCategory X.Modules) :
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
        Q.map (((restrictExtendByZeroMap h).mapHomologicalComplex (.up ℤ)).app K) := by
  simp only [derivedRestrictExtendByZeroFactors, Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc]
  rw [← NatTrans.naturality_assoc, NatTrans.mapDerivedCategory_app_Q_obj]
  simp

/-- Changing the representative along a morphism of cochain complexes changes the
identification by that morphism. -/
private lemma derivedRestrictExtendByZeroFactors_hom_comp (U : X.Opens)
    {K K' : CochainComplex X.Modules ℤ} {E : DerivedCategory X.Modules} (φ : K ⟶ K')
    (e : Q.obj K ≅ E) (e' : Q.obj K' ≅ E) (hφ : Q.map φ ≫ e'.hom = e.hom) :
    (derivedRestrictExtendByZeroFactors U e).hom ≫
        Q.map (((restrictExtendByZero U).mapHomologicalComplex (.up ℤ)).map φ) =
      (derivedRestrictExtendByZeroFactors U e').hom := by
  have he : e.inv ≫ Q.map φ = e'.inv := by
    rw [← cancel_mono e'.hom, Category.assoc, hφ, Iso.inv_hom_id, Iso.inv_hom_id]
  simp only [derivedRestrictExtendByZeroFactors, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.app_hom, Category.assoc]
  rw [← Functor.comp_map, ← (restrictExtendByZero U).mapDerivedCategoryFactors.hom.naturality φ,
    Functor.comp_map, ← Functor.map_comp_assoc, he]

private def derivedRestrictExtendByZeroShortComplexIso (U V : X.Opens)
    {K : CochainComplex X.Modules ℤ} {E : DerivedCategory X.Modules} (e : Q.obj K ≅ E) :
    (derivedRestrictExtendByZero_commSq U V E).shortComplex ≅
      ((restrictExtendByZero_mapHomologicalComplex_commSq U V K).shortComplex.map Q) :=
  ShortComplex.isoMk
    (S₂ := (Q.map_commSq (restrictExtendByZero_mapHomologicalComplex_commSq U V K)).shortComplex)
    (derivedRestrictExtendByZeroFactors (U ⊓ V) e)
    (biprod.mapIso (derivedRestrictExtendByZeroFactors U e)
      (derivedRestrictExtendByZeroFactors V e))
    (derivedRestrictExtendByZeroFactors (U ⊔ V) e)
    (by apply biprod.hom_ext <;> simp [derivedRestrictExtendByZeroFactors_hom_naturality])
    (by apply biprod.hom_ext' <;> simp [derivedRestrictExtendByZeroFactors_hom_naturality]) ≪≫
  ((restrictExtendByZero_mapHomologicalComplex_commSq U V K).shortComplexMapIso (F := Q)).symm

/-- The connecting map computed from the cochain representative `K` of `E`. -/
private def derivedRestrictExtendByZeroδ (U V : X.Opens) {K : CochainComplex X.Modules ℤ}
    {E : DerivedCategory X.Modules} (e : Q.obj K ≅ E) :
    (derivedRestrictExtendByZero (U ⊔ V)).obj E ⟶
      ((derivedRestrictExtendByZero (U ⊓ V)).obj E)⟦(1 : ℤ)⟧ :=
  (derivedRestrictExtendByZeroFactors (U ⊔ V) e).hom ≫
    triangleOfSESδ (restrictExtendByZero_mapHomologicalComplex_shortExact U V K) ≫
      (derivedRestrictExtendByZeroFactors (U ⊓ V) e).inv⟦(1 : ℤ)⟧'

private lemma derivedRestrictExtendByZeroδ_eq_of_comp (U V : X.Opens)
    {K K' : CochainComplex X.Modules ℤ} {E : DerivedCategory X.Modules} (φ : K ⟶ K')
    (e : Q.obj K ≅ E) (e' : Q.obj K' ≅ E) (hφ : Q.map φ ≫ e'.hom = e.hom) :
    derivedRestrictExtendByZeroδ U V e = derivedRestrictExtendByZeroδ U V e' := by
  have h₁ := derivedRestrictExtendByZeroFactors_hom_comp (U ⊓ V) φ e e' hφ
  have h₃ := derivedRestrictExtendByZeroFactors_hom_comp (U ⊔ V) φ e e' hφ
  have h₁' : Q.map (((restrictExtendByZero (U ⊓ V)).mapHomologicalComplex (.up ℤ)).map φ) ≫
      (derivedRestrictExtendByZeroFactors (U ⊓ V) e').inv =
        (derivedRestrictExtendByZeroFactors (U ⊓ V) e).inv := by
    rw [← cancel_epi (derivedRestrictExtendByZeroFactors (U ⊓ V) e).hom, reassoc_of% h₁]
    simp
  have hδ := triangleOfSESδ_naturality (restrictExtendByZero_mapHomologicalComplex_shortExact U V K)
    (restrictExtendByZero_mapHomologicalComplex_shortExact U V K')
    (restrictExtendByZeroShortComplexHom U V φ)
  simp only [restrictExtendByZeroShortComplexHom, ShortComplex.homMk_τ₁,
    ShortComplex.homMk_τ₃] at hδ
  rw [derivedRestrictExtendByZeroδ, derivedRestrictExtendByZeroδ, ← h₃, ← h₁', Functor.map_comp,
    Category.assoc, reassoc_of% hδ]

/-- The extension-by-zero Mayer–Vietoris triangle for two opens of a scheme. Its objects are the
extended restrictions to `U ⊓ V`, to `U` and `V` in direct sum, and to `U ⊔ V`. Its connecting
map is computed from the chosen cochain representative of `E`; by
`derivedRestrictExtendByZeroTriangle_mor₃` any representative gives the same map. -/
@[expose]
def derivedRestrictExtendByZeroTriangle (U V : X.Opens) (E : DerivedCategory X.Modules) :
    Triangle (DerivedCategory X.Modules) :=
  Triangle.mk (derivedRestrictExtendByZero_commSq U V E).shortComplex.f
    (derivedRestrictExtendByZero_commSq U V E).shortComplex.g
    ((derivedRestrictExtendByZero (U ⊔ V)).map (Q.objObjPreimageIso E).inv ≫
      (restrictExtendByZero (U ⊔ V)).mapDerivedCategoryFactors.hom.app (Q.objPreimage E) ≫
        triangleOfSESδ
          (restrictExtendByZero_mapHomologicalComplex_shortExact U V (Q.objPreimage E)) ≫
          ((restrictExtendByZero (U ⊓ V)).mapDerivedCategoryFactors.inv.app (Q.objPreimage E) ≫
            (derivedRestrictExtendByZero (U ⊓ V)).map (Q.objObjPreimageIso E).hom)⟦(1 : ℤ)⟧')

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
      (derivedRestrictExtendByZero_commSq U V E).shortComplex.f :=
  (rfl)

lemma derivedRestrictExtendByZeroTriangle_mor₂ (U V : X.Opens) (E : DerivedCategory X.Modules) :
    (derivedRestrictExtendByZeroTriangle U V E).mor₂ =
      (derivedRestrictExtendByZero_commSq U V E).shortComplex.g :=
  (rfl)

/-- The connecting map of the triangle is the connecting map of the termwise short exact
sequence of any cochain representative `K` of `E`, conjugated by the identifications of the
derived functors on `K`. -/
lemma derivedRestrictExtendByZeroTriangle_mor₃ (U V : X.Opens)
    {K : CochainComplex X.Modules ℤ} {E : DerivedCategory X.Modules} (e : Q.obj K ≅ E) :
    (derivedRestrictExtendByZeroTriangle U V E).mor₃ =
      (derivedRestrictExtendByZero (U ⊔ V)).map e.inv ≫
        (restrictExtendByZero (U ⊔ V)).mapDerivedCategoryFactors.hom.app K ≫
          triangleOfSESδ (restrictExtendByZero_mapHomologicalComplex_shortExact U V K) ≫
            ((restrictExtendByZero (U ⊓ V)).mapDerivedCategoryFactors.inv.app K ≫
              (derivedRestrictExtendByZero (U ⊓ V)).map e.hom)⟦(1 : ℤ)⟧' := by
  -- Compare both representatives with a common roof of quasi-isomorphisms.
  let e₀ := Q.objObjPreimageIso E
  obtain ⟨K', s, _, g, hsg⟩ := right_fac (e.hom ≫ e₀.inv)
  have hs : Q.map s ≫ e.hom = (asIso (Q.map s) ≪≫ e).hom := rfl
  have hg : Q.map g ≫ e₀.hom = (asIso (Q.map s) ≪≫ e).hom := by
    simp [← cancel_epi (inv (Q.map s)), ← reassoc_of% hsg]
  calc _ = derivedRestrictExtendByZeroδ U V e₀ := by
        simp [derivedRestrictExtendByZeroTriangle, derivedRestrictExtendByZeroδ,
          derivedRestrictExtendByZeroFactors, e₀]
    _ = derivedRestrictExtendByZeroδ U V e := by
        rw [← derivedRestrictExtendByZeroδ_eq_of_comp U V g _ e₀ hg,
          derivedRestrictExtendByZeroδ_eq_of_comp U V s _ e hs]
    _ = _ := by simp [derivedRestrictExtendByZeroδ, derivedRestrictExtendByZeroFactors]

/-- The extension-by-zero Mayer–Vietoris triangle is distinguished. -/
theorem derivedRestrictExtendByZeroTriangle_distinguished (U V : X.Opens)
    (E : DerivedCategory X.Modules) :
    derivedRestrictExtendByZeroTriangle U V E ∈ distTriang (DerivedCategory X.Modules) := by
  let hS := restrictExtendByZero_mapHomologicalComplex_shortExact U V (Q.objPreimage E)
  let e := derivedRestrictExtendByZeroShortComplexIso U V (Q.objObjPreimageIso E)
  refine isomorphic_distinguished _ (triangleOfSES_distinguished hS) _
    (Triangle.isoMk _ _ (ShortComplex.π₁.mapIso e) (ShortComplex.π₂.mapIso e)
      (ShortComplex.π₃.mapIso e) e.hom.comm₁₂.symm e.hom.comm₂₃.symm ?_)
  simp [e, derivedRestrictExtendByZeroTriangle, derivedRestrictExtendByZeroShortComplexIso,
    derivedRestrictExtendByZeroFactors, ← Functor.map_comp]

end AlgebraicGeometry.Scheme.Modules

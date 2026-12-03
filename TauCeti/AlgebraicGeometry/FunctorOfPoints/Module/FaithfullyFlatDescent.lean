/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Descent
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.BaseChange
public import TauCeti.CategoryTheory.Sites.Descent.DescentToCoalgebra.Equivalence
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Faithfully flat descent of modules

Let `φ : A ⟶ B` be a faithfully flat map of commutative `R`-algebras, that is, a single-map cover
`Spec B ⟶ Spec A` of the affine test category `(CommAlgCat R)ᵒᵖ`. Descent data for the module
pseudofunctor along it are `B`-modules `N` with an isomorphism between the two pullbacks of `N` to
`B ⊗_A B` satisfying the cocycle condition. Pullback of `A`-modules to such descent data is an
equivalence of categories (`TauCeti.CommAlgCat.isEquivalence_toDescentData_of_faithfullyFlat`).

The proof composes three existing results. Mathlib's comonadicity of extension of scalars along
faithfully flat ring maps (`ModuleCat.comonadicExtendScalars`, by Beck's theorem) identifies
`A`-modules with coalgebras for the comonad `B ⊗_A -`. Since `moduleAdjFamily R` satisfies base
change along pushouts of algebras (`TauCeti.CommAlgCat.moduleAdjFamily_hasPullbackBaseChange`),
the general comparison
`Pseudofunctor.isEquivalence_toDescentData_iff_isEquivalence_comonadComparison` identifies descent
data along a single map with these coalgebras.

## Main declarations

* `TauCeti.CommAlgCat.isEquivalence_toDescentData_of_faithfullyFlat`: effective descent of modules
  along a faithfully flat map, for `(moduleAdjFamily R).comp Adj.forget₁`.
* `TauCeti.CommAlgCat.moduleAdjFamilyForgetStrongTrans`: the strong transformation with identity
  components from `(moduleAdjFamily R).comp Adj.forget₁` to `moduleFamily R`.
* `TauCeti.CommAlgCat.moduleFamily_isEquivalence_toDescentData_of_faithfullyFlat`: the same
  descent statement for `moduleFamily R`, transported along it.
-/

public section

universe u

open CategoryTheory Opposite Bicategory ModuleCat Limits

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R]

/-- Faithfully flat descent of modules: along a faithfully flat map of commutative algebras
`φ : A ⟶ B`, the functor from `A`-modules to descent data for `moduleAdjFamily R` along the
single-map cover `φ.op : op B ⟶ op A` is an equivalence. -/
theorem isEquivalence_toDescentData_of_faithfullyFlat (J : Type*) [Unique J]
    {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (hφ : φ.hom.toRingHom.FaithfullyFlat) :
    (((moduleAdjFamily R).comp Adj.forget₁).toDescentData (fun _ : J ↦ φ.op)).IsEquivalence := by
  rw [Pseudofunctor.isEquivalence_toDescentData_iff_isEquivalence_comonadComparison
    (moduleAdjFamily R) moduleAdjFamily_hasPullbackBaseChange J φ.op]
  -- Beck's comonadicity theorem for `extendScalars ⊣ restrictScalars`, as in Mathlib's
  -- `ModuleCat.comonadicExtendScalars`, stated for this adjunction.
  have := preservesFiniteLimits_extendScalars_of_flat hφ.flat
  have := reflectsIsomorphisms_extendScalars_of_faithfullyFlat hφ
  have : Comonad.HasEqualizerOfIsCosplitPair (extendScalars.{u, u, u} φ.hom.toRingHom) :=
    ⟨inferInstance⟩
  have : Comonad.PreservesLimitOfIsCosplitPair (extendScalars.{u, u, u} φ.hom.toRingHom) :=
    ⟨inferInstance⟩
  exact (Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms
    (extendRestrictScalarsAdj φ.hom.toRingHom)).eqv

/-- The strong transformation from `(moduleAdjFamily R).comp Adj.forget₁` to `moduleFamily R` with
identity components and identity naturality isomorphisms: the two pseudofunctors have the same
fibres, pullback functors, identity and composition isomorphisms. -/
noncomputable def moduleAdjFamilyForgetStrongTrans :
    Pseudofunctor.StrongTrans ((moduleAdjFamily R).comp Adj.forget₁) (moduleFamily R) where
  app _ := 𝟙 _
  naturality f := ρ_ _ ≪≫ Iso.refl _ ≪≫ (λ_ _).symm
  naturality_naturality η :=
    Pseudofunctor.naturality_naturality_of_locallyDiscrete ((moduleAdjFamily R).comp Adj.forget₁)
      (moduleFamily R) (fun _ ↦ 𝟙 _)
      (fun _ ↦ ρ_ _ ≪≫ Iso.refl _ ≪≫ (λ_ _).symm) η
  -- The bicategorical simp lemmas of `Cat` do not apply to these goals, whose objects are fibres
  -- of two different pseudofunctors, so each condition is restated on components.
  naturality_id S := by
    ext (M : ModuleCat.{u} S.as.unop.unop)
    change (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ (extendScalarsId S.as.unop.unop).hom.app M =
      ((extendScalarsId S.as.unop.unop).hom.app M ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _
    simp
  naturality_comp f g := by
    ext (M : ModuleCat.{u} _)
    change (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
        (extendScalarsComp f.as.unop.unop.hom.toRingHom g.as.unop.unop.hom.toRingHom).hom.app M =
      ((extendScalarsComp f.as.unop.unop.hom.toRingHom g.as.unop.unop.hom.toRingHom).hom.app M ≫
        𝟙 _) ≫ 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫
          (extendScalars g.as.unop.unop.hom.toRingHom).map (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm

/-- The components of `moduleAdjFamilyForgetStrongTrans` are identity functors. -/
lemma isEquivalence_moduleAdjFamilyForgetStrongTrans_app
    (S : LocallyDiscrete ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ) :
    (moduleAdjFamilyForgetStrongTrans.app S).toFunctor.IsEquivalence :=
  inferInstanceAs (𝟭 (ModuleCat.{u} S.as.unop.unop)).IsEquivalence

/-- Faithfully flat descent of modules for `moduleFamily R`: along a faithfully flat map of
commutative algebras `φ : A ⟶ B`, the functor from `A`-modules to descent data along the
single-map cover `φ.op` is an equivalence. -/
theorem moduleFamily_isEquivalence_toDescentData_of_faithfullyFlat (J : Type*) [Unique J]
    {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (hφ : φ.hom.toRingHom.FaithfullyFlat) :
    ((moduleFamily R).toDescentData (fun _ : J ↦ φ.op)).IsEquivalence := by
  have h := Pseudofunctor.isEquivalence_toDescentData_iff_of_isEquivalence
    moduleAdjFamilyForgetStrongTrans (fun _ : J ↦ φ.op)
    (fun _ ↦ isEquivalence_moduleAdjFamilyForgetStrongTrans_app _)
  exact h.1 (isEquivalence_toDescentData_of_faithfullyFlat J φ hφ)

end TauCeti.CommAlgCat

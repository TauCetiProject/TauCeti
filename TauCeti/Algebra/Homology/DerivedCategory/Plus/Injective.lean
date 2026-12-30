/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives

/-!
# The bounded below derived category as a localization of complexes of injective objects

Let `C` be an abelian category with enough injectives. Mathlib presents the bounded below derived
category `D⁺(C)` as the localization of the bounded below complexes in `C` at the
quasi-isomorphisms. This file shows that `D⁺(C)` is also the localization of the category of bounded
below complexes of injective objects. In particular a natural transformation of functors on `D⁺(C)`
may be constructed, and compared with another, on complexes with injective terms.

## Main declarations

* `CochainComplex.Plus.injective_mapCochainComplexPlus_injectiveObjectι_obj_X`: the complex in `C`
  underlying a complex of injective objects has injective terms;
* `CochainComplex.Plus.isLocalization_mapCochainComplexPlus_injectiveObjectι_comp_Q`: `D⁺(C)` is the
  localization of the bounded below complexes of injective objects at the quasi-isomorphisms;
* `DerivedCategory.Plus.natTrans_ext_of_injective`: natural transformations of functors on `D⁺(C)`
  are determined by their values on complexes with injective terms.
-/

public section

open CategoryTheory Category Functor

variable {C : Type*} [Category* C] [Abelian C]

namespace CochainComplex.Plus

/-- The bounded below complex in `C` underlying a complex of injective objects has injective
terms. -/
lemma injective_mapCochainComplexPlus_injectiveObjectι_obj_X
    (K : CochainComplex.Plus (InjectiveObject C)) (n : ℤ) :
    Injective (((InjectiveObject.ι C).mapCochainComplexPlus.obj K).obj.X n) :=
  -- this term is the object of `C` underlying `K.obj.X n`, by the definitions of
  -- `Functor.mapCochainComplexPlus` and `Functor.mapHomologicalComplex`
  (K.obj.X n).property

/-- The bounded below derived category of a category with enough injectives is the localization of
the category of bounded below complexes of injective objects at the quasi-isomorphisms. -/
instance isLocalization_mapCochainComplexPlus_injectiveObjectι_comp_Q [EnoughInjectives C]
    [HasDerivedCategory C] :
    ((InjectiveObject.ι C).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).IsLocalization
      ((quasiIso C).inverseImage (InjectiveObject.ι C).mapCochainComplexPlus) := by
  let J := (InjectiveObject.ι C).mapHomotopyCategoryPlus
  let E := J ⋙ DerivedCategory.Plus.Qh
  have hE (K L : HomotopyCategory.Plus (InjectiveObject C)) :
      Function.Bijective (E.map : (K ⟶ L) → _) := by
    refine (DerivedCategory.Plus.Qh_map_bijective_of_isKInjective _ _ ?_).comp
      ((FullyFaithful.ofFullyFaithful J).map_bijective K L)
    obtain ⟨L, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective L
    -- `J` sends the class of `L` to the class of the image of `L` under
    -- `InjectiveObject.ι C`, by the definitions of `HomotopyCategory.Plus.quotient` and
    -- `Functor.mapHomotopyCategoryPlus`; that image is a bounded below complex of injectives
    exact inferInstanceAs (IsKInjective
      (((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj L.obj))
  have : E.Full := ⟨fun {K L} ↦ (hE K L).2⟩
  have : E.Faithful := ⟨fun {K L} _ _ h ↦ (hE K L).1 h⟩
  have : E.EssSurj := inferInstanceAs
    (((InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).EssSurj)
  have : E.IsEquivalence := { }
  let e : HomotopyCategory.Plus.quotient (InjectiveObject C) ⋙ E ≅
      (InjectiveObject.ι C).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q :=
    (associator _ _ _).symm ≪≫
      isoWhiskerRight (InjectiveObject.ι C).quotientCompMapHomotopyCategoryPlusIso _ ≪≫
        associator _ _ _ ≪≫ isoWhiskerLeft _ (DerivedCategory.Plus.quotientCompQhIso C)
  exact Functor.IsLocalization.of_iso _ e

end CochainComplex.Plus

namespace DerivedCategory.Plus

/-- Two natural transformations of functors on the bounded below derived category are equal if they
agree on bounded below complexes with injective terms. -/
lemma natTrans_ext_of_injective [EnoughInjectives C] [HasDerivedCategory C]
    {E : Type*} [Category* E] {F G : DerivedCategory.Plus C ⥤ E} {τ τ' : F ⟶ G}
    (h : ∀ K : CochainComplex.Plus C, (∀ n, Injective (K.obj.X n)) →
      τ.app (DerivedCategory.Plus.Q.obj K) = τ'.app (DerivedCategory.Plus.Q.obj K)) : τ = τ' :=
  Localization.natTrans_ext ((InjectiveObject.ι C).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q)
    ((CochainComplex.Plus.quasiIso C).inverseImage (InjectiveObject.ι C).mapCochainComplexPlus)
    fun K ↦ h _ (CochainComplex.Plus.injective_mapCochainComplexPlus_injectiveObjectι_obj_X K)

end DerivedCategory.Plus

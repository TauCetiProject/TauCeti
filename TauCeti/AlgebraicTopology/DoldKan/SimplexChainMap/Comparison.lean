/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DoldKan.Simplices
public import TauCeti.AlgebraicTopology.DoldKan.Cochain

/-!
# Naturality of the normalized-chain Dold–Kan comparison

The normalized simplex chain models of cochain complexes form a functor naturally isomorphic
to the connective Dold–Kan functor to simplicial sets.
-/

public noncomputable section

open CategoryTheory Opposite Simplicial AlgebraicTopology.DoldKan

universe u

namespace CochainComplex

variable (R : Type u) [CommRing R]

/-- The normalized simplex chain description is natural in the coefficient cochain complex. -/
def simplexChainMapsNatIso : simplexChainMapsFunctor R ≅ TauCeti.cochainToSSet R :=
  NatIso.ofComponents (fun K ↦ eqToIso (simplexChainMapsFunctor_obj K) ≪≫
    K.simplexChainMapsIso ≪≫ (eqToIso (TauCeti.cochainToSSet_obj R K)).symm) fun {K L} f ↦ by
    -- Transport the naturality statement to the concrete normalized chain and Dold–Kan models.
    have naturality (A B P Q : SSet.{u}) (hA : A = K.simplexChainMaps)
        (hB : B = L.simplexChainMaps) (hP : P = _)
        (hQ : Q = _) (φ : A ⟶ B) (ψ : P ⟶ Q)
        (hA' : ∀ Δ, A.obj Δ = K.SimplexChainMap Δ.unop.len)
        (hB' : ∀ Δ, B.obj Δ = L.SimplexChainMap Δ.unop.len)
        (hφ : ∀ Δ (g : A.obj Δ),
          φ.app Δ g = cast (hB' Δ).symm ((cast (hA' Δ) g).postcomp f))
        (hψ : ψ ≫ eqToHom hQ = eqToHom hP ≫ Functor.whiskerRight
          (Idempotents.DoldKan.Γ.map
            ((ComplexShape.embeddingDownNat.truncLE'Functor (ModuleCat.{u} R)).map f))
            (forget (ModuleCat.{u} R))) :
        φ ≫ (eqToIso hB ≪≫ L.simplexChainMapsIso ≪≫ (eqToIso hQ).symm).hom =
          (eqToIso hA ≪≫ K.simplexChainMapsIso ≪≫ (eqToIso hP).symm).hom ≫ ψ := by
      subst A B P Q
      simp only [eqToIso_refl, Iso.refl_trans, Iso.refl_symm] at *
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hψ
      rw [hψ]
      ext Δ : 1
      apply ConcreteCategory.hom_ext
      intro g
      simp only [NatTrans.comp_app, types_comp_apply]
      erw [simplexChainMapsIso_hom_app_apply, hφ, simplexChainMapsIso_hom_app_apply]
      exact simplexChainMapEquiv_postcomp g f
    exact naturality _ _ _ _ (simplexChainMapsFunctor_obj K) (simplexChainMapsFunctor_obj L)
      (TauCeti.cochainToSSet_obj R K) (TauCeti.cochainToSSet_obj R L)
      ((simplexChainMapsFunctor R).map f) ((TauCeti.cochainToSSet R).map f)
      (simplexChainMapsFunctor_obj_obj K) (simplexChainMapsFunctor_obj_obj L)
      (simplexChainMapsFunctor_map_app_apply f) (TauCeti.cochainToSSet_map_comp_eqToHom R f)

/-- The natural comparison has the prescribed simplex-chain comparison as its component. -/
theorem simplexChainMapsNatIso_app (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    (simplexChainMapsNatIso R).app K = eqToIso (simplexChainMapsFunctor_obj K) ≪≫
      K.simplexChainMapsIso ≪≫ (eqToIso (TauCeti.cochainToSSet_obj R K)).symm :=
  (rfl)

/-- The natural comparison in terms of the maps of the two explicit simplex-chain models. -/
@[reassoc]
theorem simplexChainMapsIso_comp_cochainToSSet_map {K L : CochainComplex (ModuleCat.{u} R) ℤ}
    (f : K ⟶ L) :
    simplexChainMapsMap f ≫ L.simplexChainMapsIso.hom ≫
        eqToHom (TauCeti.cochainToSSet_obj R L).symm =
      K.simplexChainMapsIso.hom ≫ eqToHom (TauCeti.cochainToSSet_obj R K).symm ≫
        (TauCeti.cochainToSSet R).map f := by
  have h := NatTrans.naturality (simplexChainMapsNatIso R).hom f
  simp only [← Iso.app_hom, simplexChainMapsNatIso_app, Iso.trans_hom, eqToIso.hom,
    Iso.symm_hom, eqToIso.inv, Category.assoc, simplexChainMapsFunctor_map_comp_eqToHom_assoc] at h
  exact (cancel_epi (eqToHom (simplexChainMapsFunctor_obj K))).1 h

end CochainComplex

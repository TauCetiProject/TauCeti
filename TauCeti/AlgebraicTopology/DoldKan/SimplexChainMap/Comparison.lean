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

variable (R : Type u) [Ring R]

/-- The simplex-chain comparison with the connective Dold–Kan functor is natural in the
coefficient cochain complex. -/
@[reassoc]
theorem simplexChainMapsMap_comp_simplexChainMapsIso_hom
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ L) :
    simplexChainMapsMap f ≫ L.simplexChainMapsIso.hom ≫
        eqToHom (TauCeti.cochainToSSet_obj R L).symm =
      K.simplexChainMapsIso.hom ≫ eqToHom (TauCeti.cochainToSSet_obj R K).symm ≫
        (TauCeti.cochainToSSet R).map f := by
  rw [← cancel_mono (eqToHom (TauCeti.cochainToSSet_obj R L))]
  simp only [Category.assoc, TauCeti.cochainToSSet_map_comp_eqToHom, eqToHom_trans,
    eqToHom_trans_assoc, eqToHom_refl, Category.comp_id, Category.id_comp]
  ext Δ : 1
  apply ConcreteCategory.hom_ext
  intro g
  simp only [NatTrans.comp_app, types_comp_apply]
  rw [simplexChainMapsIso_hom_app_apply, simplexChainMapsMap_app,
    simplexChainMapsIso_hom_app_apply]
  exact simplexChainMapEquiv_postcomp g f

/-- The normalized simplex chain description is natural in the coefficient cochain complex. -/
def simplexChainMapsNatIso : simplexChainMapsFunctor R ≅ TauCeti.cochainToSSet R :=
  NatIso.ofComponents (fun K ↦ eqToIso (simplexChainMapsFunctor_obj K) ≪≫
    K.simplexChainMapsIso ≪≫ (eqToIso (TauCeti.cochainToSSet_obj R K)).symm) fun f ↦ by
    simp only [Iso.trans_hom, eqToIso.hom, Iso.symm_hom, eqToIso.inv, Category.assoc,
      simplexChainMapsFunctor_map_comp_eqToHom_assoc,
      simplexChainMapsMap_comp_simplexChainMapsIso_hom]

/-- The natural comparison has the prescribed simplex-chain comparison as its component. -/
theorem simplexChainMapsNatIso_app (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    (simplexChainMapsNatIso R).app K = eqToIso (simplexChainMapsFunctor_obj K) ≪≫
      K.simplexChainMapsIso ≪≫ (eqToIso (TauCeti.cochainToSSet_obj R K)).symm :=
  (rfl)

end CochainComplex

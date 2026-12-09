/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.Excision

/-!
# Changing the coefficients near a set: composites and smaller neighbourhoods

Let `K` be a subset of a space `X` whose closure lies in an open set `U`, and let `e` identify the
restrictions to `U` of two local coefficient systems `L` and `L'`. Relative homology modulo the
complement of `K` only sees the coefficients near `K`, so `e` induces an isomorphism
`Hₘ(X, X ∖ K; L) ≅ Hₘ(X, X ∖ K; L')` (`TopPair.twistedHomologyComplIsoOfRestrictIso`). This file
proves two of its basic properties:

* it sends a composite of identifications to the composite of the isomorphisms
  (`TopPair.twistedHomologyComplIsoOfRestrictIso_trans`);
* it does not depend on the neighbourhood: for an open `U' ⊆ U` still containing the closure of
  `K`, an identification on `U'` which agrees with `e` on every fibre induces the same isomorphism
  (`TopPair.twistedHomologyComplIsoOfRestrictIso_eq_of_subset`).

Together they compare constructions on local homology made through identifications of a local
system with constant systems on different neighbourhoods, as in the coefficient extension of
`TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.CoefficientExtension`.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.1 (excision) and Section 3.H (local coefficients).
-/

public section

noncomputable section

open CategoryTheory Topology

universe u v w

namespace TopPair

open TauCeti TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {X : TopCat.{v}} {U K : Set X}
  {L L' L'' : LocalCoefficientSystem.{u, v, max v w} R X}

/-- **Changing the coefficients near a set respects composites.** The isomorphism induced by a
composite `e ≪≫ e'` of identifications on `U` is the composite of the isomorphisms induced by `e`
and by `e'`. -/
lemma twistedHomologyComplIsoOfRestrictIso_trans (hU : IsOpen U) (hKU : closure K ⊆ U)
    (e : (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj L ≅
      (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj L')
    (e' : (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj L' ≅
      (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj L'')
    (m : ℕ) :
    twistedHomologyComplIsoOfRestrictIso hU hKU (e ≪≫ e') m =
      twistedHomologyComplIsoOfRestrictIso hU hKU e m ≪≫
        twistedHomologyComplIsoOfRestrictIso hU hKU e' m := by
  have := isIso_twistedHomologyMap_excisionMap_of_closure_subset L hU hKU m
  ext : 1
  rw [Iso.trans_hom, ← cancel_epi (twistedHomologyMap (excisionMap U Kᶜ) L m),
    twistedHomologyMap_excisionMap_comp_twistedHomologyComplIsoOfRestrictIso_hom,
    twistedHomologyMap_excisionMap_comp_twistedHomologyComplIsoOfRestrictIso_hom_assoc,
    twistedHomologyMap_excisionMap_comp_twistedHomologyComplIsoOfRestrictIso_hom,
    ← twistedHomologyCoefficientMap_comp_assoc]
  congr 2

/-- **Changing the coefficients near a set does not depend on the neighbourhood.** Let `U' ⊆ U` be
open with the closure of `K` in `U'`, let `e` identify `L` and `L'` on `U`, and let `e'` identify
them on `U'` with the same component as `e` at every point of `U'`. Then `e` and `e'` induce the
same isomorphism `Hₘ(X, X ∖ K; L) ≅ Hₘ(X, X ∖ K; L')`. -/
lemma twistedHomologyComplIsoOfRestrictIso_eq_of_subset {U' : Set X} (hU : IsOpen U)
    (hU' : IsOpen U') (hUU : U' ⊆ U) (hKU' : closure K ⊆ U')
    (e : (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj L ≅
      (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj L')
    (e' : (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U', X))).obj L ≅
      (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U', X))).obj L')
    (he : ∀ y : TopCat.of U', e'.hom.app (FundamentalGroupoid.mk y) =
      e.hom.app (FundamentalGroupoid.mk ⟨y.val, hUU y.property⟩))
    (m : ℕ) :
    twistedHomologyComplIsoOfRestrictIso hU' hKU' e' m =
      twistedHomologyComplIsoOfRestrictIso hU (hKU'.trans hUU) e m := by
  -- The inclusion `(U', U' ∖ K) ⟶ (U, U ∖ K)`, written out so that its ambient component is the
  -- inclusion `U' → U` up to unfolding, as the fibres of the pulled-back systems require.
  let f : interPair U' Kᶜ ⟶ interPair U Kᶜ :=
    ofHom (TopCat.ofHom ⟨Set.inclusion hUU, continuous_inclusion hUU⟩)
      (TopCat.ofHom ⟨fun z ↦ ⟨Set.inclusion hUU z.val, z.property⟩, by fun_prop⟩) (by ext; rfl)
  have hfac : f ≫ excisionMap U Kᶜ = excisionMap U' Kᶜ := by
    ext : 2 <;> rfl
  have h₁ := twistedHomologyMap_comp_of_comp_eq f (excisionMap U Kᶜ) (K := L) hfac m
  have h₁' := twistedHomologyMap_comp_of_comp_eq f (excisionMap U Kᶜ) (K := L') hfac m
  have hU'sq := twistedHomologyMap_excisionMap_comp_twistedHomologyComplIsoOfRestrictIso_hom
    hU' hKU' e' m
  have hUsq := twistedHomologyMap_excisionMap_comp_twistedHomologyComplIsoOfRestrictIso_hom
    hU (hKU'.trans hUU) e m
  have hnat := twistedHomologyMap_naturality f
    ((LocalCoefficientSystem.pullback (Hom.fst (excisionMap U Kᶜ)).hom).obj L)
    (eqToHom (pullback_obj_fst_excisionMap U Kᶜ L) ≫ e.hom ≫
      eqToHom (pullback_obj_fst_excisionMap U Kᶜ L').symm) m
  -- The two coefficient changes on `(U', U' ∖ K)` agree fibrewise, where both are `e`.
  have hcoeff :
      (interPair U' Kᶜ).twistedHomologyCoefficientMap
          ((fstPullbackCompIso f (excisionMap U Kᶜ) L).inv ≫ eqToHom (congrArg (fun h ↦
            (LocalCoefficientSystem.pullback (Hom.fst h).hom).obj L) hfac)) m ≫
        (interPair U' Kᶜ).twistedHomologyCoefficientMap
          (eqToHom (pullback_obj_fst_excisionMap U' Kᶜ L) ≫ e'.hom ≫
            eqToHom (pullback_obj_fst_excisionMap U' Kᶜ L').symm) m =
      (interPair U' Kᶜ).twistedHomologyCoefficientMap
          ((LocalCoefficientSystem.pullback (Hom.fst f).hom).map
            (eqToHom (pullback_obj_fst_excisionMap U Kᶜ L) ≫ e.hom ≫
              eqToHom (pullback_obj_fst_excisionMap U Kᶜ L').symm)) m ≫
        (interPair U' Kᶜ).twistedHomologyCoefficientMap
          ((fstPullbackCompIso f (excisionMap U Kᶜ) L').inv ≫ eqToHom (congrArg (fun h ↦
            (LocalCoefficientSystem.pullback (Hom.fst h).hom).obj L') hfac)) m := by
    rw [← twistedHomologyCoefficientMap_comp, ← twistedHomologyCoefficientMap_comp]
    congr 1
    ext y : 2
    simp only [NatTrans.comp_app, eqToHom_app]
    erw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, he,
      fstPullbackCompIso_inv_app, fstPullbackCompIso_inv_app]
    rfl
  have := isIso_twistedHomologyMap_excisionMap_of_closure_subset L hU' hKU' m
  ext : 1
  rw [← cancel_epi (twistedHomologyMap (excisionMap U' Kᶜ) L m)]
  refine hU'sq.trans ?_
  rw [← cancel_epi ((interPair U' Kᶜ).twistedHomologyCoefficientMap
      ((fstPullbackCompIso f (excisionMap U Kᶜ) L).inv ≫ eqToHom (congrArg (fun h ↦
        (LocalCoefficientSystem.pullback (Hom.fst h).hom).obj L) hfac)) m)]
  exact ((reassoc_of% hcoeff) _).trans <| (congrArg (_ ≫ ·) h₁'.symm).trans <|
    ((reassoc_of% hnat) _).symm.trans <| (congrArg (_ ≫ ·) hUsq.symm).trans <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _)

end TopPair

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Padic.ResidueField
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Plus.Stalk
public import TauCeti.Topology.Sheaves.QuotientNat

import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.Topology.Algebra.Valued.ValuationSubringQuotient

/-!
# Integral structure sheaves modulo `p^n` along residue-preserving homeomorphisms

For a pre-adic space `X` and `m : ℕ`, `TauCeti.PreAdicSpace.plusQuotientNatSheaf X m` is the
quotient sheaf `𝒪_X⁺ / m`. A morphism `f : X ⟶ Y` of pre-adic spaces induces a morphism of quotient
sheaves `𝒪_Y⁺ / m ⟶ f_* (𝒪_X⁺ / m)` (`TauCeti.PreAdicSpace.Hom.plusQuotientNatSheafMap`).

On a locally affinoid pre-adic space `X`, the composite of the integral stalk identification,
reduction modulo the maximal ideal, and completion defines the completed residue map
`(𝒪_X⁺)_x →+* K(x)⁺` (`TauCeti.PreAdicSpace.plusStalkCompletedResidue`). For any germ
`ϖ ∈ (𝒪_X⁺)_x` whose image in `𝒪_{X,x}` is a unit, reduction modulo `ϖ` ignores the maximal ideal
of `𝒪_{X,x}` and completion does not alter `k(x)⁺ / ϖ`, giving an isomorphism
`(𝒪_X⁺)_x ⧸ (ϖ) ≃+* K(x)⁺ ⧸ (ϖ)`
(`TauCeti.PreAdicSpace.plusStalkQuotientToCompletionEquiv`). This comparison is natural in `f`
whenever the uncompleted residue-field map `k(f(x)) → k(x)` is continuous for the valuation
topologies (`TauCeti.PreAdicSpace.Hom.plusStalkQuotientToCompletionEquiv_quotientMap`).

When `f` is a homeomorphism of locally affinoid pre-adic spaces over `Spa(ℚ_p, ℤ_p)` that induces a
surjective (hence bijective, valuation-subring-preserving) map of completed residue fields
`K(f(x)) →+* K(x)` for every `x ∈ X`, continuity of the uncompleted residue-field map
`k(f(x)) → k(x)` follows automatically from
`TauCeti.PreAdicSpace.Hom.continuous_withValMap_residueFieldMap_of_hom_spaPadic`. Hence the stalk
maps of `𝒪_Y⁺ / p^n ⟶ f_* (𝒪_X⁺ / p^n)` are isomorphisms, and since `f` is a homeomorphism, the
sheaf morphism is an isomorphism
(`TauCeti.PreAdicSpace.Hom.isIso_plusQuotientNatSheafMap_pow_of_hom_spaPadic`).

A more general version (`TauCeti.PreAdicSpace.Hom.isIso_plusQuotientNatSheafMap`) works for any
universe `u` and any `m : ℕ` invertible on the stalks of `Y`, given that each uncompleted
residue-field map `k(f(x)) → k(x)` is continuous for the valuation topologies and its induced map
`K(f(x)) →+* K(x)` on completions is surjective.

## Main definitions

* `TauCeti.PreAdicSpace.plusQuotientNatSheaf`: the quotient sheaf `𝒪_X⁺ / m`.
* `TauCeti.PreAdicSpace.Hom.plusQuotientNatSheafMap`: `𝒪_Y⁺ / m ⟶ f_* (𝒪_X⁺ / m)`.
* `TauCeti.PreAdicSpace.plusStalkCompletedResidue`: the completed residue map `(𝒪_X⁺)_x →+* K(x)⁺`.
* `TauCeti.PreAdicSpace.plusStalkQuotientToCompletionEquiv`: `(𝒪_X⁺)_x ⧸ (ϖ) ≃+* K(x)⁺ ⧸ (ϖ)`.

## Main results

* `TauCeti.PreAdicSpace.Hom.plusQuotientNatSheafMap_def`: characterization via
  `TopCat.Presheaf.quotientNatSheafMap`.
* `TauCeti.PreAdicSpace.coe_plusStalkCompletedResidue` and
  `TauCeti.PreAdicSpace.Hom.plusStalkCompletedResidue_stalkPushforward_plusPresheafMap`:
  evaluation and naturality of `plusStalkCompletedResidue`.
* `TauCeti.PreAdicSpace.plusStalkQuotientToCompletionEquiv_mk`: evaluation on quotient classes.
* `TauCeti.PreAdicSpace.Hom.plusStalkQuotientToCompletionEquiv_quotientMap`: naturality of
  `plusStalkQuotientToCompletionEquiv` with respect to `completedValuationSubringMap`.
* `TauCeti.PreAdicSpace.Hom.isIso_plusQuotientNatSheafMap`: `𝒪_Y⁺ / m ⟶ f_* (𝒪_X⁺ / m)` is an
  isomorphism for a homeomorphism when `m` is invertible on the stalks of `Y`, each uncompleted
  residue-field map is continuous for the valuation topologies, and its induced map on completions
  is surjective.
* `TauCeti.PreAdicSpace.Hom.isIso_plusQuotientNatSheafMap_pow_of_hom_spaPadic`: for a
  homeomorphism `f : X ⟶ Y` of locally affinoid pre-adic spaces over `Spa(ℚ_p, ℤ_p)` inducing
  isomorphisms of completed residue fields, `𝒪_Y⁺ / p^n ⟶ f_* (𝒪_X⁺ / p^n)` is an isomorphism for
  every `n : ℕ`.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics
  Studies 207 (2020), Lecture 10, §10.2, Lemma 10.2.2.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), §8.1.
-/

public section

open CategoryTheory Opposite TopologicalSpace

namespace TauCeti.PreAdicSpace

universe u

/-! ### Integral structure sheaves modulo `m` and `p^n` -/

/-- The sheaf `𝒪_X⁺ / m` on `X`, obtained by sheafifying `U ↦ 𝒪_X⁺(U) ⧸ (m)`. -/
noncomputable abbrev plusQuotientNatSheaf (X : PreAdicSpace.{u}) (m : ℕ) :
    TopCat.Sheaf CommRingCat.{u} X.toTopCat :=
  TopCat.Presheaf.quotientNatSheaf X.plusPresheaf m

/-- The morphism of sheaves `𝒪_Y⁺ / m ⟶ f_* (𝒪_X⁺ / m)` induced by `f : X ⟶ Y`. -/
noncomputable def Hom.plusQuotientNatSheafMap {X Y : PreAdicSpace.{u}} (f : X ⟶ Y) (m : ℕ) :
    Y.plusQuotientNatSheaf m ⟶
      (TopCat.Sheaf.pushforward CommRingCat.{u} f.base).obj (X.plusQuotientNatSheaf m) :=
  TopCat.Presheaf.quotientNatSheafMap f.base f.plusPresheafMap m

/-- `plusQuotientNatSheafMap` is the quotient sheaf map induced by `f.plusPresheafMap`. -/
theorem Hom.plusQuotientNatSheafMap_def {X Y : PreAdicSpace.{u}} (f : X ⟶ Y) (m : ℕ) :
    f.plusQuotientNatSheafMap m =
      TopCat.Presheaf.quotientNatSheafMap f.base f.plusPresheafMap m :=
  (rfl)

/-- The canonical ring homomorphism `(𝒪_X⁺)_x →+* K(x)⁺` from the stalk of `𝒪_X⁺` at `x` to the
valuation subring of the completed residue field `K(x)`. -/
noncomputable def plusStalkCompletedResidue (X : PreAdicSpace.{u}) (x : X) :
    X.plusPresheaf.stalk x →+*
      (Valued.v : Valuation (X.valuation x).valuation.Completion _).valuationSubring :=
  (Valued.valuationSubringToCompletion.comp
    ((WithVal.equiv (X.valuation x).valuation).valuationSubringComap
      (X.valuation x).valuation.valuationSubring).symm.toRingHom).comp
    ((X.plusStalkResidue x).comp (X.plusStalkEquiv x).toRingHom)

/-- Evaluation of `plusStalkCompletedResidue` in the completed residue field `K(x)`. -/
theorem coe_plusStalkCompletedResidue (X : PreAdicSpace.{u}) (x : X)
    (a : X.plusPresheaf.stalk x) :
    ((X.plusStalkCompletedResidue x a :
        (Valued.v : Valuation (X.valuation x).valuation.Completion _).valuationSubring) :
      (X.valuation x).valuation.Completion) =
      ((WithVal.toVal (X.valuation x).valuation
        (IsLocalRing.residue _ (X.plusStalkEquiv x a).val) :
          WithVal (X.valuation x).valuation) : (X.valuation x).valuation.Completion) := by
  have h1 : X.plusStalkCompletedResidue x a =
      Valued.valuationSubringToCompletion
        (((WithVal.equiv (X.valuation x).valuation).valuationSubringComap
          (X.valuation x).valuation.valuationSubring).symm
          (X.plusStalkResidue x (X.plusStalkEquiv x a))) := rfl
  -- `WithVal.equiv.symm` is `WithVal.toVal`, and `valuationSubringComap.symm` preserves underlying
  -- elements; chain with `exact` to avoid implicit-transparency mismatch on the stalk carrier.
  exact (congrArg Subtype.val h1).trans
    ((Valued.coe_valuationSubringToCompletion _).trans
      (congrArg (fun k ↦ ((WithVal.toVal (X.valuation x).valuation k :
        WithVal (X.valuation x).valuation) : (X.valuation x).valuation.Completion))
        (X.coe_plusStalkResidue (X.plusStalkEquiv x a))))

/-- `plusStalkCompletedResidue` is natural with respect to morphisms whose uncompleted residue-field
map is continuous for the valuation topologies. -/
theorem Hom.plusStalkCompletedResidue_stalkPushforward_plusPresheafMap
    {X Y : PreAdicSpace.{u}} (f : X ⟶ Y) (x : X)
    (hcont : Continuous (WithVal.map (Y.valuation (f.base x)).valuation
      (X.valuation x).valuation (f.residueFieldMap x)))
    (a : Y.plusPresheaf.stalk (f.base x)) :
    X.plusStalkCompletedResidue x
        (((TopCat.Presheaf.stalkFunctor CommRingCat.{u} (f.base x)).map f.plusPresheafMap ≫
          TopCat.Presheaf.stalkPushforward CommRingCat.{u} f.base X.plusPresheaf x) a) =
      f.completedValuationSubringMap x hcont (Y.plusStalkCompletedResidue (f.base x) a) := by
  apply Subtype.ext
  rw [coe_plusStalkCompletedResidue, Hom.coe_completedValuationSubringMap,
    coe_plusStalkCompletedResidue, f.completedResidueFieldMap_coe x hcont,
    WithVal.map_apply, WithVal.ofVal_toVal, f.residueFieldMap_residue x,
    ← coe_plusStalkEquiv_stalkPushforward_plusPresheafMap f x a]

/-- For a locally affinoid pre-adic space `X`, a point `x`, and a germ `ϖ ∈ (𝒪_X⁺)_x` whose image
in `𝒪_{X,x}` is a unit, the completed residue map identifies `(𝒪_X⁺)_x ⧸ (ϖ)` with `K(x)⁺ ⧸ (ϖ)`. -/
noncomputable def plusStalkQuotientToCompletionEquiv (X : PreAdicSpace.{u})
    (hX : isLocallyAffinoid X) (x : X) (ϖ : X.plusPresheaf.stalk x)
    (hϖ : IsUnit (X.plusStalkEquiv x ϖ).val) :
    X.plusPresheaf.stalk x ⧸ Ideal.span {ϖ} ≃+*
      (Valued.v : Valuation (X.valuation x).valuation.Completion _).valuationSubring ⧸
        Ideal.span {X.plusStalkCompletedResidue x ϖ} :=
  let v := (X.valuation x).valuation
  let vSubW := (Valued.v : Valuation (WithVal v) _).valuationSubring
  let ϖ' := X.plusStalkEquiv x ϖ
  let ϖW : vSubW := ((WithVal.equiv v).valuationSubringComap v.valuationSubring).symm
    (X.plusStalkResidue x ϖ')
  have hϖ_ne : (ϖW : WithVal v) ≠ 0 := by
    have h := (hϖ.map (IsLocalRing.residue _)).ne_zero
    rw [← X.coe_plusStalkResidue ϖ'] at h
    intro h0
    have h0' : (WithVal.equiv v).symm
        (X.plusStalkResidue x ϖ' : IsLocalRing.ResidueField _) = 0 := h0
    exact h ((WithVal.equiv v).symm.injective (h0'.trans (map_zero _).symm))
  let ePlus := Ideal.quotientEquiv (Ideal.span {ϖ}) (Ideal.span {ϖ'}) (X.plusStalkEquiv x) (by
    rw [Ideal.map_span, Set.image_singleton]; rfl)
  let eRes := (Ideal.quotEquivOfEq (by rw [pow_one] : Ideal.span {ϖ'} = Ideal.span {ϖ' ^ 1})).trans
    ((X.plusStalkQuotientEquiv x hX hϖ 1).trans
      (Ideal.quotEquivOfEq (by rw [pow_one] :
        Ideal.span {X.plusStalkResidue x ϖ' ^ 1} = Ideal.span {X.plusStalkResidue x ϖ'})))
  let eWith := Ideal.quotientEquiv (Ideal.span {X.plusStalkResidue x ϖ'}) (Ideal.span {ϖW})
    ((WithVal.equiv v).valuationSubringComap v.valuationSubring).symm (by
      rw [Ideal.map_span, Set.image_singleton]; rfl)
  ((ePlus.trans eRes).trans eWith).trans (Valued.valuationSubringQuotientCompletionEquiv hϖ_ne)

/-- Evaluation of `plusStalkQuotientToCompletionEquiv` on quotient classes. -/
theorem plusStalkQuotientToCompletionEquiv_mk (X : PreAdicSpace.{u})
    (hX : isLocallyAffinoid X) (x : X) (ϖ : X.plusPresheaf.stalk x)
    (hϖ : IsUnit (X.plusStalkEquiv x ϖ).val) (a : X.plusPresheaf.stalk x) :
    X.plusStalkQuotientToCompletionEquiv hX x ϖ hϖ (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (X.plusStalkCompletedResidue x a) := by
  unfold plusStalkQuotientToCompletionEquiv
  -- `Ideal.quotientEquiv_mk` and `Ideal.quotEquivOfEq_mk` are definitional; rewrite only
  -- `plusStalkQuotientEquiv_mk` and `valuationSubringQuotientCompletionEquiv_mk`.
  exact (congrArg _ (congrArg _ (congrArg _
      (X.plusStalkQuotientEquiv_mk hX hϖ 1 (X.plusStalkEquiv x a))))).trans
    (Valued.valuationSubringQuotientCompletionEquiv_mk _ _)

/-- Under `plusStalkQuotientToCompletionEquiv`, the stalk map of `f.plusPresheafMap` sending `ϖY`
to `ϖX` corresponds to the quotient map induced by `f.completedValuationSubringMap`. -/
theorem Hom.plusStalkQuotientToCompletionEquiv_quotientMap {X Y : PreAdicSpace.{u}}
    (hX : isLocallyAffinoid X) (hY : isLocallyAffinoid Y) (f : X ⟶ Y) (x : X)
    (ϖY : Y.plusPresheaf.stalk (f.base x)) (ϖX : X.plusPresheaf.stalk x)
    (hϖeq : ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} (f.base x)).map f.plusPresheafMap ≫
      TopCat.Presheaf.stalkPushforward CommRingCat.{u} f.base X.plusPresheaf x) ϖY = ϖX)
    (hϖY : IsUnit (Y.plusStalkEquiv (f.base x) ϖY).val)
    (hcont : Continuous (WithVal.map (Y.valuation (f.base x)).valuation
      (X.valuation x).valuation (f.residueFieldMap x)))
    (q : Y.plusPresheaf.stalk (f.base x) ⧸ Ideal.span {ϖY}) :
    X.plusStalkQuotientToCompletionEquiv hX x ϖX
        (by
          rw [← hϖeq, coe_plusStalkEquiv_stalkPushforward_plusPresheafMap]
          exact hϖY.map (f.stalkMap x).hom)
        (Ideal.quotientMap (Ideal.span {ϖX})
          ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} (f.base x)).map f.plusPresheafMap ≫
            TopCat.Presheaf.stalkPushforward CommRingCat.{u} f.base X.plusPresheaf x).hom
          (Ideal.span_singleton_le_iff_mem _ |>.mpr (by
            rw [Ideal.mem_comap]
            change ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} (f.base x)).map
                f.plusPresheafMap ≫
              TopCat.Presheaf.stalkPushforward CommRingCat.{u} f.base X.plusPresheaf x) ϖY ∈
              Ideal.span {ϖX}
            rw [hϖeq]
            exact Ideal.subset_span (Set.mem_singleton _))) q) =
      Ideal.quotientMap (Ideal.span {X.plusStalkCompletedResidue x ϖX})
        (f.completedValuationSubringMap x hcont)
        (Ideal.span_singleton_le_iff_mem _ |>.mpr (by
          rw [Ideal.mem_comap,
            ← f.plusStalkCompletedResidue_stalkPushforward_plusPresheafMap x hcont ϖY, hϖeq]
          exact Ideal.subset_span (Set.mem_singleton _)))
        (Y.plusStalkQuotientToCompletionEquiv hY (f.base x) ϖY hϖY q) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  -- `(stalkFunctor _ _).obj` and `.stalk` agree definitionally, so `rw` at implicit
  -- transparency cannot match `Ideal.quotientMap_mk` directly.
  erw [Ideal.quotientMap_mk]
  rw [plusStalkQuotientToCompletionEquiv_mk, plusStalkQuotientToCompletionEquiv_mk,
    Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _)
    (f.plusStalkCompletedResidue_stalkPushforward_plusPresheafMap x hcont a)

/-- For a morphism `f : X ⟶ Y` of locally affinoid pre-adic spaces, if `m` is invertible in
`𝒪_{Y, f(x)}`, the uncompleted residue-field map `k(f(x)) → k(x)` is continuous for the valuation
topologies, and its induced map `K(f(x)) →+* K(x)` on completions is surjective, then the induced
map `(𝒪_Y⁺)_{f(x)} ⧸ (m) → (𝒪_X⁺)_x ⧸ (m)` is bijective. -/
private theorem Hom.bijective_quotientMap_plusStalk {X Y : PreAdicSpace.{u}}
    (hX : isLocallyAffinoid X) (hY : isLocallyAffinoid Y) (f : X ⟶ Y) (m : ℕ) (x : X)
    (hm : IsUnit (m : Y.toRingPresheafedSpace.presheaf.stalk (f.base x)))
    (hcont : Continuous (WithVal.map (Y.valuation (f.base x)).valuation (X.valuation x).valuation
      (f.residueFieldMap x)))
    (hsurj : Function.Surjective (f.completedResidueFieldMap x hcont)) :
    Function.Bijective
      (Ideal.quotientMap (Ideal.span {(m : X.plusPresheaf.stalk x)})
        ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} (f.base x)).map f.plusPresheafMap ≫
          TopCat.Presheaf.stalkPushforward CommRingCat.{u} f.base X.plusPresheaf x).hom
        Ideal.span_natCast_le_comap) := by
  have hmY : IsUnit (Y.plusStalkEquiv (f.base x) (m : Y.plusPresheaf.stalk (f.base x))).val := by
    simpa only [map_natCast, OneMemClass.coe_eq_one, Nat.cast_eq_one, SubringClass.coe_natCast]
      using hm
  have hmeq : ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} (f.base x)).map f.plusPresheafMap ≫
      TopCat.Presheaf.stalkPushforward CommRingCat.{u} f.base X.plusPresheaf x)
      (m : Y.plusPresheaf.stalk (f.base x)) = (m : X.plusPresheaf.stalk x) := map_natCast _ m
  let eKY := Y.plusStalkQuotientToCompletionEquiv hY (f.base x) (m : _) hmY
  let eKX := X.plusStalkQuotientToCompletionEquiv hX x (m : _) (by
    rw [← hmeq, coe_plusStalkEquiv_stalkPushforward_plusPresheafMap]
    exact hmY.map (f.stalkMap x).hom)
  let eK := Ideal.quotientEquiv
    (Ideal.span {Y.plusStalkCompletedResidue (f.base x) (m : _)})
    (Ideal.span {X.plusStalkCompletedResidue x (m : _)})
    (RingEquiv.ofBijective _ (f.completedValuationSubringMap_bijective_of_surjective x hcont hsurj))
    (by
      rw [Ideal.map_span, Set.image_singleton]
      exact (congrArg (fun z ↦ Ideal.span {z})
        ((f.plusStalkCompletedResidue_stalkPushforward_plusPresheafMap x hcont (m : _)).symm.trans
          (congrArg (X.plusStalkCompletedResidue x) hmeq))).symm)
  have hcomp : (eKX ∘ Ideal.quotientMap (Ideal.span {(m : X.plusPresheaf.stalk x)})
      ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} (f.base x)).map f.plusPresheafMap ≫
        TopCat.Presheaf.stalkPushforward CommRingCat.{u} f.base X.plusPresheaf x).hom
      Ideal.span_natCast_le_comap) = eK ∘ eKY :=
    funext (f.plusStalkQuotientToCompletionEquiv_quotientMap hX hY x (m : _) (m : _) hmeq hmY hcont)
  have hbij : Function.Bijective
      (eKX ∘ Ideal.quotientMap (Ideal.span {(m : X.plusPresheaf.stalk x)})
        ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} (f.base x)).map f.plusPresheafMap ≫
          TopCat.Presheaf.stalkPushforward CommRingCat.{u} f.base X.plusPresheaf x).hom
        Ideal.span_natCast_le_comap) := by
    rw [hcomp]
    exact eK.bijective.comp eKY.bijective
  exact (Function.Bijective.of_comp_iff' eKX.bijective _).mp hbij

/-- **Integral structure sheaves modulo `m` along a residue-preserving homeomorphism.** Let
`f : X ⟶ Y` be a morphism of locally affinoid pre-adic spaces which is a homeomorphism of
underlying spaces, and let `m : ℕ` be invertible in every stalk `𝒪_{Y, f(x)}`. If, for every
`x ∈ X`, the uncompleted residue-field map `k(f(x)) → k(x)` is continuous for the valuation
topologies and its induced map on completed residue fields `K(f(x)) →+* K(x)` is surjective (hence
an isomorphism carrying `K(f(x))⁺` onto `K(x)⁺`), then the morphism of quotient sheaves
`𝒪_Y⁺ / m ⟶ f_* (𝒪_X⁺ / m)` is an isomorphism. -/
theorem Hom.isIso_plusQuotientNatSheafMap {X Y : PreAdicSpace.{u}}
    (hX : isLocallyAffinoid X) (hY : isLocallyAffinoid Y)
    (f : X ⟶ Y) (hf : IsHomeomorph f.base) (m : ℕ)
    (hm : ∀ x : X, IsUnit (m : Y.toRingPresheafedSpace.presheaf.stalk (f.base x)))
    (hcont : ∀ x : X, Continuous (WithVal.map (Y.valuation (f.base x)).valuation
      (X.valuation x).valuation (f.residueFieldMap x)))
    (hsurj : ∀ x : X, Function.Surjective (f.completedResidueFieldMap x (hcont x))) :
    IsIso (f.plusQuotientNatSheafMap m) :=
  TopCat.Presheaf.isIso_quotientNatSheafMap_of_isInducing_of_surjective hf.isInducing hf.surjective
    f.plusPresheafMap m
    fun x ↦ f.bijective_quotientMap_plusStalk hX hY m x (hm x) (hcont x) (hsurj x)

/-- **Integral structure sheaves modulo `p^n` along a residue-preserving homeomorphism**
(Scholze–Weinstein, Lemma 10.2.2). Let `f : X ⟶ Y` be a morphism of locally affinoid pre-adic
spaces over `Spa(ℚ_p, ℤ_p)` that is a homeomorphism and induces, for every `x ∈ X`, a surjective
(hence bijective, valuation-subring-preserving) map of completed residue fields
`K(f(x)) →+* K(x)`. Then for every `n : ℕ`, the canonical map `𝒪_Y⁺ / p^n ⟶ f_* (𝒪_X⁺ / p^n)` is
an isomorphism of sheaves. -/
theorem Hom.isIso_plusQuotientNatSheafMap_pow_of_hom_spaPadic
    {p : ℕ} [Fact p.Prime] {X Y : PreAdicSpace.{0}}
    (hX : isLocallyAffinoid X) (hY : isLocallyAffinoid Y)
    (f : X ⟶ Y) (gY : Y ⟶ spaPadic p) (hf : IsHomeomorph f.base)
    (hsurj : ∀ x : X, Function.Surjective
      (f.completedResidueFieldMap x
        (f.continuous_withValMap_residueFieldMap_of_hom_spaPadic hX gY x)))
    (n : ℕ) :
    IsIso (f.plusQuotientNatSheafMap (p ^ n)) :=
  f.isIso_plusQuotientNatSheafMap hX hY hf (p ^ n)
    (fun x ↦ by
      have hp : IsUnit (p : Y.toRingPresheafedSpace.presheaf.stalk (f.base x)) :=
        map_natCast (Y.toRingPresheafedSpace.presheaf.germ ⊤ (f.base x)
          (Opens.mem_top _)).hom p ▸
          (isUnit_natCast_of_hom_spaPadic gY).map
            (Y.toRingPresheafedSpace.presheaf.germ ⊤ (f.base x) (Opens.mem_top _)).hom
      rw [Nat.cast_pow]
      exact hp.pow n)
    (f.continuous_withValMap_residueFieldMap_of_hom_spaPadic hX gY)
    hsurj

end TauCeti.PreAdicSpace

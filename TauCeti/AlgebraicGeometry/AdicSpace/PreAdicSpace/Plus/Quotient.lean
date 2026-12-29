/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Padic.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Plus.Stalk
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.ResidueField
public import TauCeti.Topology.Sheaves.QuotientNat

import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.Topology.Algebra.Valued.ValuationSubringQuotient

/-!
# Integral structure sheaves modulo `p^n` along residue-preserving homeomorphisms

For a pre-adic space `X` and `m : ℕ`, `TauCeti.PreAdicSpace.plusQuotientNatSheaf X m` is the
quotient sheaf `𝒪_X⁺ / m`. A morphism `f : X ⟶ Y` of pre-adic spaces induces a morphism of quotient
sheaves `𝒪_Y⁺ / m ⟶ f_* (𝒪_X⁺ / m)` (`TauCeti.PreAdicSpace.Hom.plusQuotientNatSheafMap`).

On a locally affinoid pre-adic space `X`, when `m` is invertible in the stalk `𝒪_{X,x}`, reduction
modulo `m` ignores the maximal ideal of `𝒪_{X,x}` and completion does not alter `k(x)⁺ / m`, giving
an isomorphism `(𝒪_X⁺)_x ⧸ (m) ≃+* K(x)⁺ ⧸ (m)`
(`TauCeti.PreAdicSpace.plusStalkQuotientToCompletionEquiv`). This comparison is natural in `f`
whenever the uncompleted residue-field map `k(f(x)) → k(x)` is continuous for the valuation
topologies (`TauCeti.PreAdicSpace.Hom.plusStalkQuotientToCompletionEquiv_quotientMap`).

When `f` is a homeomorphism of locally affinoid pre-adic spaces over `Spa(ℚ_p, ℤ_p)` that induces a
surjective (hence bijective, valuation-subring-preserving) map of completed residue fields
`K(f(x)) →+* K(x)` for every `x ∈ X`, continuity of the uncompleted residue-field map
`k(f(x)) → k(x)` follows automatically from the fact that `p` is a unit on `Y` and topologically
nilpotent on `X`. Hence the stalk maps of `𝒪_Y⁺ / p^n ⟶ f_* (𝒪_X⁺ / p^n)` are isomorphisms, and
since `f` is a homeomorphism, the sheaf morphism is an isomorphism
(`TauCeti.PreAdicSpace.Hom.isIso_plusQuotientNatSheafMap_pow_of_hom_spaPadic`).

A more general version (`TauCeti.PreAdicSpace.Hom.isIso_plusQuotientNatSheafMap`) works for any
universe `u` and any `m : ℕ` invertible on the stalks of `Y`, given that each uncompleted
residue-field map `k(f(x)) → k(x)` is continuous for the valuation topologies and its induced map
`K(f(x)) →+* K(x)` on completions is surjective.

## Main definitions

* `TauCeti.PreAdicSpace.plusQuotientNatSheaf`: the quotient sheaf `𝒪_X⁺ / m`.
* `TauCeti.PreAdicSpace.Hom.plusQuotientNatSheafMap`: `𝒪_Y⁺ / m ⟶ f_* (𝒪_X⁺ / m)`.
* `TauCeti.PreAdicSpace.plusStalkQuotientToCompletionEquiv`: `(𝒪_X⁺)_x ⧸ (m) ≃+* K(x)⁺ ⧸ (m)`.

## Main results

* `TauCeti.PreAdicSpace.Hom.plusQuotientNatSheafMap_def`: characterization via
  `TopCat.Presheaf.quotientNatSheafMap`.
* `TauCeti.PreAdicSpace.Hom.continuous_withValMap_residueFieldMap_of_hom_spaPadic`: automatic
  continuity of uncompleted residue-field maps over `Spa(ℚ_p, ℤ_p)`.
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

/-- Applying the global-sections germ map at `x` to `(m : 𝒪_X(X))` yields `(m : 𝒪_{X,x})`.
The ring carrier of `(X.toPresheafedSpace.presheaf.obj (op ⊤)).obj` agrees definitionally with
`X.toRingPresheafedSpace.presheaf.obj (op ⊤)` after unfolding the forgetful functor from
`CompleteSeparatedTopCommRingCat` to `CommRingCat`. -/
private theorem germ_top_natCast (X : PreAdicSpace.{u}) (x : X) (m : ℕ) :
    X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x)
      (m : (X.toPresheafedSpace.presheaf.obj (op ⊤)).obj) =
      (m : X.toRingPresheafedSpace.presheaf.stalk x) :=
  map_natCast (X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x)).hom m

private theorem isUnit_natCast_stalk {X : PreAdicSpace.{u}} {m : ℕ}
    (hm : IsUnit (m : (X.toPresheafedSpace.presheaf.obj (op ⊤)).obj)) (x : X) :
    IsUnit (m : X.toRingPresheafedSpace.presheaf.stalk x) :=
  germ_top_natCast X x m ▸
    hm.map (X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x)).hom

/-- For any morphism `f : X ⟶ Y` of pre-adic spaces over `Spa(ℚ_p, ℤ_p)` with `X` locally affinoid,
the induced residue-field map `k(f(x)) → k(x)` is continuous for the valuation topologies. -/
theorem Hom.continuous_withValMap_residueFieldMap_of_hom_spaPadic
    {p : ℕ} [Fact p.Prime] {X Y : PreAdicSpace.{0}} (hX : isLocallyAffinoid X)
    (f : X ⟶ Y) (gY : Y ⟶ spaPadic p) (x : X) :
    Continuous (WithVal.map (Y.valuation (f.base x)).valuation (X.valuation x).valuation
      (f.residueFieldMap x)) := by
  have hpY : IsUnit (p : IsLocalRing.ResidueField
      (Y.toRingPresheafedSpace.presheaf.stalk (f.base x))) := by
    have h1 := isUnit_natCast_stalk (isUnit_natCast_of_hom_spaPadic gY) (f.base x)
    have heq := map_natCast (IsLocalRing.residue
      (Y.toRingPresheafedSpace.presheaf.stalk (f.base x))) p
    exact heq ▸ h1.map (IsLocalRing.residue _)
  have hnil := isTopologicallyNilpotent_residue_germ hX
    (isTopologicallyNilpotent_natCast_of_hom_spaPadicInt ((f ≫ gY) ≫ spaPadicToSpaPadicInt p)) x
  have hresEq : IsLocalRing.residue _
      (X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x)
        (p : (X.toPresheafedSpace.presheaf.obj (op ⊤)).obj)) =
      f.residueFieldMap x (p : IsLocalRing.ResidueField
        (Y.toRingPresheafedSpace.presheaf.stalk (f.base x))) := by
    rw [germ_top_natCast X x p, map_natCast, map_natCast]
  exact f.continuous_withValMap_residueFieldMap_of_isTopologicallyNilpotent x hpY.ne_zero
    (hresEq ▸ hnil)

/-- For a locally affinoid pre-adic space `X`, a point `x`, and `m : ℕ` invertible in `𝒪_{X,x}`,
the residue map followed by completion identifies `(𝒪_X⁺)_x ⧸ (m)` with `K(x)⁺ ⧸ (m)`. -/
noncomputable def plusStalkQuotientToCompletionEquiv (X : PreAdicSpace.{u})
    (hX : isLocallyAffinoid X) (x : X) (m : ℕ)
    (hm : IsUnit (m : X.toRingPresheafedSpace.presheaf.stalk x)) :
    X.plusPresheaf.stalk x ⧸ Ideal.span {(m : X.plusPresheaf.stalk x)} ≃+*
      (Valued.v : Valuation (X.valuation x).valuation.Completion _).valuationSubring ⧸
        Ideal.span {(m : (Valued.v : Valuation (X.valuation x).valuation.Completion _
          ).valuationSubring)} :=
  let v := (X.valuation x).valuation
  let vSubW := (Valued.v : Valuation (WithVal v) _).valuationSubring
  have hmplus : IsUnit ((m : X.plusStalk x) : X.toRingPresheafedSpace.presheaf.stalk x) := by
    have heq : ((m : X.plusStalk x) : X.toRingPresheafedSpace.presheaf.stalk x) =
        (m : X.toRingPresheafedSpace.presheaf.stalk x) := by push_cast; rfl
    exact heq ▸ hm
  have hm_ne : ((m : vSubW) : WithVal v) ≠ 0 := by
    have h := (hm.map (IsLocalRing.residue _)).ne_zero
    rw [map_natCast] at h
    intro h0
    have h0' : (WithVal.equiv v).symm (m : IsLocalRing.ResidueField _) = 0 := by
      rwa [map_natCast]
    exact h ((WithVal.equiv v).symm.injective (by rwa [map_zero]))
  let ePlus := Ideal.quotientEquiv (Ideal.span {(m : X.plusPresheaf.stalk x)})
    (Ideal.span {(m : X.plusStalk x)}) (X.plusStalkEquiv x) (Ideal.map_span_natCast _ m).symm
  let eRes := (Ideal.quotEquivOfEq (by
        rw [pow_one] : Ideal.span {(m : X.plusStalk x)} =
          Ideal.span {(m : X.plusStalk x) ^ 1})).trans
      ((X.plusStalkQuotientEquiv x hX hmplus 1).trans
        (Ideal.quotEquivOfEq (by
          rw [pow_one, map_natCast] :
            Ideal.span {X.plusStalkResidue x (m : X.plusStalk x) ^ 1} =
              Ideal.span {(m : v.valuationSubring)})))
  let eWith := Ideal.quotientEquiv (Ideal.span {(m : v.valuationSubring)})
    (Ideal.span {(m : vSubW)}) ((WithVal.equiv v).valuationSubringComap v.valuationSubring).symm
    (Ideal.map_span_natCast _ m).symm
  let eComp := (Valued.valuationSubringQuotientCompletionEquiv (ϖ := (m : vSubW)) hm_ne).trans
    (Ideal.quotEquivOfEq (by rw [map_natCast]))
  ((ePlus.trans eRes).trans eWith).trans eComp

/-- Evaluation of `plusStalkQuotientToCompletionEquiv` on quotient classes. -/
theorem plusStalkQuotientToCompletionEquiv_mk (X : PreAdicSpace.{u})
    (hX : isLocallyAffinoid X) (x : X) (m : ℕ)
    (hm : IsUnit (m : X.toRingPresheafedSpace.presheaf.stalk x))
    (a : X.plusPresheaf.stalk x) :
    plusStalkQuotientToCompletionEquiv X hX x m hm (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ ⟨((WithVal.toVal (X.valuation x).valuation
        (IsLocalRing.residue _ (X.plusStalkEquiv x a).val) :
          WithVal (X.valuation x).valuation) : (X.valuation x).valuation.Completion),
        (Valuation.mem_valuationSubring_iff _ _).mpr <| by
          rw [Valued.valuedCompletion_apply, WithVal.valued_toVal]
          exact (X.coe_plusStalkResidue (X.plusStalkEquiv x a) ▸
            (Valuation.mem_valuationSubring_iff _ _).mp
              (X.plusStalkResidue x (X.plusStalkEquiv x a)).property)⟩ := by
  dsimp only [plusStalkQuotientToCompletionEquiv, RingEquiv.trans_apply]
  rw [Ideal.quotientEquiv_mk, Ideal.quotEquivOfEq_mk, X.plusStalkQuotientEquiv_mk,
    Ideal.quotEquivOfEq_mk]
  erw [Ideal.quotientEquiv_mk]
  rw [Valued.valuationSubringQuotientCompletionEquiv_mk, Ideal.quotEquivOfEq_mk]
  refine congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)
  rw [Valued.coe_valuationSubringToCompletion]
  exact congrArg (fun k ↦ ((WithVal.toVal (X.valuation x).valuation k :
    WithVal (X.valuation x).valuation) : (X.valuation x).valuation.Completion))
    (X.coe_plusStalkResidue (X.plusStalkEquiv x a))

/-- Under `plusStalkQuotientToCompletionEquiv`, the stalk map of `f.plusPresheafMap` modulo `m`
corresponds to the quotient map induced by `f.completedValuationSubringMap`. -/
theorem Hom.plusStalkQuotientToCompletionEquiv_quotientMap {X Y : PreAdicSpace.{u}}
    (hX : isLocallyAffinoid X) (hY : isLocallyAffinoid Y) (f : X ⟶ Y) (m : ℕ) (x : X)
    (hm : IsUnit (m : Y.toRingPresheafedSpace.presheaf.stalk (f.base x)))
    (hcont : Continuous (WithVal.map (Y.valuation (f.base x)).valuation
      (X.valuation x).valuation (f.residueFieldMap x)))
    (q : Y.plusPresheaf.stalk (f.base x) ⧸
      Ideal.span {(m : Y.plusPresheaf.stalk (f.base x))}) :
    X.plusStalkQuotientToCompletionEquiv hX x m
        (by simpa only [map_natCast] using hm.map (f.stalkMap x).hom)
        (Ideal.quotientMap (Ideal.span {(m : X.plusPresheaf.stalk x)})
          ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} (f.base x)).map f.plusPresheafMap ≫
            TopCat.Presheaf.stalkPushforward CommRingCat.{u} f.base X.plusPresheaf x).hom
          Ideal.span_natCast_le_comap q) =
      Ideal.quotientMap
        (Ideal.span {(m : (Valued.v : Valuation (X.valuation x).valuation.Completion _
          ).valuationSubring)})
        (f.completedValuationSubringMap x hcont) Ideal.span_natCast_le_comap
        (Y.plusStalkQuotientToCompletionEquiv hY (f.base x) m hm q) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  -- `(stalkFunctor _ _).obj` and `.stalk` agree definitionally, so `rw` at implicit
  -- transparency cannot match `Ideal.quotientMap_mk` directly.
  erw [Ideal.quotientMap_mk]
  rw [plusStalkQuotientToCompletionEquiv_mk, plusStalkQuotientToCompletionEquiv_mk,
    Ideal.quotientMap_mk]
  refine congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)
  rw [Hom.coe_completedValuationSubringMap, f.completedResidueFieldMap_coe x hcont,
    WithVal.map_apply, WithVal.ofVal_toVal, f.residueFieldMap_residue x,
    ← coe_plusStalkEquiv_stalkPushforward_plusPresheafMap f x a]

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
  have hmX : IsUnit (m : X.toRingPresheafedSpace.presheaf.stalk x) := by
    simpa only [map_natCast] using hm.map (f.stalkMap x).hom
  let eKY := plusStalkQuotientToCompletionEquiv Y hY (f.base x) m hm
  let eKX := plusStalkQuotientToCompletionEquiv X hX x m hmX
  let eK := Ideal.quotientEquiv
    (Ideal.span {(m : (Valued.v : Valuation (Y.valuation (f.base x)).valuation.Completion _
      ).valuationSubring)})
    (Ideal.span {(m : (Valued.v : Valuation (X.valuation x).valuation.Completion _
      ).valuationSubring)})
    (RingEquiv.ofBijective _ (f.completedValuationSubringMap_bijective_of_surjective x hcont hsurj))
    (Ideal.map_span_natCast _ m).symm
  have hcomp : (eKX ∘ Ideal.quotientMap (Ideal.span {(m : X.plusPresheaf.stalk x)})
      ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} (f.base x)).map f.plusPresheafMap ≫
        TopCat.Presheaf.stalkPushforward CommRingCat.{u} f.base X.plusPresheaf x).hom
      Ideal.span_natCast_le_comap) = eK ∘ eKY :=
    funext (f.plusStalkQuotientToCompletionEquiv_quotientMap hX hY m x hm hcont)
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
      rw [Nat.cast_pow]
      exact (isUnit_natCast_stalk (isUnit_natCast_of_hom_spaPadic gY) (f.base x)).pow n)
    (f.continuous_withValMap_residueFieldMap_of_hom_spaPadic hX gY)
    hsurj

end TauCeti.PreAdicSpace

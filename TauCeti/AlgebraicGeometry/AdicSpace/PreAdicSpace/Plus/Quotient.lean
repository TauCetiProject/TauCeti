/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Padic.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Plus.Stalk
public import TauCeti.Topology.Sheaves.QuotientNat

import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Stalk.ResidueField
import TauCeti.Topology.Algebra.Valued.ValuationSubringQuotient
import TauCeti.Topology.Algebra.Valued.WithVal
import TauCeti.Topology.Sheaves.Stalks

/-!
# Integral structure sheaves modulo `p^n` along residue-preserving homeomorphisms

For a morphism `f : X ⟶ Y` of pre-adic spaces, pullback of sections carries `𝒪_Y⁺` into `f_* 𝒪_X⁺`
(`TauCeti.PreAdicSpace.Hom.plusPresheafMap`), inducing a morphism of quotient sheaves
`𝒪_Y⁺ / m ⟶ f_* (𝒪_X⁺ / m)` (`TauCeti.PreAdicSpace.Hom.plusQuotientNatSheafMap`).

When `f` is a homeomorphism of locally affinoid pre-adic spaces over `Spa(ℚ_p, ℤ_p)` that induces an
isomorphism of completed residue fields `K(f(x)) → K(x)` for every `x ∈ X`, the pullback of
valuation subrings is automatically an isomorphism because `f` preserves and reflects valuation
inequalities, and continuity of the residue-field map follows automatically from the fact that `p`
is a unit on `Y` and topologically nilpotent on `X`. On stalks, reduction modulo `p^n` ignores the
maximal ideal of `𝒪_{X,x}` and completion does not alter `k(x)⁺ / p^n`, so the stalk maps of
`𝒪_Y⁺ / p^n ⟶ f_* (𝒪_X⁺ / p^n)` are isomorphisms. Since `f` is a homeomorphism, the sheaf morphism
is an isomorphism (`TauCeti.PreAdicSpace.Hom.isIso_plusQuotientNatSheafMap_pow_of_hom_spaPadic`).

A more general version (`TauCeti.PreAdicSpace.Hom.isIso_plusQuotientNatSheafMap`) works for any
universe `u` and any `m : ℕ` invertible on the stalks of `Y`, given continuity and surjectivity of
the induced maps of completed residue fields.

## Main definitions

* `TauCeti.PreAdicSpace.Hom.plusPresheafMap`: the morphism `𝒪_Y⁺ ⟶ f_* 𝒪_X⁺`.
* `TauCeti.PreAdicSpace.plusStalkEquiv`: the isomorphism `(𝒪_X⁺)_x ≃+* 𝒪⁺_{X,x}`.
* `TauCeti.PreAdicSpace.plusQuotientNatSheaf`: the quotient sheaf `𝒪_X⁺ / m`.
* `TauCeti.PreAdicSpace.Hom.plusQuotientNatSheafMap`: `𝒪_Y⁺ / m ⟶ f_* (𝒪_X⁺ / m)`.
* `TauCeti.PreAdicSpace.Hom.completedResidueFieldMap`: the induced map `K(f(x)) →+* K(x)`.
* `TauCeti.PreAdicSpace.Hom.completedValuationSubringMap`: the induced map `K(f(x))⁺ →+* K(x)⁺`.

## Main results

* `TauCeti.PreAdicSpace.Hom.isIso_plusQuotientNatSheafMap`: `𝒪_Y⁺ / m ⟶ f_* (𝒪_X⁺ / m)` is an
  isomorphism for a homeomorphism preserving completed residue fields when `m` is invertible on the
  stalks of `Y`.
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

/-! ### Functoriality of `𝒪_X⁺` and `𝒪_X⁺ / m` -/

/-- **Morphisms of pre-adic spaces induce maps on `𝒪⁺`.** For `f : X ⟶ Y`, pullback of sections
restricts to a morphism of presheaves `𝒪_Y⁺ ⟶ f_* 𝒪_X⁺`. -/
noncomputable def Hom.plusPresheafMap {X Y : PreAdicSpace.{u}} (f : X ⟶ Y) :
    Y.plusPresheaf ⟶ (TopCat.Presheaf.pushforward CommRingCat.{u} f.base).obj X.plusPresheaf where
  app V :=
    eqToHom (Y.plusPresheaf_obj V) ≫
      CommRingCat.ofHom (R := Y.plusSubring V.unop)
        (S := X.plusSubring ((Opens.map f.base).obj V.unop))
        (((toRingPresheafedSpaceHom f.toHom).c.app V).hom.restrict
          (Y.plusSubring V.unop) (X.plusSubring ((Opens.map f.base).obj V.unop))
          fun _ hs ↦ f.plusSubring_le_comap V.unop hs) ≫
      eqToHom (X.plusPresheaf_obj (op ((Opens.map f.base).obj V.unop))).symm
  naturality U V i := by
    have : Mono (X.plusPresheafι.app (op ((Opens.map f.base).obj V.unop))) :=
      ConcreteCategory.mono_of_injective _ (X.plusPresheafι_app_injective _)
    rw [← cancel_mono (X.plusPresheafι.app (op ((Opens.map f.base).obj V.unop)))]
    have hcomp : ∀ W : (Opens Y)ᵒᵖ,
        (eqToHom (Y.plusPresheaf_obj W) ≫
          CommRingCat.ofHom (R := Y.plusSubring W.unop)
            (S := X.plusSubring ((Opens.map f.base).obj W.unop))
            (((toRingPresheafedSpaceHom f.toHom).c.app W).hom.restrict
              (Y.plusSubring W.unop) (X.plusSubring ((Opens.map f.base).obj W.unop))
              fun _ hs ↦ f.plusSubring_le_comap W.unop hs) ≫
          eqToHom (X.plusPresheaf_obj (op ((Opens.map f.base).obj W.unop))).symm) ≫
          X.plusPresheafι.app (op ((Opens.map f.base).obj W.unop)) =
        Y.plusPresheafι.app W ≫ (toRingPresheafedSpaceHom f.toHom).c.app W := fun W ↦ by
      -- `X.toRingPresheafedSpace` and `X.toTopCat` are definitionally equal but not at `implicit`
      -- transparency, so `rw` cannot reassociate after rewriting `plusPresheafι_app`.
      rw [X.plusPresheafι_app, Y.plusPresheafι_app]
      erw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact congrArg (eqToHom (Y.plusPresheaf_obj W) ≫ ·)
        (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))
    rw [Category.assoc, hcomp V, Category.assoc,
      show ((TopCat.Presheaf.pushforward CommRingCat.{u} f.base).obj X.plusPresheaf).map i ≫
          X.plusPresheafι.app (op ((Opens.map f.base).obj V.unop)) =
        X.plusPresheafι.app (op ((Opens.map f.base).obj U.unop)) ≫
          X.toRingPresheafedSpace.presheaf.map ((Opens.map f.base).map i.unop).op from
        X.plusPresheafι.naturality ((Opens.map f.base).map i.unop).op,
      ← Category.assoc, hcomp U]
    erw [← Category.assoc, Y.plusPresheafι.naturality i, Category.assoc, Category.assoc]
    congr 1
    exact (toRingPresheafedSpaceHom f.toHom).c.naturality i

/-- `plusPresheafMap` is compatible with the inclusions `𝒪⁺ ⟶ 𝒪`. -/
theorem Hom.plusPresheafMap_comp_plusPresheafι {X Y : PreAdicSpace.{u}} (f : X ⟶ Y) :
    f.plusPresheafMap ≫ (TopCat.Presheaf.pushforward CommRingCat.{u} f.base).map X.plusPresheafι =
      Y.plusPresheafι ≫ (toRingPresheafedSpaceHom f.toHom).c := by
  apply NatTrans.ext
  funext V
  -- Evaluate the composite at `V`, rewriting the `plusPresheafι` components.
  change f.plusPresheafMap.app V ≫ X.plusPresheafι.app (op ((Opens.map f.base).obj V.unop)) =
    Y.plusPresheafι.app V ≫ (toRingPresheafedSpaceHom f.toHom).c.app V
  dsimp only [Hom.plusPresheafMap]
  rw [X.plusPresheafι_app, Y.plusPresheafι_app]
  erw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact congrArg (eqToHom (Y.plusPresheaf_obj V) ≫ ·)
    (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))

/-- The canonical isomorphism between the stalk of the presheaf `𝒪_X⁺` at `x` and the subring
`plusStalk X x` of `𝒪_{X,x}`. -/
noncomputable def plusStalkEquiv (X : PreAdicSpace.{u}) (x : X) :
    X.plusPresheaf.stalk x ≃+* X.plusStalk x :=
  (RingEquiv.ofBijective
    (((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map X.plusPresheafι).hom.rangeRestrict)
    ⟨fun _ _ h ↦ X.stalkFunctor_map_plusPresheafι_injective x (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩).trans
    (RingEquiv.subringCongr (X.plusStalk_def x).symm)

/-- `plusStalkEquiv` sends a germ of `𝒪_X⁺` to its image in `𝒪_{X,x}`.
Not `@[simp]`: `simp` rewrites the type of the stalk of `toRingPresheafedSpace`. -/
theorem coe_plusStalkEquiv (X : PreAdicSpace.{u}) (x : X) (a : X.plusPresheaf.stalk x) :
    (X.plusStalkEquiv x a : X.toRingPresheafedSpace.presheaf.stalk x) =
      (TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map X.plusPresheafι a := by
  rfl

/-- Under `plusStalkEquiv`, the stalk map of `f.plusPresheafMap` is the restriction of the stalk
map of `f` to `plusStalk`. -/
theorem coe_plusStalkEquiv_stalkPushforward_plusPresheafMap
    {X Y : PreAdicSpace.{u}} (f : X ⟶ Y) (x : X) (a : Y.plusPresheaf.stalk (f.base x)) :
    (X.plusStalkEquiv x
        (((TopCat.Presheaf.stalkFunctor CommRingCat.{u} (f.base x)).map f.plusPresheafMap ≫
          TopCat.Presheaf.stalkPushforward CommRingCat.{u} f.base X.plusPresheaf x) a) :
        X.toRingPresheafedSpace.presheaf.stalk x) =
      f.stalkMap x (Y.plusStalkEquiv (f.base x) a).val := by
  rw [coe_plusStalkEquiv, coe_plusStalkEquiv]
  have h := congrArg (fun α ↦ (TopCat.Presheaf.stalkFunctor CommRingCat.{u} (f.base x)).map α ≫
      TopCat.Presheaf.stalkPushforward CommRingCat.{u} f.base X.toRingPresheafedSpace.presheaf x)
    f.plusPresheafMap_comp_plusPresheafι
  have hL := congrArg (· ≫ TopCat.Presheaf.stalkPushforward CommRingCat.{u} f.base
      X.toRingPresheafedSpace.presheaf x)
    ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} (f.base x)).map_comp f.plusPresheafMap
      ((TopCat.Presheaf.pushforward CommRingCat.{u} f.base).map X.plusPresheafι))
  have hR := congrArg (· ≫ TopCat.Presheaf.stalkPushforward CommRingCat.{u} f.base
      X.toRingPresheafedSpace.presheaf x)
    ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} (f.base x)).map_comp Y.plusPresheafι
      (toRingPresheafedSpaceHom f.toHom).c)
  rw [Category.assoc, TopCat.Presheaf.stalkPushforward_naturality f.base X.plusPresheafι x] at hL
  have hfin := hL.symm.trans (h.trans (hR.trans (Category.assoc _ _ _)))
  rw [Hom.stalkMap_def]
  exact ConcreteCategory.congr_hom hfin a

/-- The sheaf `𝒪_X⁺ / m` on `X`, obtained by sheafifying `U ↦ 𝒪_X⁺(U) ⧸ (m)`. -/
noncomputable abbrev plusQuotientNatSheaf (X : PreAdicSpace.{u}) (m : ℕ) :
    TopCat.Sheaf CommRingCat.{u} X.toTopCat :=
  TopCat.Presheaf.quotientNatSheaf X.plusPresheaf m

/-- The morphism of sheaves `𝒪_Y⁺ / m ⟶ f_* (𝒪_X⁺ / m)` induced by `f : X ⟶ Y`. -/
noncomputable def Hom.plusQuotientNatSheafMap {X Y : PreAdicSpace.{u}} (f : X ⟶ Y) (m : ℕ) :
    Y.plusQuotientNatSheaf m ⟶
      (TopCat.Sheaf.pushforward CommRingCat.{u} f.base).obj (X.plusQuotientNatSheaf m) :=
  TopCat.Presheaf.quotientNatSheafMap f.base f.plusPresheafMap m

/-! ### Completed residue field maps -/

/-- The residue-field map of a morphism of pre-adic spaces pulls back the valuation at `x` to a
valuation equivalent to the valuation at `f(x)`. -/
theorem Hom.isEquiv_comap_residueFieldMap {X Y : PreAdicSpace.{u}} (f : X ⟶ Y) (x : X) :
    ((X.valuation x).valuation.comap (f.residueFieldMap x)).IsEquiv
      (Y.valuation (f.base x)).valuation := by
  intro a b
  rw [Valuation.comap_apply, Valuation.comap_apply,
    ValuationSpectrum.valuation_map_le_iff (f.valuation_eq_comap x).symm]

/-- The continuous ring homomorphism `K(f(x)) →+* K(x)` between completed residue fields induced
by a morphism `f : X ⟶ Y` whose residue-field map is continuous for the valuation topologies. -/
noncomputable def Hom.completedResidueFieldMap {X Y : PreAdicSpace.{u}} (f : X ⟶ Y) (x : X)
    (hcont : Continuous (WithVal.map (Y.valuation (f.base x)).valuation (X.valuation x).valuation
      (f.residueFieldMap x))) :
    (Y.valuation (f.base x)).valuation.Completion →+* (X.valuation x).valuation.Completion :=
  UniformSpace.Completion.mapRingHom _ hcont

/-- On the uncompleted residue field, `completedResidueFieldMap` agrees with `f.residueFieldMap`. -/
theorem Hom.completedResidueFieldMap_coe {X Y : PreAdicSpace.{u}} (f : X ⟶ Y) (x : X)
    (hcont : Continuous (WithVal.map (Y.valuation (f.base x)).valuation (X.valuation x).valuation
      (f.residueFieldMap x)))
    (a : WithVal (Y.valuation (f.base x)).valuation) :
    f.completedResidueFieldMap x hcont (a : (Y.valuation (f.base x)).valuation.Completion) =
      (WithVal.map (Y.valuation (f.base x)).valuation (X.valuation x).valuation
        (f.residueFieldMap x) a : (X.valuation x).valuation.Completion) :=
  UniformSpace.Completion.mapRingHom_coe hcont a

/-- `completedResidueFieldMap` is compatible with the completed valuations. -/
theorem Hom.isEquiv_comap_completedResidueFieldMap {X Y : PreAdicSpace.{u}} (f : X ⟶ Y) (x : X)
    (hcont : Continuous (WithVal.map (Y.valuation (f.base x)).valuation (X.valuation x).valuation
      (f.residueFieldMap x))) :
    ((Valued.v : Valuation (X.valuation x).valuation.Completion _).comap
      (f.completedResidueFieldMap x hcont)).IsEquiv
      (Valued.v : Valuation (Y.valuation (f.base x)).valuation.Completion _) :=
  (f.isEquiv_comap_residueFieldMap x).isEquiv_comap_completionMapRingHom hcont

/-- The ring homomorphism `K(f(x))⁺ →+* K(x)⁺` between completed residue valuation subrings
induced by `f : X ⟶ Y`. -/
noncomputable def Hom.completedValuationSubringMap {X Y : PreAdicSpace.{u}} (f : X ⟶ Y) (x : X)
    (hcont : Continuous (WithVal.map (Y.valuation (f.base x)).valuation (X.valuation x).valuation
      (f.residueFieldMap x))) :
    (Valued.v : Valuation (Y.valuation (f.base x)).valuation.Completion _).valuationSubring →+*
      (Valued.v : Valuation (X.valuation x).valuation.Completion _).valuationSubring :=
  ((f.completedResidueFieldMap x hcont).comp
    (Valued.v : Valuation (Y.valuation (f.base x)).valuation.Completion _).valuationSubring.subtype
    ).codRestrict _ fun a ↦ by
      rw [Valuation.mem_valuationSubring_iff, RingHom.comp_apply, ValuationSubring.coe_subtype]
      exact (f.isEquiv_comap_completedResidueFieldMap x hcont).le_one_iff_le_one.mpr
        ((Valuation.mem_valuationSubring_iff _ _).mp a.property)

/-- On underlying elements, `completedValuationSubringMap` is `completedResidueFieldMap`. -/
@[simp]
theorem Hom.coe_completedValuationSubringMap {X Y : PreAdicSpace.{u}} (f : X ⟶ Y) (x : X)
    (hcont : Continuous (WithVal.map (Y.valuation (f.base x)).valuation (X.valuation x).valuation
      (f.residueFieldMap x)))
    (a : (Valued.v : Valuation (Y.valuation (f.base x)).valuation.Completion _).valuationSubring) :
    ((f.completedValuationSubringMap x hcont a :
        (Valued.v : Valuation (X.valuation x).valuation.Completion _).valuationSubring) :
      (X.valuation x).valuation.Completion) =
      f.completedResidueFieldMap x hcont (a : (Y.valuation (f.base x)).valuation.Completion) :=
  (rfl)

/-- If the induced map `K(f(x)) →+* K(x)` of completed residue fields is surjective, then it is an
isomorphism carrying `K(f(x))⁺` bijectively onto `K(x)⁺`: compatibility with the valuations forces
the preimage of any integral element to be integral. -/
theorem Hom.completedValuationSubringMap_bijective_of_surjective {X Y : PreAdicSpace.{u}}
    (f : X ⟶ Y) (x : X)
    (hcont : Continuous (WithVal.map (Y.valuation (f.base x)).valuation (X.valuation x).valuation
      (f.residueFieldMap x)))
    (hsurj : Function.Surjective (f.completedResidueFieldMap x hcont)) :
    Function.Bijective (f.completedValuationSubringMap x hcont) := by
  refine ⟨fun _ _ h ↦ Subtype.ext ((f.completedResidueFieldMap x hcont).injective
    (congrArg Subtype.val h)), fun b ↦ ?_⟩
  obtain ⟨a, ha⟩ := hsurj b.val
  have hamem : a ∈ (Valued.v : Valuation
      (Y.valuation (f.base x)).valuation.Completion _).valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff]
    refine (f.isEquiv_comap_completedResidueFieldMap x hcont).le_one_iff_le_one.mp ?_
    rw [Valuation.comap_apply, ha]
    exact (Valuation.mem_valuationSubring_iff _ _).mp b.property
  exact ⟨⟨a, hamem⟩, Subtype.ext ha⟩

/-! ### Topological nilpotence and continuity of residue-field maps -/

/-- Open immersions reflect topological nilpotence in the valued residue fields. -/
private theorem isTopologicallyNilpotent_of_isOpenImmersion_residue
    {U X : PreAdicSpace.{u}} (g : U ⟶ X) [IsOpenImmersion g] (z : U)
    {k : IsLocalRing.ResidueField (X.toRingPresheafedSpace.presheaf.stalk (g.base z))}
    (hk : IsTopologicallyNilpotent (WithVal.toVal (U.valuation z).valuation
      (g.residueFieldMap z k))) :
    IsTopologicallyNilpotent (WithVal.toVal (X.valuation (g.base z)).valuation k) := by
  have hsurjG : Function.Surjective (g.residueFieldMap z) := by
    have : IsIso (g.stalkMap z) := IsOpenImmersion.isIso_stalkMap g z
    intro r
    obtain ⟨t, rfl⟩ := IsLocalRing.residue_surjective r
    obtain ⟨u, rfl⟩ := (ConcreteCategory.bijective_of_isIso (g.stalkMap z)).2 t
    exact ⟨IsLocalRing.residue _ u, g.residueFieldMap_residue z u⟩
  have hindG : IsUniformInducing (WithVal.map (X.valuation (g.base z)).valuation
      (U.valuation z).valuation (g.residueFieldMap z)) :=
    Valuation.isUniformInducing_withValMap _ _ _ (g.isEquiv_comap_residueFieldMap z) fun r hr ↦ by
      obtain ⟨s, rfl⟩ := hsurjG r
      exact ⟨s, fun hs ↦ hr (by rw [hs, map_zero]), le_rfl⟩
  have htend : Filter.Tendsto (fun n : ℕ ↦
      WithVal.map (X.valuation (g.base z)).valuation (U.valuation z).valuation
        (g.residueFieldMap z) ((WithVal.toVal (X.valuation (g.base z)).valuation k) ^ n))
      Filter.atTop (nhds 0) := by
    have hfun : (fun n : ℕ ↦
        WithVal.map (X.valuation (g.base z)).valuation (U.valuation z).valuation
          (g.residueFieldMap z) ((WithVal.toVal (X.valuation (g.base z)).valuation k) ^ n)) =
        (fun n : ℕ ↦ (WithVal.toVal (U.valuation z).valuation (g.residueFieldMap z k)) ^ n) := by
      funext n
      rw [map_pow, WithVal.map_apply, WithVal.ofVal_toVal]
    rw [hfun]
    exact hk
  rw [IsTopologicallyNilpotent, hindG.isInducing.tendsto_nhds_iff]
  rwa [map_zero]

/-- In an affinoid pre-adic space `Spa(A, A⁺)`, a topologically nilpotent element of `A` maps to a
topologically nilpotent element of the valued residue field at every point. -/
private theorem isTopologicallyNilpotent_presentationLimit_residue
    {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [CompleteSpace A] [T2Space A] [Huber.IsHuberRing A]
    (S : Huber.Pair A) (P : Huber.PairOfDefinition A) (hP : P.ringOfDefinition ≤ S.plus)
    (hAplus : ∀ ⦃b⦄, b ∈ S.plus → Huber.IsPowerBounded b)
    (z : ValuationSpectrum.presentationLimitPreAdicSpace P S.plus hAplus hP)
    {b : A} (hb : IsTopologicallyNilpotent b) :
    IsTopologicallyNilpotent (WithVal.toVal
      ((ValuationSpectrum.presentationLimitPreAdicSpace P S.plus hAplus hP).valuation z).valuation
      (IsLocalRing.residue _ (ValuationSpectrum.presentationLimitGlobalGerm P S.plus z b))) := by
  have := ValuationSpectrum.isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP z
  have hzc : (z : ValuationSpectrum.spa S.plus).val.IsContinuous :=
    ((ValuationSpectrum.mem_spa_iff _ _).mp z.property).1
  let φ₃ := WithVal.map (ValuationSpectrum.residueFieldValuation z.val)
    (ValuationSpectrum.presentationLimitStalkResidueValuation hAplus hP z).valuation
    (ValuationSpectrum.residueFieldToStalkResidueField P S.plus hAplus hP z)
  have hφ₃ : Continuous φ₃ :=
    (Valuation.isUniformInducing_withValMap _ _ _
      (ValuationSpectrum.isEquiv_comap_residueFieldToStalkResidueField P S.plus hAplus hP z)
      (Valuation.exists_ne_zero_le_of_dense _ _ fun r hr ↦
        ValuationSpectrum.exists_valuation_residueFieldToStalkResidueField_sub_lt
          P S.plus hAplus hP z r r hr)).uniformContinuous.continuous
  have h := (hb.map (ValuationSpectrum.continuous_algebraMap_residueFieldValuation hzc)).map hφ₃
  have hEq : φ₃ (algebraMap A _ b) = WithVal.toVal _
      (IsLocalRing.residue _ (ValuationSpectrum.presentationLimitGlobalGerm P S.plus z b)) := by
    simp only [φ₃, WithVal.map_apply, WithVal.algebraMap_right_apply]
    exact congrArg (WithVal.toVal _)
      (ValuationSpectrum.residueFieldToStalkResidueField_algebraMap P S.plus hAplus hP z b)
  rwa [hEq] at h

/-- The global-sections isomorphism inverse of `Spa(A, A⁺)` followed by the germ at `z` agrees with
`presentationLimitGlobalGerm`. -/
private theorem presentationLimitTopIso_inv_germ
    {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [CompleteSpace A] [T2Space A]
    (P : Huber.PairOfDefinition A) (Aplus : Subring A)
    (hAplus : ∀ ⦃b⦄, b ∈ Aplus → Huber.IsPowerBounded b) (hP : P.ringOfDefinition ≤ Aplus)
    (z : ValuationSpectrum.presentationLimitPreAdicSpace P Aplus hAplus hP) (b : A) :
    (ValuationSpectrum.presentationLimitPreAdicSpace P Aplus hAplus hP
      ).toRingPresheafedSpace.presheaf.germ ⊤ z (Opens.mem_top z)
      ((ValuationSpectrum.presentationLimitPreAdicSpaceTopIso P Aplus hAplus hP).inv b) =
      ValuationSpectrum.presentationLimitGlobalGerm P Aplus z b := by
  have hhom : ((forget₂ _root_.TopCommRingCat CommRingCat).map
        (ValuationSpectrum.presentationLimitPreAdicSpaceTopIso P Aplus hAplus hP).inv ≫
      (ValuationSpectrum.presentationLimitPreAdicSpace P Aplus hAplus hP
        ).toRingPresheafedSpace.presheaf.germ ⊤ z (Opens.mem_top z)).hom =
      ValuationSpectrum.presentationLimitGlobalGerm P Aplus z := by
    erw [ValuationSpectrum.presentationLimitPreAdicSpaceTopIso_inv,
      ValuationSpectrum.presentationLimitGlobalGerm_def]
    apply congrArg CommRingCat.Hom.hom
    erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, Category.assoc,
      Category.assoc]
  exact RingHom.congr_fun hhom b

/-- A topologically nilpotent global section of a locally affinoid pre-adic space has topologically
nilpotent image in the valued residue field at every point. -/
theorem isTopologicallyNilpotent_residue_germ {X : PreAdicSpace.{u}} (hX : isLocallyAffinoid X)
    {a : (X.toPresheafedSpace.presheaf.obj (op ⊤)).obj} (ha : IsTopologicallyNilpotent a)
    (x : X) :
    IsTopologicallyNilpotent (WithVal.toVal (X.valuation x).valuation
      (IsLocalRing.residue _ (X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x) a))) := by
  obtain ⟨V, hV, hxV⟩ := hX x
  obtain ⟨A, _, _, _, _, _, _, _, S, P, hP, ⟨e⟩⟩ :=
    (isAffinoid_iff_exists_complete _).mp ((mem_propOpens_iff isAffinoid).mp hV)
  have hAplus : ∀ ⦃b⦄, b ∈ S.plus → Huber.IsPowerBounded b :=
    fun _ hb ↦ S.isRingOfIntegralElements.isPowerBounded_of_mem hb
  let g : ValuationSpectrum.presentationLimitPreAdicSpace P S.plus hAplus hP ⟶ X :=
    e.inv ≫ X.ofRestrict V.isOpenEmbedding
  let z : ValuationSpectrum.presentationLimitPreAdicSpace P S.plus hAplus hP :=
    e.hom.base ⟨x, hxV⟩
  have hz : g.base z = x := by
    have he : e.inv.base (e.hom.base ⟨x, hxV⟩) = ⟨x, hxV⟩ :=
      ConcreteCategory.congr_hom (congrArg (fun k ↦ k.base) e.hom_inv_id) ⟨x, hxV⟩
    rw [comp_base_apply, he, ofRestrict_base]
    rfl
  let b : A := (ValuationSpectrum.presentationLimitPreAdicSpaceTopIso P S.plus hAplus hP).hom
    (g.appTop a)
  have hb : IsTopologicallyNilpotent b :=
    (ha.map g.continuous_appTop).map
      (ValuationSpectrum.presentationLimitPreAdicSpaceTopIso P S.plus hAplus hP).hom.property
  have := ValuationSpectrum.isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP z
  have hnilZ := isTopologicallyNilpotent_presentationLimit_residue S P hP hAplus z hb
  -- Identify the image of `a` at `z` with `b`, and reflect back along the open immersion `g`.
  have hgz : g.residueFieldMap z
      (IsLocalRing.residue _ (X.toRingPresheafedSpace.presheaf.germ ⊤ (g.base z)
        (Opens.mem_top _) a)) =
      IsLocalRing.residue _ (ValuationSpectrum.presentationLimitGlobalGerm P S.plus z b) := by
    rw [Hom.residueFieldMap_residue]
    have hgerm := Hom.stalkMap_germ_apply g ⊤ z (Opens.mem_top _) a
    have h1 := presentationLimitTopIso_inv_germ P S.plus hAplus hP z b
    have h2 : (ValuationSpectrum.presentationLimitPreAdicSpaceTopIso P S.plus hAplus hP).inv b =
        (toRingPresheafedSpaceHom g.toHom).c.app (op ⊤) a :=
      (ValuationSpectrum.presentationLimitPreAdicSpaceTopIso_hom_inv_id_apply P S.plus hAplus hP
        (g.appTop a)).trans (by rw [Hom.appTop_def]; rfl)
    exact congrArg (IsLocalRing.residue _) (hgerm.trans (h2 ▸ h1))
  have hres := isTopologicallyNilpotent_of_isOpenImmersion_residue g z
    (k := IsLocalRing.residue _ (X.toRingPresheafedSpace.presheaf.germ ⊤ (g.base z)
      (Opens.mem_top _) a)) (hgz.symm ▸ hnilZ)
  rwa [hz] at hres

/-- **Continuity of a residue-field map from a topologically nilpotent element.** If a nonzero
element `ϖ` of `k(f(x))` maps to a topologically nilpotent element of `k(x)`, then
`f.residueFieldMap x` is continuous for the valuation topologies. -/
theorem Hom.continuous_withValMap_residueFieldMap_of_isTopologicallyNilpotent
    {X Y : PreAdicSpace.{u}} (f : X ⟶ Y) (x : X)
    {ϖ : IsLocalRing.ResidueField (Y.toRingPresheafedSpace.presheaf.stalk (f.base x))}
    (hϖ : ϖ ≠ 0)
    (hnil : IsTopologicallyNilpotent (WithVal.toVal (X.valuation x).valuation
      (f.residueFieldMap x ϖ))) :
    Continuous (WithVal.map (Y.valuation (f.base x)).valuation (X.valuation x).valuation
      (f.residueFieldMap x)) := by
  refine (Valuation.isUniformInducing_withValMap _ _ _ (f.isEquiv_comap_residueFieldMap x)
    fun r hr ↦ ?_).uniformContinuous.continuous
  have hmem : {z : WithVal (X.valuation x).valuation |
      (X.valuation x).valuation z.ofVal < (X.valuation x).valuation r} ∈ nhds 0 :=
    (Valuation.hasBasis_nhds_zero_withVal (X.valuation x).valuation).mem_of_mem
      ((WithVal.toVal_eq_zero _ r).not.mpr hr)
  obtain ⟨k, hk⟩ := Filter.tendsto_atTop'.mp hnil _ hmem
  exact ⟨ϖ ^ k, pow_ne_zero k hϖ, by
    have hk' := hk k le_rfl
    rw [Set.mem_ofPred_eq, WithVal.ofVal_pow, WithVal.ofVal_toVal, ← map_pow] at hk'
    exact hk'.le⟩

private theorem isUnit_natCast_stalk {X : PreAdicSpace.{u}} {m : ℕ}
    (hm : IsUnit (m : (X.toPresheafedSpace.presheaf.obj (op ⊤)).obj)) (x : X) :
    IsUnit (m : X.toRingPresheafedSpace.presheaf.stalk x) := by
  have h := hm.map (X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x)).hom
  have heq : (X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x)).hom
      (m : (X.toPresheafedSpace.presheaf.obj (op ⊤)).obj) =
      (m : X.toRingPresheafedSpace.presheaf.stalk x) := map_natCast _ m
  exact heq ▸ h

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
    rw [show (X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x))
        (p : (X.toPresheafedSpace.presheaf.obj (op ⊤)).obj) =
        (p : X.toRingPresheafedSpace.presheaf.stalk x) from map_natCast _ p,
      map_natCast, map_natCast]
  exact f.continuous_withValMap_residueFieldMap_of_isTopologicallyNilpotent x hpY.ne_zero
    (hresEq ▸ hnil)

/-! ### Integral structure sheaves modulo `m` and `p^n` -/

/-- The canonical ring isomorphism identifying the valuation subring of `v` on `K` with that of
`Valued.v` on `WithVal v`. -/
private noncomputable def valuationSubringWithValEquiv {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) :
    v.valuationSubring ≃+* (Valued.v : Valuation (WithVal v) Γ₀).valuationSubring :=
  let φ : v.valuationSubring →+* (Valued.v : Valuation (WithVal v) Γ₀).valuationSubring :=
    ((WithVal.equiv v).symm.toRingHom.comp v.valuationSubring.subtype).codRestrict _ fun a ↦
      (Valuation.mem_valuationSubring_iff _ _).mpr
        ((WithVal.valued_toVal v a.val).trans_le
          ((Valuation.mem_valuationSubring_iff _ _).mp a.property))
  RingEquiv.ofBijective φ
    ⟨fun _ _ h ↦ Subtype.ext (WithVal.toVal_injective v (congrArg Subtype.val h)),
      fun b ↦ ⟨⟨b.val.ofVal, (Valuation.mem_valuationSubring_iff _ _).mpr
          (by simpa only [WithVal.apply_ofVal] using
            (Valuation.mem_valuationSubring_iff _ _).mp b.property)⟩,
        Subtype.ext (WithVal.toVal_ofVal v b.val)⟩⟩

/-- For a locally affinoid pre-adic space `X`, a point `x`, and `m : ℕ` invertible in `𝒪_{X,x}`,
the residue map followed by completion identifies `(𝒪_X⁺)_x ⧸ (m)` with `K(x)⁺ ⧸ (m)`. -/
private noncomputable def plusStalkQuotientToCompletionEquiv (X : PreAdicSpace.{u})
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
    (Ideal.span {(m : X.plusStalk x)}) (X.plusStalkEquiv x)
    (by rw [Ideal.map_span, Set.image_singleton, map_natCast])
  let eRes := (Ideal.quotEquivOfEq (by
        rw [pow_one] : Ideal.span {(m : X.plusStalk x)} =
          Ideal.span {(m : X.plusStalk x) ^ 1})).trans
      ((X.plusStalkQuotientEquiv x hX hmplus 1).trans
        (Ideal.quotEquivOfEq (by
          rw [pow_one, map_natCast] :
            Ideal.span {X.plusStalkResidue x (m : X.plusStalk x) ^ 1} =
              Ideal.span {(m : v.valuationSubring)})))
  let eWith := Ideal.quotientEquiv (Ideal.span {(m : v.valuationSubring)})
    (Ideal.span {(m : vSubW)}) (valuationSubringWithValEquiv v)
    (by rw [Ideal.map_span, Set.image_singleton, map_natCast])
  let eComp := (Valued.valuationSubringQuotientCompletionEquiv (ϖ := (m : vSubW)) hm_ne).trans
    (Ideal.quotEquivOfEq (by rw [map_natCast]))
  ((ePlus.trans eRes).trans eWith).trans eComp

/-- Evaluation of `plusStalkQuotientToCompletionEquiv` on quotient classes. -/
private theorem plusStalkQuotientToCompletionEquiv_mk (X : PreAdicSpace.{u})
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
    Ideal.quotEquivOfEq_mk, Ideal.quotientEquiv_mk,
    Valued.valuationSubringQuotientCompletionEquiv_mk, Ideal.quotEquivOfEq_mk]
  refine congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)
  rw [Valued.coe_valuationSubringToCompletion]
  exact congrArg (fun k ↦ ((WithVal.toVal (X.valuation x).valuation k :
    WithVal (X.valuation x).valuation) : (X.valuation x).valuation.Completion))
    (X.coe_plusStalkResidue (X.plusStalkEquiv x a))

/-- For a morphism `f : X ⟶ Y` of locally affinoid pre-adic spaces, if `m` is invertible in
`𝒪_{Y, f(x)}` and the induced map `K(f(x)) → K(x)` of completed residue fields is continuous and
surjective, then the induced map `(𝒪_Y⁺)_{f(x)} ⧸ (m) → (𝒪_X⁺)_x ⧸ (m)` is bijective. -/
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
    (by rw [Ideal.map_span, Set.image_singleton, map_natCast])
  have hcomp : (eKX ∘ Ideal.quotientMap (Ideal.span {(m : X.plusPresheaf.stalk x)})
      ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} (f.base x)).map f.plusPresheafMap ≫
        TopCat.Presheaf.stalkPushforward CommRingCat.{u} f.base X.plusPresheaf x).hom
      Ideal.span_natCast_le_comap) = eK ∘ eKY := by
    funext q
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(m : Y.plusPresheaf.stalk
      (f.base x))}) q
    -- Unfold `quotientMap` and both equivalences on `mk a`.
    erw [Function.comp_apply, Function.comp_apply, Ideal.quotientMap_mk]
    change plusStalkQuotientToCompletionEquiv X hX x m hmX (Ideal.Quotient.mk _ _) =
      eK (plusStalkQuotientToCompletionEquiv Y hY (f.base x) m hm (Ideal.Quotient.mk _ a))
    rw [plusStalkQuotientToCompletionEquiv_mk, plusStalkQuotientToCompletionEquiv_mk]
    refine congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)
    erw [Hom.coe_completedValuationSubringMap, f.completedResidueFieldMap_coe x hcont,
      WithVal.map_apply, WithVal.ofVal_toVal, f.residueFieldMap_residue x,
      ← coe_plusStalkEquiv_stalkPushforward_plusPresheafMap f x a]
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
`x ∈ X`, the induced map on completed residue fields `K(f(x)) →+* K(x)` is continuous and
surjective (hence an isomorphism carrying `K(f(x))⁺` onto `K(x)⁺`), then the morphism of quotient
sheaves `𝒪_Y⁺ / m ⟶ f_* (𝒪_X⁺ / m)` is an isomorphism. -/
theorem Hom.isIso_plusQuotientNatSheafMap {X Y : PreAdicSpace.{u}}
    (hX : isLocallyAffinoid X) (hY : isLocallyAffinoid Y)
    (f : X ⟶ Y) (hf : IsHomeomorph f.base) (m : ℕ)
    (hm : ∀ x : X, IsUnit (m : Y.toRingPresheafedSpace.presheaf.stalk (f.base x)))
    (hcont : ∀ x : X, Continuous (WithVal.map (Y.valuation (f.base x)).valuation
      (X.valuation x).valuation (f.residueFieldMap x)))
    (hsurj : ∀ x : X, Function.Surjective (f.completedResidueFieldMap x (hcont x))) :
    IsIso (f.plusQuotientNatSheafMap m) :=
  TopCat.Presheaf.isIso_quotientNatSheafMap_of_isHomeomorph hf f.plusPresheafMap m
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

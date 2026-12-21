/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
public import TauCeti.RingTheory.ReesAlgebra.BaseChange
import TauCeti.AlgebraicGeometry.Blowup.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.AlgebraicGeometry.Restrict

/-!
# Blowing up the inverse image of the centre

Let `I` be an ideal sheaf on a scheme `X` and let `g : X' ⟶ X` be a morphism of schemes. The
inverse image `I.comap g` cuts out the scheme-theoretic inverse image `g⁻¹(V(I))`. On the blowup
`Bl_{I.comap g} X'` the centre `V(I)` pulls back to the exceptional divisor, an effective Cartier
divisor, so the universal property of `Bl_I X` gives a morphism of blowups over `g`
(`AlgebraicGeometry.Scheme.IdealSheafData.blowupMap`), and with it a comparison morphism

`Bl_{I.comap g} X' ⟶ X' ×_X Bl_I X`

over `X'` (`AlgebraicGeometry.Scheme.IdealSheafData.blowupBaseChangeHom`).

* It is always a closed immersion. Over affine opens `U` of `X` and `U'` of `X'` with
  `g(U') ⊆ U`, it is the comparison `Proj S[(IS)t] ⟶ Spec S ×_{Spec R} Proj R[It]` of affine
  blowups for `R = Γ(X, U)`, `S = Γ(X', U')` and `I = I(U)`, which is a closed immersion
  (`TauCeti.AlgebraicGeometry.isClosedImmersion_affineBlowupBaseChangeHom`); these opens cover
  `X' ×_X Bl_I X`.
* For flat `g` it is an isomorphism: then the centre also pulls back to an effective Cartier
  divisor on `X' ×_X Bl_I X`, and the universal property of `Bl_{I.comap g} X'` gives the inverse.
  So blowing up commutes with flat base change, in particular with restriction to open
  subschemes.

When `g` is a closed immersion, for instance the inclusion of a closed subscheme `Z` of `X`, the
morphism `Bl_{I.comap g} Z ⟶ Bl_I X` is therefore a closed immersion. This closed subscheme of
`Bl_I X`, the blowup of `Z` along the inverse image of the centre, is the *strict transform* of
`Z` (Stacks Project, Definition 080D and Lemma 080E); its description as the scheme-theoretic
closure of the inverse image of `Z ∖ V(I)` is in
`TauCeti/AlgebraicGeometry/Blowup/StrictTransform/Basic.lean`.

## Main definitions

* `AlgebraicGeometry.Scheme.IdealSheafData.blowupMap I g`: the morphism
  `Bl_{I.comap g} X' ⟶ Bl_I X` over `g`.
* `AlgebraicGeometry.Scheme.IdealSheafData.blowupBaseChangeHom I g`: the comparison morphism
  `Bl_{I.comap g} X' ⟶ X' ×_X Bl_I X`.
* `AlgebraicGeometry.Scheme.IdealSheafData.blowupIso e h`: for an isomorphism `e : X ≅ Y` and
  `I = J.comap e.hom`, the isomorphism `Bl_I X ≅ Bl_J Y` over `e`.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.isClosedImmersion_blowupBaseChangeHom`: the comparison
  is a closed immersion.
* `AlgebraicGeometry.Scheme.IdealSheafData.isIso_blowupBaseChangeHom`: for flat `g` it is an
  isomorphism, and `AlgebraicGeometry.Scheme.IdealSheafData.isPullback_blowupMap_of_flat`: the
  square formed by the two blowups over `g` is cartesian;
  `AlgebraicGeometry.Scheme.IdealSheafData.isPullback_blowupMapOfEq_of_flat` gives the
  cartesian square for `blowupMapOfEq` when the source centre is only propositionally equal
  to the inverse-image centre.
* `AlgebraicGeometry.Scheme.IdealSheafData.isIso_blowupBaseChangeHom_of_forall_exists`:
  the comparison is an isomorphism whenever the Rees algebra comparison is injective on
  suitable affine charts.
* `AlgebraicGeometry.Scheme.IdealSheafData.isPullback_blowupMap_of_isIso` and
  `AlgebraicGeometry.Scheme.IdealSheafData.isPullback_blowupMapOfEq_of_isIso`: an isomorphic
  comparison gives a cartesian blowup square.
* `AlgebraicGeometry.Scheme.IdealSheafData.isClosedImmersion_blowupMap`: for a closed immersion
  `g`, the morphism of blowups `Bl_{I.comap g} X' ⟶ Bl_I X` is a closed immersion;
  `AlgebraicGeometry.Scheme.IdealSheafData.isOpenImmersion_blowupMap`: for an open immersion `g`
  it is an open immersion, onto the preimage of the image of `g`
  (`AlgebraicGeometry.Scheme.IdealSheafData.opensRange_blowupMap`).
* `AlgebraicGeometry.Scheme.IdealSheafData.blowupChartSpec`: the inclusion of the blowup
  restricted to an affine open `f : Spec R ⟶ X`, expressed in the coordinates `R`.
* `AlgebraicGeometry.Scheme.IdealSheafData.isOpenImmersion_blowupLift`: an open immersion `g`
  along which the centre pulls back to an effective Cartier divisor lifts to an open immersion
  into `Bl_I X`, onto the preimage of the image of `g`
  (`AlgebraicGeometry.Scheme.IdealSheafData.opensRange_blowupLift`).
* `AlgebraicGeometry.Scheme.IdealSheafData.isClosedImmersion_blowupLift`: a closed immersion
  along which the centre pulls back to an effective Cartier divisor lifts to a closed immersion.

## References

* [The Stacks Project, Lemma 0805](https://stacks.math.columbia.edu/tag/0805): the blowup of the
  inverse image of the centre is a closed subscheme of the base change of the blowup, equal to it
  for flat base change.
* [The Stacks Project, Definition 080D](https://stacks.math.columbia.edu/tag/080D): the strict
  transform.
* [The Stacks Project, Lemma 080E](https://stacks.math.columbia.edu/tag/080E): the strict
  transform of a closed subscheme is the blowup of that closed subscheme along the inverse image
  of the centre.
* The closed-immersion lift comparison and restriction of the exceptional ideal are adapted from
  [QPainleve, Blowup/StrictTransform/Basic](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Blowup/StrictTransform/Basic.lean)
  and [Blowup/StrictTransform/RegularCurve](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Blowup/StrictTransform/RegularCurve.lean)
  (Apache-2.0).
-/

public section

noncomputable section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

open TauCeti.AlgebraicGeometry

variable {X X' : Scheme.{u}} (I : X.IdealSheafData) (g : X' ⟶ X)

/-! ### The morphism of blowups and the comparison morphism -/

/-- The centre `V(I)` pulls back to an effective Cartier divisor on `Bl_{I.comap g} X'`, along
the structure morphism followed by `g`: it is the exceptional divisor of that blowup. -/
theorem isEffectiveCartier_comap_blowupToBase_comp :
    (I.comap ((I.comap g).blowupToBase ≫ g)).IsEffectiveCartier := by
  rw [comap_comp]
  exact (I.comap g).isEffectiveCartier_comap_blowupToBase

/-- The **morphism of blowups over `g`**: the morphism `Bl_{I.comap g} X' ⟶ Bl_I X` lifting
`Bl_{I.comap g} X' ⟶ X' ⟶ X` (`blowupMap_blowupToBase`), the unique such lift
(`eq_blowupMap`). It is a closed immersion when `g` is (`isClosedImmersion_blowupMap`), and an
open immersion when `g` is (`isOpenImmersion_blowupMap`). -/
def blowupMap : (I.comap g).blowup ⟶ I.blowup :=
  I.blowupLift ((I.comap g).blowupToBase ≫ g) (I.isEffectiveCartier_comap_blowupToBase_comp g)

variable {g} in
/-- The morphism of blowups over `g` when the source centre `J` is identified with `I.comap g`. -/
def blowupMapOfEq {J : X'.IdealSheafData} (h : J = I.comap g) : J.blowup ⟶ I.blowup :=
  eqToHom (congrArg blowup h) ≫ I.blowupMap g

/-- For the inverse-image centre itself, the morphism is `IdealSheafData.blowupMap`. -/
@[simp]
theorem blowupMapOfEq_rfl : I.blowupMapOfEq (g := g) rfl = I.blowupMap g :=
  Category.id_comp _

/-- The morphism of blowups lies over `g`. -/
@[reassoc (attr := simp)]
theorem blowupMap_blowupToBase :
    I.blowupMap g ≫ I.blowupToBase = (I.comap g).blowupToBase ≫ g :=
  I.blowupLift_blowupToBase _ _

variable {g} in
/-- The morphism `IdealSheafData.blowupMapOfEq` with source centre `J` lies over `g`. -/
@[reassoc (attr := simp)]
theorem blowupMapOfEq_blowupToBase {J : X'.IdealSheafData} (h : J = I.comap g) :
    I.blowupMapOfEq h ≫ I.blowupToBase = J.blowupToBase ≫ g := by
  subst J
  simp only [blowupMapOfEq_rfl, blowupMap_blowupToBase]

variable {g} in
/-- Pointwise form of `blowupMapOfEq_blowupToBase`: a point of `Bl_J X'` maps to the same point of
`X` through either side of the square. -/
@[simp]
theorem blowupMapOfEq_blowupToBase_apply {J : X'.IdealSheafData} (h : J = I.comap g)
    (x : J.blowup) : I.blowupToBase (I.blowupMapOfEq h x) = g (J.blowupToBase x) := by
  rw [← Scheme.Hom.comp_apply, blowupMapOfEq_blowupToBase, Scheme.Hom.comp_apply]

/-- Every morphism `Bl_{I.comap g} X' ⟶ Bl_I X` over `g` is the morphism of blowups. -/
theorem eq_blowupMap {h : (I.comap g).blowup ⟶ I.blowup}
    (hh : h ≫ I.blowupToBase = (I.comap g).blowupToBase ≫ g) : h = I.blowupMap g :=
  I.eq_blowupLift _ hh

/-- Lifting through `Bl_{I.comap g} X'` and then mapping to `Bl_I X` is lifting the composite
through `Bl_I X`. -/
@[reassoc]
theorem blowupLift_blowupMap {T : Scheme.{u}} (f : T ⟶ X')
    (hf : ((I.comap g).comap f).IsEffectiveCartier) (hfg : (I.comap (f ≫ g)).IsEffectiveCartier) :
    (I.comap g).blowupLift f hf ≫ I.blowupMap g = I.blowupLift (f ≫ g) hfg :=
  I.eq_blowupLift hfg
    (by rw [Category.assoc, blowupMap_blowupToBase, blowupLift_blowupToBase_assoc])

/-- The inverse image of an ideal sheaf `J` of `X` in `Bl_I X` pulls back along the morphism of
blowups to the inverse image of `J.comap g` in `Bl_{I.comap g} X'`. For `J = I`, the exceptional
divisor of `Bl_I X` pulls back to the exceptional divisor of `Bl_{I.comap g} X'`. -/
theorem comap_comap_blowupMap (J : X.IdealSheafData) :
    (J.comap I.blowupToBase).comap (I.blowupMap g) =
      (J.comap g).comap (I.comap g).blowupToBase := by
  rw [← comap_comp, blowupMap_blowupToBase, comap_comp]

/-- The **comparison of blowups under base change**: the morphism
`Bl_{I.comap g} X' ⟶ X' ×_X Bl_I X` with components the structure morphism of the blowup of `X'`
and the morphism of blowups. It is a closed immersion (`isClosedImmersion_blowupBaseChangeHom`),
and an isomorphism for flat `g` (`isIso_blowupBaseChangeHom`). -/
def blowupBaseChangeHom : (I.comap g).blowup ⟶ pullback g I.blowupToBase :=
  pullback.lift (I.comap g).blowupToBase (I.blowupMap g) (I.blowupMap_blowupToBase g).symm

/-- The comparison is a morphism over `X'`. -/
@[reassoc (attr := simp)]
theorem blowupBaseChangeHom_fst :
    I.blowupBaseChangeHom g ≫ pullback.fst _ _ = (I.comap g).blowupToBase :=
  pullback.lift_fst _ _ _

/-- The projection of the comparison to `Bl_I X` is the morphism of blowups. -/
@[reassoc (attr := simp)]
theorem blowupBaseChangeHom_snd :
    I.blowupBaseChangeHom g ≫ pullback.snd _ _ = I.blowupMap g :=
  pullback.lift_snd _ _ _

/-- Two morphisms into `X' ×_X Bl_I X` agree if they agree after projecting to `X'` and the
centre `V(I)` pulls back to an effective Cartier divisor along their common composite to `X`. -/
theorem pullback_blowupToBase_hom_ext {T : Scheme.{u}} {u v : T ⟶ pullback g I.blowupToBase}
    (h : u ≫ pullback.fst _ _ = v ≫ pullback.fst _ _)
    (hf : (I.comap (u ≫ pullback.fst _ _ ≫ g)).IsEffectiveCartier) : u = v := by
  refine pullback.hom_ext h (I.blowup_hom_ext ?_ ?_)
  · simp only [Category.assoc, ← pullback.condition, reassoc_of% h]
  · rwa [Category.assoc, ← pullback.condition]

/-- **The blowup of `X'` along the inverse image of the centre is the base change of the blowup
of `X` along `V(I)`** whenever the comparison morphism `I.blowupBaseChangeHom g` is an
isomorphism. -/
theorem isPullback_blowupMap_of_isIso [IsIso (I.blowupBaseChangeHom g)] :
    IsPullback (I.comap g).blowupToBase (I.blowupMap g) g I.blowupToBase :=
  IsPullback.of_iso_pullback ⟨(I.blowupMap_blowupToBase g).symm⟩
    (asIso (I.blowupBaseChangeHom g)) (I.blowupBaseChangeHom_fst g)
    (I.blowupBaseChangeHom_snd g)

variable {g} in
/-- A blowup whose centre `J` equals `I.comap g` is the pullback of `I.blowup` whenever
`I.blowupBaseChangeHom g` is an isomorphism. -/
theorem isPullback_blowupMapOfEq_of_isIso {J : X'.IdealSheafData} (h : J = I.comap g)
    [IsIso (I.blowupBaseChangeHom g)] :
    IsPullback J.blowupToBase (I.blowupMapOfEq h) g I.blowupToBase := by
  subst J
  simpa only [blowupMapOfEq_rfl] using I.isPullback_blowupMap_of_isIso g

/-! ### Flat base change -/

section Flat

variable [Flat g]

/-- For flat `g`, the inverse image of the centre is an effective Cartier divisor on
`X' ×_X Bl_I X`: it is the pullback of the exceptional divisor along the flat projection to
`Bl_I X`. -/
private theorem isEffectiveCartier_comap_comap_pullback_fst :
    ((I.comap g).comap (pullback.fst g I.blowupToBase)).IsEffectiveCartier := by
  rw [← comap_comp, pullback.condition, comap_comp]
  exact I.isEffectiveCartier_comap_blowupToBase.comap _

/-- **Blowing up commutes with flat base change**: for flat `g`, the comparison
`Bl_{I.comap g} X' ⟶ X' ×_X Bl_I X` is an isomorphism. Its inverse is the lift of the projection
`X' ×_X Bl_I X ⟶ X'` given by the universal property of `Bl_{I.comap g} X'`. -/
instance isIso_blowupBaseChangeHom : IsIso (I.blowupBaseChangeHom g) := by
  set ψ := (I.comap g).blowupLift (pullback.fst g I.blowupToBase)
    (I.isEffectiveCartier_comap_comap_pullback_fst g)
  refine ⟨ψ, ?_, ?_⟩
  · refine (I.comap g).blowup_hom_ext (by simp [ψ]) ?_
    simpa [ψ] using (I.comap g).isEffectiveCartier_comap_blowupToBase
  · refine I.pullback_blowupToBase_hom_ext g (by simp [ψ]) ?_
    rw [Category.assoc, blowupBaseChangeHom_fst_assoc, (I.comap g).blowupLift_blowupToBase_assoc,
      comap_comp]
    exact I.isEffectiveCartier_comap_comap_pullback_fst g

/-- **The blowup of `X'` along the inverse image of the centre is the base change of the blowup
of `X` along `V(I)`**, for flat `g`: the square formed by the two blowups over `g` is
cartesian. -/
theorem isPullback_blowupMap_of_flat :
    IsPullback (I.comap g).blowupToBase (I.blowupMap g) g I.blowupToBase :=
  I.isPullback_blowupMap_of_isIso g

variable {g} in
/-- For flat `g`, a blowup whose centre `J` equals `I.comap g` is the pullback of `I.blowup`. -/
theorem isPullback_blowupMapOfEq_of_flat {J : X'.IdealSheafData} (h : J = I.comap g) :
    IsPullback J.blowupToBase (I.blowupMapOfEq h) g I.blowupToBase :=
  I.isPullback_blowupMapOfEq_of_isIso h

/-- Over a closed point `y`, `P.blowupMap (Y.fromSpecStalk y)` is injective on points over the
closed point of `Spec 𝒪_{Y,y}`. -/
theorem eq_of_blowupMap_fromSpecStalk_eq {Y : Scheme.{u}} {y : Y}
    (hy : IsClosed ({y} : Set Y)) {P : Y.IdealSheafData}
    {x₁ x₂ : (P.comap (Y.fromSpecStalk y)).blowup}
    (hm : P.blowupMap (Y.fromSpecStalk y) x₁ = P.blowupMap (Y.fromSpecStalk y) x₂)
    (hx₁ : (P.comap (Y.fromSpecStalk y)).blowupToBase x₁ =
      IsLocalRing.closedPoint (Y.presheaf.stalk y))
    (hx₂ : (P.comap (Y.fromSpecStalk y)).blowupToBase x₂ =
      IsLocalRing.closedPoint (Y.presheaf.stalk y)) :
    x₁ = x₂ := by
  let ψ := Y.fromSpecStalk y; let m := P.blowupMap ψ; let q := Spec.map (Y.residue y)
  have : Flat ψ := Flat.of_stalkMap ψ fun z ↦
    RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (ψ.stalkMap z))
  have : IsClosedImmersion (Y.fromSpecResidueField y) :=
    isClosed_singleton_iff_isClosedImmersion.mp hy
  have hq_pt : q (IsLocalRing.closedPoint (Y.residueField y)) =
      IsLocalRing.closedPoint (Y.presheaf.stalk y) :=
    PrimeSpectrum.ext (by
      -- Identify the closed point via the kernel of the residue homomorphism.
      change Ideal.comap (Y.residue y).hom (IsLocalRing.maximalIdeal (Y.residueField y)) =
        IsLocalRing.maximalIdeal (Y.presheaf.stalk y)
      rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot]
      exact IsLocalRing.ker_eq_maximalIdeal (Y.residue y).hom (Y.residue_surjective y))
  have hcomp : IsPullback (pullback.fst (P.comap ψ).blowupToBase q ≫ m)
      (pullback.snd (P.comap ψ).blowupToBase q) P.blowupToBase (Y.fromSpecResidueField y) :=
    -- The residue-field point factors through the spectrum of the stalk by definition.
    (show q ≫ ψ = Y.fromSpecResidueField y from rfl) ▸
      (IsPullback.of_hasPullback (P.comap ψ).blowupToBase q).paste_horiz
        (P.isPullback_blowupMap_of_flat ψ).flip
  have hj_ci : IsClosedImmersion (pullback.fst (P.comap ψ).blowupToBase q ≫ m) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hcomp.flip inferInstance
  obtain ⟨z₁, hz₁, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := (P.comap ψ).blowupToBase) (g := q) x₁ _ (hx₁.trans hq_pt.symm)
  obtain ⟨z₂, hz₂, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := (P.comap ψ).blowupToBase) (g := q) x₂ _ (hx₂.trans hq_pt.symm)
  have hz_eq : (pullback.fst (P.comap ψ).blowupToBase q ≫ m) z₁ =
      (pullback.fst (P.comap ψ).blowupToBase q ≫ m) z₂ := by
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hz₁, hz₂, hm]
  exact hz₁.symm.trans ((congrArg (pullback.fst (P.comap ψ).blowupToBase q)
    (hj_ci.isClosedEmbedding.injective hz_eq)).trans hz₂)

end Flat

section Iso

variable {X Y Z : Scheme.{u}} (e : X ≅ Y) {I : X.IdealSheafData} {J : Y.IdealSheafData}
  (h : I = J.comap e.hom)

/-- **An isomorphism of schemes lifts to their blowups** along ideal sheaves that it matches: for
`e : X ≅ Y` and `I = J.comap e.hom`, the morphism of blowups over `e` is an isomorphism
`Bl_I X ≅ Bl_J Y`, as blowing up commutes with the flat base change `e`. It lies over `e`
(`blowupIso_hom_blowupToBase`), and is the unique morphism doing so (`eq_blowupIso_hom`). -/
def blowupIso : I.blowup ≅ J.blowup :=
  have : IsIso (J.blowupMap e.hom) := (J.isPullback_blowupMap_of_flat e.hom).isIso_snd_of_isIso
  eqToIso (congrArg blowup h) ≪≫ asIso (J.blowupMap e.hom)

/-- The isomorphism of blowups lies over the isomorphism of schemes. -/
@[reassoc (attr := simp)]
theorem blowupIso_hom_blowupToBase :
    (blowupIso e h).hom ≫ J.blowupToBase = I.blowupToBase ≫ e.hom := by
  subst h
  simp [blowupIso]

/-- The inverse of the isomorphism of blowups lies over the inverse of the isomorphism of
schemes. -/
@[reassoc (attr := simp)]
theorem blowupIso_inv_blowupToBase :
    (blowupIso e h).inv ≫ I.blowupToBase = J.blowupToBase ≫ e.inv := by
  rw [Iso.inv_comp_eq, blowupIso_hom_blowupToBase_assoc, Iso.hom_inv_id, Category.comp_id]

/-- **Uniqueness of the isomorphism of blowups**: every morphism `Bl_I X ⟶ Bl_J Y` lying over `e`
is `blowupIso e h`. Transported along `I = J.comap e.hom`, this is `eq_blowupMap`. -/
theorem eq_blowupIso_hom {f : I.blowup ⟶ J.blowup}
    (hf : f ≫ J.blowupToBase = I.blowupToBase ≫ e.hom) : f = (blowupIso e h).hom := by
  subst h
  simpa [blowupIso] using J.eq_blowupMap e.hom hf

/-- The isomorphism of blowups induced by the identity is the identity. -/
@[simp]
theorem blowupIso_refl (h : I = I.comap (Iso.refl X).hom) :
    blowupIso (Iso.refl X) h = Iso.refl _ :=
  Iso.ext (eq_blowupIso_hom _ _ (by simp)).symm

/-- The isomorphism of blowups induced by the inverse isomorphism is the inverse. -/
theorem blowupIso_symm :
    blowupIso e.symm (by rw [h, ← comap_comp, Iso.symm_hom, Iso.inv_hom_id, comap_id]) =
      (blowupIso e h).symm :=
  Iso.ext (eq_blowupIso_hom _ _ (by simp)).symm

/-- The isomorphism of blowups induced by a composite of isomorphisms is the composite. -/
theorem blowupIso_trans (e' : Y ≅ Z) {L : Z.IdealSheafData} (h' : J = L.comap e'.hom) :
    blowupIso (e ≪≫ e') (by rw [h, h', ← comap_comp, Iso.trans_hom]) =
      blowupIso e h ≪≫ blowupIso e' h' :=
  Iso.ext (eq_blowupIso_hom _ _ (by simp)).symm

end Iso

/-- **Blowing up commutes with restriction to open subschemes**: for an open immersion `g`, the
morphism of blowups `Bl_{I.comap g} X' ⟶ Bl_I X` is an open immersion, with image the preimage of
the image of `g` (`opensRange_blowupMap`). -/
instance isOpenImmersion_blowupMap [IsOpenImmersion g] : IsOpenImmersion (I.blowupMap g) :=
  MorphismProperty.of_isPullback (I.isPullback_blowupMap_of_flat g) ‹_›

/-- For an open immersion `g`, the image of the morphism of blowups is the preimage in `Bl_I X` of
the image of `g`. -/
theorem opensRange_blowupMap [IsOpenImmersion g] :
    (I.blowupMap g).opensRange = I.blowupToBase ⁻¹ᵁ g.opensRange := by
  rw [← Scheme.Hom.opensRange_pullbackSnd,
    ← Scheme.Hom.opensRange_comp_of_isIso (I.blowupBaseChangeHom g)]
  congr 1
  exact (I.blowupBaseChangeHom_snd g).symm

section SpecChart

variable {R : CommRingCat.{u}}
  (f : Spec R ⟶ X) [IsOpenImmersion f]

private def blowupChartSpecIso {J : Ideal R} (hJ : I.comap f = ofIdealSpec J) :
    Proj (reesAlgebra.grade J) ≅
      Proj (reesAlgebra.grade (I.ideal ⟨f.opensRange, isAffineOpen_opensRange f⟩)) := by
  let J₀ := I.ideal ⟨f.opensRange, isAffineOpen_opensRange f⟩
  letI : Algebra Γ(X, f.opensRange) R := f.specChartRingHom.hom.toAlgebra
  haveI : Module.Flat Γ(X, f.opensRange) R :=
    RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso f.specChartRingHom)
  haveI : IsIso (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, f.opensRange) R))) := by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
    infer_instance
  exact eqToIso (congrArg (fun K : Ideal R ↦ Proj (reesAlgebra.grade K))
    (I.ideal_map_specChartRingHom f hJ).symm) ≪≫
      asIso (affineBlowupBaseChangeHom J₀ R) ≪≫ asIso (pullback.fst _ _)

private theorem blowupChartSpecIso_hom_toSpecCoeff {J : Ideal R}
    (hJ : I.comap f = ofIdealSpec J) :
    (blowupChartSpecIso I f hJ).hom ≫
        Proj.toSpecCoeff (reesAlgebra.grade (I.ideal ⟨f.opensRange, isAffineOpen_opensRange f⟩)) =
      Proj.toSpecCoeff (reesAlgebra.grade J) ≫ Spec.map f.specChartRingHom := by
  have hmap := I.ideal_map_specChartRingHom f hJ
  unfold blowupChartSpecIso
  simp only [Iso.trans_hom, asIso_hom, eqToIso.hom, Category.assoc,
    pullback.condition, affineBlowupBaseChangeHom_snd_assoc]
  have h {K L : Ideal R} (e : K = L) :
      eqToHom (congrArg (fun A : Ideal R ↦ Proj (reesAlgebra.grade A)) e) ≫
        Proj.toSpecCoeff (reesAlgebra.grade L) = Proj.toSpecCoeff (reesAlgebra.grade K) := by
    subst L
    simp
  rw [← Category.assoc]
  exact congrArg (· ≫ Spec.map f.specChartRingHom) (h hmap.symm)

/-- The inclusion of the blowup restricted to the affine open `f : Spec R ⟶ X`, expressed
in the coordinates `R`. The pullback of the centre is defined by the ideal `J` of `R`. -/
def blowupChartSpec {J : Ideal R} (hJ : I.comap f = ofIdealSpec J) :
    Proj (reesAlgebra.grade J) ⟶ I.blowup :=
  (blowupChartSpecIso I f hJ).hom ≫ I.blowupChart (isAffineOpen_opensRange f)

instance {J : Ideal R} (hJ : I.comap f = ofIdealSpec J) :
    IsOpenImmersion (I.blowupChartSpec f hJ) := by
  rw [blowupChartSpec]
  infer_instance

/-- Over the affine open `f : Spec R ⟶ X`, the blowup projection is given by the coefficient map
from the projective spectrum of the Rees algebra of `J`. -/
@[reassoc]
theorem blowupChartSpec_blowupToBase {J : Ideal R} (hJ : I.comap f = ofIdealSpec J) :
    I.blowupChartSpec f hJ ≫ I.blowupToBase = Proj.toSpecCoeff (reesAlgebra.grade J) ≫ f := by
  rw [blowupChartSpec, Category.assoc, blowupChart_blowupToBase,
    ← Category.assoc, blowupChartSpecIso_hom_toSpecCoeff, Category.assoc,
    f.specChartRingHom_fromSpec]

/-- The projective spectrum of the Rees algebra of `J` is the pullback of the blowup along
the affine open immersion `f`. -/
theorem isPullback_blowupChartSpec {J : Ideal R} (hJ : I.comap f = ofIdealSpec J) :
    IsPullback (Proj.toSpecCoeff (reesAlgebra.grade J)) (I.blowupChartSpec f hJ)
      f I.blowupToBase := by
  refine (I.isPullback_blowupChart_fromSpec (isAffineOpen_opensRange f)).of_iso'
    (blowupChartSpecIso I f hJ) (asIso (Spec.map f.specChartRingHom)) (Iso.refl _) (Iso.refl _)
    (blowupChartSpecIso_hom_toSpecCoeff I f hJ) ?_ ?_ (by simp)
  · simp [blowupChartSpec]
  · simpa only [asIso_hom, Iso.refl_hom, Category.comp_id] using f.specChartRingHom_fromSpec

/-- The image of the chart over `f` is the preimage of the image of `f`. -/
theorem opensRange_blowupChartSpec {J : Ideal R} (hJ : I.comap f = ofIdealSpec J) :
    (I.blowupChartSpec f hJ).opensRange = I.blowupToBase ⁻¹ᵁ f.opensRange := by
  exact (Scheme.Hom.opensRange_comp_of_isIso (blowupChartSpecIso I f hJ).hom
    (I.blowupChart (isAffineOpen_opensRange f))).trans
      (I.opensRange_blowupChart (isAffineOpen_opensRange f))

end SpecChart

/-- When the centre pulls back to an effective Cartier divisor along `g`, the blowup of `X'` along
the inverse image of the centre is `X'` itself, and the lift of `g` to `Bl_I X` is the morphism of
blowups. -/
theorem blowupLift_eq_inv_blowupToBase_comp_blowupMap
    (hg : (I.comap g).IsEffectiveCartier) [IsIso (I.comap g).blowupToBase] :
    I.blowupLift g hg = inv (I.comap g).blowupToBase ≫ I.blowupMap g :=
  (I.eq_blowupLift hg (by simp)).symm

/-- The lift to the blowup of an open immersion `g`, along which the centre pulls back to an
effective Cartier divisor, is an open immersion. -/
theorem isOpenImmersion_blowupLift [IsOpenImmersion g] (hg : (I.comap g).IsEffectiveCartier) :
    IsOpenImmersion (I.blowupLift g hg) := by
  have := hg.isIso_blowupToBase
  rw [blowupLift_eq_inv_blowupToBase_comp_blowupMap]
  infer_instance

/-- The image of the lift to the blowup of an open immersion `g`, along which the centre pulls
back to an effective Cartier divisor, is the preimage in `Bl_I X` of the image of `g`. -/
theorem opensRange_blowupLift [IsOpenImmersion g] (hg : (I.comap g).IsEffectiveCartier) :
    have := I.isOpenImmersion_blowupLift g hg
    (I.blowupLift g hg).opensRange = I.blowupToBase ⁻¹ᵁ g.opensRange := by
  have := hg.isIso_blowupToBase
  simp_rw [blowupLift_eq_inv_blowupToBase_comp_blowupMap, Scheme.Hom.opensRange_comp_of_isIso,
    opensRange_blowupMap]

/-- The lift and the morphism of blowups have the same scheme-theoretic image when the inverse
image of the centre is effective Cartier. -/
@[simp]
theorem ker_blowupLift (hg : (I.comap g).IsEffectiveCartier) :
    (I.blowupLift g hg).ker = (I.blowupMap g).ker := by
  have := hg.isIso_blowupToBase
  rw [blowupLift_eq_inv_blowupToBase_comp_blowupMap, Scheme.Hom.ker_comp_of_isIso]

/-- The exceptional ideal on the blowup restricts along a lift to the inverse image of
the centre ideal. -/
@[simp]
theorem comap_blowupLift_comap_blowupToBase (hg : (I.comap g).IsEffectiveCartier) :
    (I.comap I.blowupToBase).comap (I.blowupLift g hg) = I.comap g := by
  rw [← comap_comp, blowupLift_blowupToBase]

/-! ### The comparison is a closed immersion -/

/-- Over affine opens `U` of `X` and `U'` of `X'` with `g(U') ⊆ U`, the comparison of blowups is
the base change of an affine blowup comparison `c` along an open immersion whose image contains
the preimage of `U'`. -/
private theorem exists_isPullback_blowupBaseChangeHom_of_comparison {U : X.Opens} {U' : X'.Opens}
    (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (e : U' ≤ g ⁻¹ᵁ U)
    (c : Proj (reesAlgebra.grade ((I.comap g).ideal ⟨U', hU'⟩)) ⟶
      pullback (Proj.toSpecCoeff (reesAlgebra.grade (I.ideal ⟨U, hU⟩))) (Spec.map (g.appLE U U' e)))
    (hcs : c ≫ pullback.snd _ _ =
      Proj.toSpecCoeff (reesAlgebra.grade ((I.comap g).ideal ⟨U', hU'⟩))) :
    ∃ b : pullback (Proj.toSpecCoeff (reesAlgebra.grade (I.ideal ⟨U, hU⟩)))
        (Spec.map (g.appLE U U' e)) ⟶ pullback g I.blowupToBase,
      IsOpenImmersion b ∧
        IsPullback ((I.comap g).blowupChart hU') c (I.blowupBaseChangeHom g) b ∧
        pullback.fst g I.blowupToBase ⁻¹' U' ⊆ Set.range b := by
  have hsq : Spec.map (g.appLE U U' e) ≫ hU.fromSpec = hU'.fromSpec ≫ g :=
    IsAffineOpen.SpecMap_appLE_fromSpec g hU hU' e
  -- `Spec Γ(X', U') ×_{Spec Γ(X, U)} Proj Γ(X, U)[I(U)t]` is the base change of `Bl_I X` along
  -- `Spec Γ(X', U') ⟶ X' ⟶ X`, by pasting with the affine chart of `Bl_I X` over `U`.
  have hout := (IsPullback.of_hasPullback (Proj.toSpecCoeff (reesAlgebra.grade (I.ideal ⟨U, hU⟩)))
    (Spec.map (g.appLE U U' e))).paste_horiz (I.isPullback_blowupChart_fromSpec hU).flip
  rw [hsq] at hout
  obtain ⟨b, hbfst, hbsnd⟩ : ∃ b : pullback _ (Spec.map (g.appLE U U' e)) ⟶
      pullback g I.blowupToBase, b ≫ pullback.fst _ _ = pullback.snd _ _ ≫ hU'.fromSpec ∧
        b ≫ pullback.snd _ _ = pullback.fst _ _ ≫ I.blowupChart hU :=
    ⟨pullback.lift _ _ (by simpa only [Category.assoc] using hout.w.symm),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  -- so it is also the base change of `X' ×_X Bl_I X` along `Spec Γ(X', U') ⟶ X'`.
  have hbot : IsPullback b (pullback.snd _ _) (pullback.fst g I.blowupToBase) hU'.fromSpec :=
    IsPullback.of_right (by rwa [hbsnd]) hbfst (IsPullback.of_hasPullback g I.blowupToBase).flip
  have h₁ : (I.comap g).blowupChart hU' ≫ (I.comap g).blowupToBase =
      c ≫ pullback.snd _ _ ≫ hU'.fromSpec := by
    rw [blowupChart_blowupToBase, reassoc_of% hcs]
  have hcomm : (I.comap g).blowupChart hU' ≫ I.blowupBaseChangeHom g = c ≫ b := by
    refine I.pullback_blowupToBase_hom_ext g (by rw [Category.assoc, Category.assoc,
      blowupBaseChangeHom_fst, hbfst, h₁]) ?_
    rw [Category.assoc, blowupBaseChangeHom_fst_assoc, comap_comp, comap_comp]
    exact (I.comap g).isEffectiveCartier_comap_blowupToBase.comap _
  refine ⟨b, MorphismProperty.of_isPullback hbot.flip inferInstance,
    IsPullback.of_bot ?_ hcomm hbot, fun p hp ↦ ?_⟩
  · simpa [hcs] using ((I.comap g).isPullback_blowupChart_fromSpec hU').flip
  · rw [← hU'.range_fromSpec, ← Scheme.Pullback.range_fst] at hp
    obtain ⟨q, rfl⟩ := hp
    exact ⟨hbot.isoPullback.inv q, by rw [← Scheme.Hom.comp_apply, hbot.isoPullback_inv_fst]⟩

private theorem morphismProperty_blowupBaseChangeHom_of_forall_exists
    (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    (h : ∀ p : X', ∃ (U : X.Opens) (hU : IsAffineOpen U) (U' : X'.Opens) (_ : IsAffineOpen U')
      (e : U' ≤ g ⁻¹ᵁ U), p ∈ U' ∧
        letI : Algebra Γ(X, U) Γ(X', U') := (g.appLE U U' e).hom.toAlgebra
        P (affineBlowupBaseChangeHom (I.ideal ⟨U, hU⟩) Γ(X', U'))) :
    P (I.blowupBaseChangeHom g) := by
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := P) fun p ↦ ?_
  obtain ⟨U, hU, U', hU', e, hpU', hP⟩ := h (pullback.fst g I.blowupToBase p)
  let := (g.appLE U U' e).hom.toAlgebra
  obtain ⟨c, hc, hcs⟩ : ∃ c : Proj (reesAlgebra.grade ((I.comap g).ideal ⟨U', hU'⟩)) ⟶
      pullback (Proj.toSpecCoeff (reesAlgebra.grade (I.ideal ⟨U, hU⟩)))
        (Spec.map (g.appLE U U' e)),
      P c ∧ c ≫ pullback.snd _ _ =
        Proj.toSpecCoeff (reesAlgebra.grade ((I.comap g).ideal ⟨U', hU'⟩)) := by
    rw [I.ideal_comap_of_le g ⟨U, hU⟩ ⟨U', hU'⟩ e]
    exact ⟨affineBlowupBaseChangeHom _ _, hP, affineBlowupBaseChangeHom_snd _ _⟩
  obtain ⟨b, _, hbc, hb⟩ :=
    I.exists_isPullback_blowupBaseChangeHom_of_comparison g hU hU' e c hcs
  refine ⟨b.opensRange,
    Scheme.Hom.mem_opensRange.mpr (Set.mem_range.mp (hb (Set.mem_preimage.mpr hpU'))), ?_⟩
  exact IsZariskiLocalAtTarget.morphismRestrict_of_isPullback hbc hc

/-- **The blowup of the inverse image of the centre is a closed subscheme of the base change of
the blowup**: for every morphism `g : X' ⟶ X`, the comparison
`Bl_{I.comap g} X' ⟶ X' ×_X Bl_I X` is a closed immersion. -/
instance isClosedImmersion_blowupBaseChangeHom :
    IsClosedImmersion (I.blowupBaseChangeHom g) := by
  refine I.morphismProperty_blowupBaseChangeHom_of_forall_exists g (@IsClosedImmersion) fun p ↦ ?_
  obtain ⟨U, hU, hpU, -⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (g p))
  obtain ⟨U', hU', hpU', hU'U⟩ :=
    exists_isAffineOpen_mem_and_subset ((Scheme.Hom.mem_preimage g).mpr hpU)
  exact ⟨U, hU, U', hU', hU'U, hpU', inferInstance⟩

/-- **Local criterion for arbitrary blowup base change**: the comparison
`Bl_{I.comap g} X' ⟶ X' ×_X Bl_I X` is an isomorphism whenever every point of `X'` has an affine
neighbourhood `U'` mapping into an affine open `U ⊆ X` on which the Rees algebra comparison map
`reesAlgebra.baseChangeHom (I.ideal ⟨U, hU⟩) Γ(X', U')` is injective. -/
theorem isIso_blowupBaseChangeHom_of_forall_exists
    (h : ∀ p : X', ∃ (U : X.Opens) (hU : IsAffineOpen U) (U' : X'.Opens) (_ : IsAffineOpen U')
      (e : U' ≤ g ⁻¹ᵁ U), p ∈ U' ∧
        letI : Algebra Γ(X, U) Γ(X', U') := (g.appLE U U' e).hom.toAlgebra
        Function.Injective (reesAlgebra.baseChangeHom (I.ideal ⟨U, hU⟩) Γ(X', U'))) :
    IsIso (I.blowupBaseChangeHom g) := by
  rw [← MorphismProperty.isomorphisms.iff]
  refine I.morphismProperty_blowupBaseChangeHom_of_forall_exists g _ fun p ↦ ?_
  obtain ⟨U, hU, U', hU', e, hpU', hinj⟩ := h p
  let := (g.appLE U U' e).hom.toAlgebra
  exact ⟨U, hU, U', hU', e, hpU', (MorphismProperty.isomorphisms.iff _).mpr
    (isIso_affineBlowupBaseChangeHom_of_injective _ _ hinj)⟩

/-- **The blowup of a closed subscheme is a closed subscheme of the blowup**: for a closed
immersion `g : X' ⟶ X`, the morphism of blowups `Bl_{I.comap g} X' ⟶ Bl_I X` is a closed
immersion. Its image is the strict transform of `X'` (Stacks Project, Lemma 080E). -/
instance isClosedImmersion_blowupMap [IsClosedImmersion g] :
    IsClosedImmersion (I.blowupMap g) := by
  rw [← blowupBaseChangeHom_snd]
  infer_instance

/-- If the centre restricts to an effective Cartier divisor, the lift of a closed immersion
to the blowup is a closed immersion. -/
theorem isClosedImmersion_blowupLift [IsClosedImmersion g] (hg : (I.comap g).IsEffectiveCartier) :
    IsClosedImmersion (I.blowupLift g hg) := by
  have := hg.isIso_blowupToBase
  rw [blowupLift_eq_inv_blowupToBase_comp_blowupMap]
  infer_instance

end AlgebraicGeometry.Scheme.IdealSheafData

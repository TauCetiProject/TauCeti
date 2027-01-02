/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars.FirstOrder.Mixed.Basic
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars.FirstOrder.Twist

/-!
# Equivariance of mixed infinitesimal twists

Let `D` and `E` be derivations of an algebra `B` over a commutative ring `K`, and let `e, f : K`
have square zero. For `X = 1 + e • D` and `Y = 1 + f • E`, the mixed restriction is the functor on
`B`-modules which restricts scalars successively along `X, Y, X⁻¹, Y⁻¹`
(`TauCeti.derivationLieAlgebra.mixedRestriction`). It is isomorphic to restriction along
`1 + (e * f) • ⁅D, E⁆`. Let a monoid `H` act on `B` by automorphisms `a h` which fix the scalars,
and let `T_h` be the twist by `h`, that is, restriction of scalars along `(a h)⁻¹`.

Inner corrections `b` of `D` and `c` of `E` (`TauCeti.derivationLieAlgebra.IsInnerCorrection`) make
each of the four restrictions equivariant, hence also their composite. On the other hand
`⁅D, E⁆` has the correction `β h = D (c h) - E (b h) + ⁅b h, c h⁆`
(`TauCeti.derivationLieAlgebra.IsInnerCorrection.lie`), which makes restriction along
`1 + (e * f) • ⁅D, E⁆` equivariant. This file shows that the two structures agree: the lineators of
the composite are multiplication by `1 - (e * f) • (a h)⁻¹ (β h)`.

If `⁅D, E⁆` is known only up to an inner derivation, `⁅D, E⁆ = F + ad w`, a correction of `F` is not
determined by `b`, `c` and `w`, but only up to a cocycle with central values. The comparison with
restriction along `1 + (e * f) • F` is equivariant for the correction `h ↦ β h - (a h w - w)`.

## Main definitions

* `TauCeti.derivationLieAlgebra.leftLinearMixedRestriction`: the equivariant structure on the mixed
  restriction given by inner corrections of `D` and `E`.

## Main results

All of them are in the namespace `TauCeti.derivationLieAlgebra`.

* `leftLinearMixedRestriction_μₗ` and `leftLinearMixedRestriction_δₗ`: the lineators are those of
  the composite of the four restrictions.
* `leftLinearMixedRestriction_μₗ_twistElem` and `leftLinearMixedRestriction_δₗ_twistElem`: the
  lineators are multiplication by `1 - (e * f) • (a h)⁻¹ (β h)` and `1 + (e * f) • (a h)⁻¹ (β h)`.
* `isLeftLinear_mixedRestrictionIso_hom`: the compositor from restriction along
  `1 + (e * f) • ⁅D, E⁆` to the mixed restriction is equivariant.
* `isLeftLinear_mixedRestrictionIsoOfLieEq_hom`: the same for `⁅D, E⁆ = F + ad w`.
* `isLeftLinear_mixedRestrictionInnerIso_hom`: changing `D` and `E` by inner derivations gives an
  isomorphic equivariant functor.

## References

* Edward Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103, Cambridge University Press, 2007, §1.3, for the twisting action, and for
  categories of modules which vary along derivations.
-/

public section

universe v u

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
  Functor.OplaxLeftLinear

namespace TauCeti.derivationLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H : Type*} [Monoid H] {K : Type*} [CommRing K] {B : Type u} [Ring B] [Algebra K B]
  {e f : K} (he : e * e = 0) (hf : f * f = 0) {a : H →* RingAut B}
  (ha : ∀ h (r : K), a h (algebraMap K B r) = algebraMap K B r)
  {D E : derivationLieAlgebra K B} {b c : H → B}
  (hb : IsInnerCorrection a D b) (hc : IsInnerCorrection a E c)

/-- **Mixed restrictions are equivariant.** For scalars `e` and `f` of square zero and inner
corrections `b` of `D` and `c` of `E`, the composite of the restrictions of scalars along
`X, Y, X⁻¹, Y⁻¹`, for `X = 1 + e • D` and `Y = 1 + f • E`, commutes coherently with the twists by
the automorphisms `a h`. The structure is the composite of those of the four restrictions. -/
@[instance_reducible]
noncomputable def leftLinearMixedRestriction :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (mixedRestriction.{v} he hf D E).LeftLinear (Discrete H) :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  letI := leftLinearRestrictScalarsFirstOrder.{v} he ha hb
  letI := leftLinearRestrictScalarsFirstOrder.{v} hf ha hc
  letI := leftLinearInverseRestrictScalarsFirstOrder.{v} he ha hb
  letI := leftLinearInverseRestrictScalarsFirstOrder.{v} hf ha hc
  inferInstanceAs ((_ ⋙ _ ⋙ _ ⋙ _ : ModuleCat.{v} B ⥤ ModuleCat.{v} B).LeftLinear (Discrete H))

/-- The lax lineators of the mixed restriction are those of the composite of the four restrictions
of scalars. -/
theorem leftLinearMixedRestriction_μₗ (d : Discrete H) (M : ModuleCat.{v} B) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    -- The two equivariant structures are introduced separately, since `mixedRestriction` unfolds to
    -- the composite and both would apply to either side.
    (letI := leftLinearMixedRestriction.{v} he hf ha hb hc;
      μₗ (mixedRestriction.{v} he hf D E) d M) =
      letI := leftLinearRestrictScalarsFirstOrder.{v} he ha hb
      letI := leftLinearRestrictScalarsFirstOrder.{v} hf ha hc
      letI := leftLinearInverseRestrictScalarsFirstOrder.{v} he ha hb
      letI := leftLinearInverseRestrictScalarsFirstOrder.{v} hf ha hc
      μₗ (ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv e he D).toRingHom ⋙
        ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv f hf E).toRingHom ⋙
        ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv e he D).symm.toRingHom ⋙
        ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv f hf E).symm.toRingHom) d M :=
  (rfl)

/-- The oplax lineators of the mixed restriction are those of the composite of the four restrictions
of scalars. -/
theorem leftLinearMixedRestriction_δₗ (d : Discrete H) (M : ModuleCat.{v} B) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    -- The two equivariant structures are introduced separately, as for the lax lineators.
    (letI := leftLinearMixedRestriction.{v} he hf ha hb hc;
      δₗ (mixedRestriction.{v} he hf D E) d M) =
      letI := leftLinearRestrictScalarsFirstOrder.{v} he ha hb
      letI := leftLinearRestrictScalarsFirstOrder.{v} hf ha hc
      letI := leftLinearInverseRestrictScalarsFirstOrder.{v} he ha hb
      letI := leftLinearInverseRestrictScalarsFirstOrder.{v} hf ha hc
      δₗ (ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv e he D).toRingHom ⋙
        ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv f hf E).toRingHom ⋙
        ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv e he D).symm.toRingHom ⋙
        ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv f hf E).symm.toRingHom) d M :=
  (rfl)

/-- The lax lineator `T_h F M ⟶ F T_h M` of the mixed restriction `F` multiplies the elements of `M`
by `1 - (e * f) • (a h)⁻¹ (β h)`, where `β h = D (c h) - E (b h) + ⁅b h, c h⁆` is the correction of
`⁅D, E⁆`. -/
@[simp↓]
theorem leftLinearMixedRestriction_μₗ_twistElem (d : Discrete H) (M : ModuleCat.{v} B) (x : M) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := leftLinearMixedRestriction.{v} he hf ha hb hc
    (μₗ (mixedRestriction.{v} he hf D E) d M).hom
        (a.twistElem d (X := (mixedRestriction he hf D E).obj M) x) =
      a.twistElem d ((1 - (e * f) • (a d.as).symm
        (D.val (c d.as) - E.val (b d.as) + ⁅b d.as, c d.as⁆)) • x) := by
  let := a.restrictScalarsMonoidalLeftAction.{v}
  let := leftLinearRestrictScalarsFirstOrder.{v} he ha hb
  let := leftLinearRestrictScalarsFirstOrder.{v} hf ha hc
  let := leftLinearInverseRestrictScalarsFirstOrder.{v} he ha hb
  let := leftLinearInverseRestrictScalarsFirstOrder.{v} hf ha hc
  have key : (a d.as).symm (D.val (c d.as) - E.val (b d.as) + ⁅b d.as, c d.as⁆) =
      D.val ((a d.as).symm (c d.as)) - E.val ((a d.as).symm (b d.as)) -
        ⁅(a d.as).symm (b d.as), (a d.as).symm (c d.as)⁆ := by
    rw [RingEquiv.symm_apply_eq]
    simp only [map_sub, hb.conj_apply, hc.conj_apply, RingEquiv.apply_symm_apply, Ring.lie_def,
      map_mul]
    abel
  let b' : B := (a d.as).symm (b d.as)
  let c' : B := (a d.as).symm (c d.as)
  let M₁ := (ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv e he D).toRingHom).obj M
  let M₂ := (ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv f hf E).toRingHom).obj M₁
  let M₃ := (ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv e he D).symm.toRingHom).obj M₂
  -- Restriction of scalars does not change the carrier: `show M₃ from x` is the element `x` of `M`,
  -- on which `B` acts as on the restriction `M₃`, and similarly for `x₂`, `x₁` and `hx`.
  let x₃ : M₃ := (1 + f • c') • (show M₃ from x)
  let x₂ : M₂ := (1 + e • b') • (show M₂ from x₃)
  let x₁ : M₁ := (1 - f • c') • (show M₁ from x₂)
  have h₄ := leftLinearInverseRestrictScalarsFirstOrder_μₗ_twistElem.{v} hf ha hc d M₃ x
  have h₃ := leftLinearInverseRestrictScalarsFirstOrder_μₗ_twistElem.{v} he ha hb d M₂ x₃
  have h₂ := leftLinearRestrictScalarsFirstOrder_μₗ_twistElem.{v} hf ha hc d M₁ x₂
  have h₁ := leftLinearRestrictScalarsFirstOrder_μₗ_twistElem.{v} he ha hb d M x₁
  have hx : (1 - e • b') • (show M from x₁) =
      (1 - (e * f) • (a d.as).symm
        (D.val (c d.as) - E.val (b d.as) + ⁅b d.as, c d.as⁆)) • x := by
    have := mixedRestriction_smul_smul_smul_smul he hf D E (-b') (-c') M x
    simp only [smul_neg, ← sub_eq_add_neg, sub_neg_eq_add] at this
    refine this.trans ?_
    rw [key]
    congr 1
    simp only [map_neg, neg_lie, lie_neg, neg_neg, smul_add, smul_sub, smul_neg]
    abel
  let m₁ := (μₗ (ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv e he D).toRingHom) d M).hom
  let m₂ := (μₗ (ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv f hf E).toRingHom) d M₁).hom
  let m₃ := (μₗ (ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv e he D).symm.toRingHom) d
    M₂).hom
  -- The lineator of a composite is by definition the composite of the lineators. Restriction of
  -- scalars does not change the map underlying a morphism, so the four of them act in turn.
  exact (congrArg (fun y ↦ m₁ (m₂ (m₃ y))) h₄).trans <| (congrArg (fun y ↦ m₁ (m₂ y)) h₃).trans <|
    (congrArg m₁ h₂).trans <| h₁.trans <| congrArg (a.twistElem d) hx

/-- The oplax lineator `F T_h M ⟶ T_h F M` of the mixed restriction `F` multiplies the elements of
`M` by `1 + (e * f) • (a h)⁻¹ (β h)`, where `β h = D (c h) - E (b h) + ⁅b h, c h⁆` is the correction
of `⁅D, E⁆`. -/
@[simp↓]
theorem leftLinearMixedRestriction_δₗ_twistElem (d : Discrete H) (M : ModuleCat.{v} B) (x : M) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := leftLinearMixedRestriction.{v} he hf ha hb hc
    (δₗ (mixedRestriction.{v} he hf D E) d M).hom (a.twistElem d x) =
      a.twistElem d (X := (mixedRestriction he hf D E).obj M)
        ((1 + (e * f) • (a d.as).symm
          (D.val (c d.as) - E.val (b d.as) + ⁅b d.as, c d.as⁆)) • x) := by
  let := a.restrictScalarsMonoidalLeftAction.{v}
  let := leftLinearMixedRestriction.{v} he hf ha hb hc
  have hef : e * f * (e * f) = 0 := by rw [mul_mul_mul_comm, he, zero_mul]
  let z : B := (a d.as).symm (D.val (c d.as) - E.val (b d.as) + ⁅b d.as, c d.as⁆)
  have hx : (1 - (e * f) • z) • (1 + (e * f) • z) • x = x := by
    rw [smul_smul, ← val_oneAddSmulUnit hef, ← val_inv_oneAddSmulUnit hef, Units.inv_mul, one_smul]
  have hμ := leftLinearMixedRestriction_μₗ_twistElem.{v} he hf ha hb hc d M
    ((1 + (e * f) • z) • x)
  -- Restriction of scalars does not change the carrier, so `hx`, for the action on `M`, is used for
  -- elements of `(mixedRestriction he hf D E).obj M`. The evaluation lemmas are applied as terms,
  -- since `rw` does not identify these carriers.
  exact (congrArg (δₗ (mixedRestriction.{v} he hf D E) d M).hom
    (hμ.trans (congrArg (a.twistElem d) hx))).symm.trans
      (ModuleCat.inv_hom_apply (Functor.LeftLinear.μₗIso (mixedRestriction.{v} he hf D E) d M) _)

/-- **The bracket compositor is equivariant.** The isomorphism between restriction along
`1 + (e * f) • ⁅D, E⁆`, with the correction `D (c h) - E (b h) + ⁅b h, c h⁆` of `⁅D, E⁆`, and the
mixed restriction, with the corrections `b` and `c`, commutes with the twists. -/
theorem isLeftLinear_mixedRestrictionIso_hom :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := leftLinearRestrictScalarsFirstOrder.{v} (e := e * f)
      (by rw [mul_mul_mul_comm, he, zero_mul]) ha (hb.lie hc)
    letI := leftLinearMixedRestriction.{v} he hf ha hb hc
    NatTrans.IsLeftLinear (mixedRestrictionIso.{v} he hf D E).hom (Discrete H) := by
  have hef : e * f * (e * f) = 0 := by rw [mul_mul_mul_comm, he, zero_mul]
  let := a.restrictScalarsMonoidalLeftAction.{v}
  let := leftLinearRestrictScalarsFirstOrder.{v} hef ha (hb.lie hc)
  let := leftLinearMixedRestriction.{v} he hf ha hb hc
  refine a.isLeftLinear_of_twistElem _ fun d M (x : M) ↦ ?_
  -- Restriction of scalars does not change the carrier, so the elements of both restrictions of `M`
  -- and of its twist are treated as elements of `M`. The evaluation lemmas are applied as terms,
  -- since `rw` does not identify these carriers.
  exact (congrArg ((mixedRestrictionIso.{v} he hf D E).hom.app (d ⊙ₗ M)).hom
      (leftLinearRestrictScalarsFirstOrder_μₗ_twistElem.{v} hef ha (hb.lie hc) d M x)).trans <|
    (mixedRestrictionIso_hom_app_apply he hf D E (d ⊙ₗ M) _).trans <| .symm <|
    (congrArg (fun y ↦ (μₗ (mixedRestriction.{v} he hf D E) d M).hom (a.twistElem d y))
      (mixedRestrictionIso_hom_app_apply he hf D E M x)).trans <|
    leftLinearMixedRestriction_μₗ_twistElem.{v} he hf ha hb hc d M x

/-- **Equivariance for a bracket known up to an inner derivation.** Let `⁅D, E⁆ = F + ad w`, and
let `β` be a correction of `F` such that `β h + (a h w - w)` is the correction
`D (c h) - E (b h) + ⁅b h, c h⁆` of `⁅D, E⁆`. Then the isomorphism between restriction along
`1 + (e * f) • F` and the mixed restriction commutes with the twists. -/
theorem isLeftLinear_mixedRestrictionIsoOfLieEq_hom {F : derivationLieAlgebra K B} {β : H → B}
    (hβ : IsInnerCorrection a F β) (w : B) (h : ⁅D, E⁆ = F + innerDerivation K w)
    (hw : ∀ g, D.val (c g) - E.val (b g) + ⁅b g, c g⁆ = β g + (a g w - w)) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := leftLinearRestrictScalarsFirstOrder.{v} (e := e * f)
      (by rw [mul_mul_mul_comm, he, zero_mul]) ha hβ
    letI := leftLinearMixedRestriction.{v} he hf ha hb hc
    NatTrans.IsLeftLinear (mixedRestrictionIsoOfLieEq.{v} he hf w h).hom (Discrete H) := by
  have hef : e * f * (e * f) = 0 := by rw [mul_mul_mul_comm, he, zero_mul]
  let := a.restrictScalarsMonoidalLeftAction.{v}
  let := leftLinearRestrictScalarsFirstOrder.{v} hef ha hβ
  let := leftLinearMixedRestriction.{v} he hf ha hb hc
  let := leftLinearRestrictScalarsFirstOrder.{v} hef ha (hb.lie hc)
  have := isLeftLinear_firstOrderRestrictionInnerIso_hom.{v} hef ha hβ (hb.lie hc) w h hw
  have := isLeftLinear_mixedRestrictionIso_hom.{v} he hf ha hb hc
  rw [mixedRestrictionIsoOfLieEq_def, Iso.trans_hom]
  exact .comp _ _

/-- **Changing both derivations by inner derivations.** Replacing `D` and `E` by `D + ad u` and
`E + ad w`, and the corrections `b h` and `c h` by `b h + (a h u - u)` and `c h + (a h w - w)`,
gives an isomorphic equivariant functor: the comparison
`TauCeti.derivationLieAlgebra.mixedRestrictionInnerIso` is equivariant. -/
theorem isLeftLinear_mixedRestrictionInnerIso_hom {D' E' : derivationLieAlgebra K B}
    {b' c' : H → B} (hb' : IsInnerCorrection a D' b') (hc' : IsInnerCorrection a E' c') (u w : B)
    (hD : D' = D + innerDerivation K u) (hE : E' = E + innerDerivation K w)
    (hu : ∀ h, b' h = b h + (a h u - u)) (hw : ∀ h, c' h = c h + (a h w - w)) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := leftLinearMixedRestriction.{v} he hf ha hb hc
    letI := leftLinearMixedRestriction.{v} he hf ha hb' hc'
    NatTrans.IsLeftLinear (mixedRestrictionInnerIso.{v} he hf u w hD hE).hom (Discrete H) := by
  let := a.restrictScalarsMonoidalLeftAction.{v}
  let := leftLinearMixedRestriction.{v} he hf ha hb hc
  let := leftLinearMixedRestriction.{v} he hf ha hb' hc'
  have hef : e * f * (e * f) = 0 := by rw [mul_mul_mul_comm, he, zero_mul]
  let := leftLinearRestrictScalarsFirstOrder.{v} hef ha (hb.lie hc)
  let := leftLinearRestrictScalarsFirstOrder.{v} hef ha (hb'.lie hc')
  let z := D.val w - E.val u + ⁅u, w⁆
  have key (h : H) : D'.val (c' h) - E'.val (b' h) + ⁅b' h, c' h⁆ =
      D.val (c h) - E.val (b h) + ⁅b h, c h⁆ + (a h z - z) := by
    simp only [z, hD, hE, hu, hw, AddMemClass.coe_add, LinearMap.add_apply, coe_innerDerivation,
      LieAlgebra.ad_apply, map_add, map_sub, Ring.lie_def, map_mul, hb.conj_apply, hc.conj_apply]
    noncomm_ring
  have := isLeftLinear_firstOrderRestrictionInnerIso_hom.{v} hef ha (hb.lie hc) (hb'.lie hc') z
    (by rw [hD, hE, add_innerDerivation_lie_add_innerDerivation]) key
  have := isLeftLinear_mixedRestrictionIso_hom.{v} he hf ha hb hc
  have := isLeftLinear_mixedRestrictionIso_hom.{v} he hf ha hb' hc'
  rw [(Iso.eq_inv_comp _).2 (congrArg Iso.hom
    (mixedRestrictionIso_trans_mixedRestrictionInnerIso.{v} he hf u w hD hE)), Iso.trans_hom]
  exact .comp _ _

end TauCeti.derivationLieAlgebra

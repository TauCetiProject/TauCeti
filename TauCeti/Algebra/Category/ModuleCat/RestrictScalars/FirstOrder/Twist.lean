/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars.FirstOrder.Basic
public import TauCeti.Algebra.Category.ModuleCat.Twist
public import TauCeti.Algebra.Lie.Derivation.InnerCorrection

/-!
# Equivariance of first-order restrictions

Let `D` be a derivation of an algebra `B` over a commutative ring `K`, and let `e : K` have square
zero. Restriction of scalars along the automorphism `1 + e • D` is a functor `F_D` on `B`-modules.
Let a monoid `H` act on `B` by automorphisms `a h` which fix the scalars, and let `T_h` be the
twist by `h`, that is, restriction of scalars along `(a h)⁻¹`.

If `D` does not commute with the action, `F_D` does not commute with the twists on the nose. Suppose
that `b` is an inner correction of `D` (`TauCeti.derivationLieAlgebra.IsInnerCorrection`):
`a h ∘ D ∘ (a h)⁻¹ = D + ad (b h)` and `b (g * h) = b g + a g (b h)`. Then multiplication by
`1 - e • (a h)⁻¹ (b h)` is an isomorphism `T_h F_D M ≅ F_D T_h M`, and these isomorphisms make `F_D`
an `H`-equivariant functor. In the same way multiplication by `1 + e • (a h)⁻¹ (b h)` makes
restriction along the inverse `(1 + e • D)⁻¹ = 1 - e • D` equivariant. The structures depend
on `b`, and not only on the derivations `ad (b h)`.

## Main definitions

* `TauCeti.derivationLieAlgebra.leftLinearRestrictScalarsFirstOrder`: the equivariant structure on
  restriction of scalars along `1 + e • D` given by an inner correction of `D`.
* `TauCeti.derivationLieAlgebra.leftLinearInverseRestrictScalarsFirstOrder`: the same for
  restriction of scalars along `(1 + e • D)⁻¹`.

## Main results

* `leftLinearRestrictScalarsFirstOrder_μₗ_twistElem` and
  `leftLinearRestrictScalarsFirstOrder_δₗ_twistElem`, in the namespace
  `TauCeti.derivationLieAlgebra`: the lineators are multiplication by `1 - e • (a h)⁻¹ (b h)` and
  by `1 + e • (a h)⁻¹ (b h)`.
* `leftLinearInverseRestrictScalarsFirstOrder_μₗ_twistElem` and
  `leftLinearInverseRestrictScalarsFirstOrder_δₗ_twistElem`, in the same namespace: for the inverse
  the two factors are exchanged.
* `TauCeti.derivationLieAlgebra.isLeftLinear_firstOrderRestrictionInnerIso_hom`: replacing `D` by
  `D + ad c` and `b h` by `b h + (a h c - c)` gives an isomorphic equivariant functor.
* `TauCeti.derivationLieAlgebra.isLeftLinear_firstOrderInverseRestrictionInnerIso_hom`: the same
  for restriction of scalars along `(1 + e • D)⁻¹`.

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

variable {H : Type*} [Monoid H] {K : Type*} [CommRing K] {B : Type u} [Ring B] [Algebra K B]
  {e : K} (he : e * e = 0) {a : H →* RingAut B}
  (ha : ∀ h (r : K), a h (algebraMap K B r) = algebraMap K B r)
  {D : derivationLieAlgebra K B} {b : H → B} (hb : IsInnerCorrection a D b)

include ha hb in
/-- The automorphism `1 + e • D` commutes with `a h` up to conjugation by `1 - e • b h`. -/
private lemma oneAddSmulUnit_mul_apply (h : H) (x : B) :
    ↑(oneAddSmulUnit he (-b h)) * a h ((firstOrderAlgEquiv e he D).toRingHom x) =
      (firstOrderAlgEquiv e he D).toRingHom (a h x) * ↑(oneAddSmulUnit he (-b h)) := by
  have hx : a h (firstOrderAlgEquiv e he D x) =
      firstOrderAlgEquiv e he (D + innerDerivation K (b h)) (a h x) := by
    simp [map_smul_of_commutes (a h) (map_mul (a h)) (ha h), hb.conj_apply]
  rw [RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, hx, val_oneAddSmulUnit]
  exact firstOrderAlgEquiv_intertwine he (-b h) (by simp) (a h x)

include ha hb in
/-- The units `1 - e • b h` form a cocycle, since the elements `b h` do. -/
private lemma val_oneAddSmulUnit_mul (g h : H) :
    (oneAddSmulUnit he (-b (g * h)) : B) =
      oneAddSmulUnit he (-b g) * a g (oneAddSmulUnit he (-b h)) := by
  rw [map_val_oneAddSmulUnit he _ (ha g), map_neg, ← Units.val_mul,
    oneAddSmulUnit_mul_oneAddSmulUnit, hb.apply_mul, neg_add_rev]

/-- **First-order restrictions are equivariant.** For a scalar `e` of square zero and an inner
correction `b` of `D`, restriction of scalars along `1 + e • D` commutes coherently with the twists
by the automorphisms `a h`. -/
@[instance_reducible]
noncomputable def leftLinearRestrictScalarsFirstOrder :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv e he D).toRingHom).LeftLinear (Discrete H) :=
  (firstOrderAlgEquiv e he D).toRingHom.leftLinearRestrictScalarsOfUnits
    (oneAddSmulUnit_mul_apply he ha hb) (val_oneAddSmulUnit_mul he ha hb)

/-- **Inverse first-order restrictions are equivariant.** For a scalar `e` of square zero and an
inner correction `b` of `D`, restriction of scalars along `(1 + e • D)⁻¹ = 1 - e • D` commutes
coherently with the twists by the automorphisms `a h`. -/
@[instance_reducible]
noncomputable def leftLinearInverseRestrictScalarsFirstOrder :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv e he D).symm.toRingHom).LeftLinear
      (Discrete H) :=
  have hneg : (firstOrderAlgEquiv e he (-D)).toRingHom =
      (firstOrderAlgEquiv e he D).symm.toRingHom := by
    rw [firstOrderAlgEquiv_neg, AlgEquiv.aut_inv]
  (firstOrderAlgEquiv e he D).symm.toRingHom.leftLinearRestrictScalarsOfUnits
    (u := fun h ↦ oneAddSmulUnit he (b h))
    (fun h x ↦ by
      simpa only [hneg, Pi.neg_apply, neg_neg] using oneAddSmulUnit_mul_apply he ha hb.neg h x)
    (fun g h ↦ by
      simpa only [Pi.neg_apply, neg_neg] using val_oneAddSmulUnit_mul he ha hb.neg g h)

/-- The lax lineator `T_h F_D M ⟶ F_D T_h M` multiplies the elements of `M` by
`1 - e • (a h)⁻¹ (b h)`. -/
@[simp↓]
theorem leftLinearRestrictScalarsFirstOrder_μₗ_twistElem (c : Discrete H) (M : ModuleCat.{v} B)
    (x : M) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := leftLinearRestrictScalarsFirstOrder.{v} he ha hb
    (μₗ (ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv e he D).toRingHom) c M).hom
        (a.twistElem c (X := (ModuleCat.restrictScalars _).obj M) x) =
      a.twistElem c ((1 - e • (a c.as).symm (b c.as)) • x) := by
  let := a.restrictScalarsMonoidalLeftAction.{v}
  rw [leftLinearRestrictScalarsFirstOrder, RingHom.leftLinearRestrictScalarsOfUnits_μₗ]
  refine (RingHom.restrictScalarsTwistIso_hom_app_twistElem _
    (oneAddSmulUnit_mul_apply he ha hb c.as) M x).trans ?_
  rw [map_val_oneAddSmulUnit he _ fun r ↦ (RingEquiv.symm_apply_eq _).2 (ha c.as r).symm,
    val_oneAddSmulUnit, map_neg, smul_neg, ← sub_eq_add_neg]

/-- The lax lineator `T_h F M ⟶ F T_h M`, for the restriction of scalars `F` along `1 - e • D`,
multiplies the elements of `M` by `1 + e • (a h)⁻¹ (b h)`. -/
@[simp↓]
theorem leftLinearInverseRestrictScalarsFirstOrder_μₗ_twistElem (c : Discrete H)
    (M : ModuleCat.{v} B) (x : M) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := leftLinearInverseRestrictScalarsFirstOrder.{v} he ha hb
    (μₗ (ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv e he D).symm.toRingHom) c M).hom
        (a.twistElem c (X := (ModuleCat.restrictScalars _).obj M) x) =
      a.twistElem c ((1 + e • (a c.as).symm (b c.as)) • x) := by
  let := a.restrictScalarsMonoidalLeftAction.{v}
  rw [leftLinearInverseRestrictScalarsFirstOrder, RingHom.leftLinearRestrictScalarsOfUnits_μₗ]
  refine (RingHom.restrictScalarsTwistIso_hom_app_twistElem _ _ M x).trans ?_
  rw [map_val_oneAddSmulUnit he _ fun r ↦ (RingEquiv.symm_apply_eq _).2 (ha c.as r).symm,
    val_oneAddSmulUnit]

/-- The oplax lineator `F T_h M ⟶ T_h F M`, for the restriction of scalars `F` along `1 - e • D`,
multiplies the elements of `M` by `1 - e • (a h)⁻¹ (b h)`. -/
@[simp↓]
theorem leftLinearInverseRestrictScalarsFirstOrder_δₗ_twistElem (c : Discrete H)
    (M : ModuleCat.{v} B) (x : M) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := leftLinearInverseRestrictScalarsFirstOrder.{v} he ha hb
    (δₗ (ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv e he D).symm.toRingHom) c M).hom
        (a.twistElem c x) =
      a.twistElem c (X := (ModuleCat.restrictScalars _).obj M)
        ((1 - e • (a c.as).symm (b c.as)) • x) := by
  let := a.restrictScalarsMonoidalLeftAction.{v}
  rw [leftLinearInverseRestrictScalarsFirstOrder, RingHom.leftLinearRestrictScalarsOfUnits_δₗ]
  refine (RingHom.restrictScalarsTwistIso_inv_app_twistElem _ _ M x).trans ?_
  rw [← oneAddSmulUnit_neg,
    map_val_oneAddSmulUnit he _ fun r ↦ (RingEquiv.symm_apply_eq _).2 (ha c.as r).symm,
    val_oneAddSmulUnit, map_neg, smul_neg, ← sub_eq_add_neg]

/-- The oplax lineator `F_D T_h M ⟶ T_h F_D M` multiplies the elements of `M` by
`1 + e • (a h)⁻¹ (b h)`. -/
@[simp↓]
theorem leftLinearRestrictScalarsFirstOrder_δₗ_twistElem (c : Discrete H) (M : ModuleCat.{v} B)
    (x : M) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := leftLinearRestrictScalarsFirstOrder.{v} he ha hb
    (δₗ (ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv e he D).toRingHom) c M).hom
        (a.twistElem c x) =
      a.twistElem c (X := (ModuleCat.restrictScalars _).obj M)
        ((1 + e • (a c.as).symm (b c.as)) • x) := by
  let := a.restrictScalarsMonoidalLeftAction.{v}
  rw [leftLinearRestrictScalarsFirstOrder, RingHom.leftLinearRestrictScalarsOfUnits_δₗ]
  refine (RingHom.restrictScalarsTwistIso_inv_app_twistElem _
    (oneAddSmulUnit_mul_apply he ha hb c.as) M x).trans ?_
  rw [← oneAddSmulUnit_neg, neg_neg,
    map_val_oneAddSmulUnit he _ fun r ↦ (RingEquiv.symm_apply_eq _).2 (ha c.as r).symm,
    val_oneAddSmulUnit]

include ha in
/-- If `a h z + y' = y + z`, then `1 + e • z` intertwines the units `1 + e • y` and `1 + e • y'`, up
to the action of `a h`. -/
private lemma val_oneAddSmulUnit_mul_apply {h : H} {y y' z : B} (hy : a h z + y' = y + z) :
    (oneAddSmulUnit he y' : B) * a h (oneAddSmulUnit he z) =
      oneAddSmulUnit he z * oneAddSmulUnit he y := by
  rw [map_val_oneAddSmulUnit he _ (ha h), ← Units.val_mul, ← Units.val_mul,
    oneAddSmulUnit_mul_oneAddSmulUnit, oneAddSmulUnit_mul_oneAddSmulUnit, hy]

variable {E : derivationLieAlgebra K B} {b' : H → B} (hb' : IsInnerCorrection a E b') (c : B)
  (hE : E = D + innerDerivation K c) (hc : ∀ h, b' h = b h + (a h c - c))

include hc

/-- **Changing the derivation by an inner derivation.** Replacing `D` by `D + ad c`, and the
correction `b h` by `b h + (a h c - c)`, gives an isomorphic equivariant functor: the comparison
`TauCeti.derivationLieAlgebra.firstOrderRestrictionInnerIso` for `c` is equivariant. -/
theorem isLeftLinear_firstOrderRestrictionInnerIso_hom :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := leftLinearRestrictScalarsFirstOrder.{v} he ha hb
    letI := leftLinearRestrictScalarsFirstOrder.{v} he ha hb'
    NatTrans.IsLeftLinear (firstOrderRestrictionInnerIso.{v} he c hE).hom (Discrete H) := by
  rw [firstOrderRestrictionInnerIso_eq_restrictScalarsIsoOfUnit]
  -- Both equivariant structures are by definition those of `leftLinearRestrictScalarsOfUnits`, for
  -- the units `1 - e • b h` and `1 - e • b' h`.
  exact RingHom.isLeftLinear_restrictScalarsIsoOfUnit_hom _ (oneAddSmulUnit_mul_apply he ha hb)
    (val_oneAddSmulUnit_mul he ha hb) (oneAddSmulUnit_mul_apply he ha hb')
    (val_oneAddSmulUnit_mul he ha hb') _ _
    fun h ↦ val_oneAddSmulUnit_mul_apply he ha (by rw [hc]; abel)

/-- **Changing the derivation by an inner derivation, for inverse flows.** Replacing `D` by
`D + ad c`, and the correction `b h` by `b h + (a h c - c)`, gives an isomorphic equivariant functor
also for restriction along `(1 + e • D)⁻¹`: the comparison
`TauCeti.derivationLieAlgebra.firstOrderInverseRestrictionInnerIso` for `c` is equivariant. -/
theorem isLeftLinear_firstOrderInverseRestrictionInnerIso_hom :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := leftLinearInverseRestrictScalarsFirstOrder.{v} he ha hb
    letI := leftLinearInverseRestrictScalarsFirstOrder.{v} he ha hb'
    NatTrans.IsLeftLinear (firstOrderInverseRestrictionInnerIso.{v} he c hE).hom
      (Discrete H) := by
  rw [firstOrderInverseRestrictionInnerIso_eq_restrictScalarsIsoOfUnit]
  -- Both equivariant structures are by definition those of `leftLinearRestrictScalarsOfUnits`, for
  -- the units `1 + e • b h` and `1 + e • b' h`.
  exact RingHom.isLeftLinear_restrictScalarsIsoOfUnit_hom _ _ _ _ _ _ _
    fun h ↦ val_oneAddSmulUnit_mul_apply he ha (by rw [hc, map_neg]; abel)

end TauCeti.derivationLieAlgebra

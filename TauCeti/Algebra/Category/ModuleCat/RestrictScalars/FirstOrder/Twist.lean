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
an `H`-equivariant functor. The structure depends on `b`, and not only on the derivations
`ad (b h)`.

## Main definitions

* `TauCeti.derivationLieAlgebra.leftLinearRestrictScalarsFirstOrder`: the equivariant structure on
  restriction of scalars along `1 + e • D` given by an inner correction of `D`.

## Main results

* `leftLinearRestrictScalarsFirstOrder_μₗ_twistElem` and
  `leftLinearRestrictScalarsFirstOrder_δₗ_twistElem`, in the namespace
  `TauCeti.derivationLieAlgebra`: the lineators are multiplication by `1 - e • (a h)⁻¹ (b h)` and
  by `1 + e • (a h)⁻¹ (b h)`.
* `TauCeti.derivationLieAlgebra.isLeftLinear_firstOrderRestrictionInnerIso_hom`: replacing `D` by
  `D + ad c` and `b h` by `b h + (a h c - c)` gives an isomorphic equivariant functor.
* `isLeftLinear_restrictScalarsId'_firstOrderAlgEquiv_hom` and
  `isLeftLinear_restrictScalarsComp'_firstOrderAlgEquiv_hom`, in the namespace
  `TauCeti.derivationLieAlgebra`: the comparisons for the zero derivation and for a sum of
  derivations are equivariant, if the corrections are zero and add up.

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

section Coherence

variable {E F : derivationLieAlgebra K B} {b' b'' : H → B}

/-- **Changing the derivation by an inner derivation.** Replacing `D` by `E = D + ad c`, and the
correction `b h` by `b' h = b h + (a h c - c)`, gives an isomorphic equivariant functor: the
comparison `TauCeti.derivationLieAlgebra.firstOrderRestrictionInnerIso` for `c` is equivariant. -/
theorem isLeftLinear_firstOrderRestrictionInnerIso_hom (hb' : IsInnerCorrection a E b') (c : B)
    (hE : E = D + innerDerivation K c) (hbb' : ∀ h, b' h = b h + (a h c - c)) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := leftLinearRestrictScalarsFirstOrder.{v} he ha hb
    letI := leftLinearRestrictScalarsFirstOrder.{v} he ha hb'
    NatTrans.IsLeftLinear (firstOrderRestrictionInnerIso.{v} he c hE).hom (Discrete H) := by
  have hw (h : H) : (oneAddSmulUnit he (-b' h) : B) * a h (oneAddSmulUnit he c) =
      oneAddSmulUnit he c * oneAddSmulUnit he (-b h) := by
    rw [map_val_oneAddSmulUnit he _ (ha h), ← Units.val_mul, ← Units.val_mul,
      oneAddSmulUnit_mul_oneAddSmulUnit, oneAddSmulUnit_mul_oneAddSmulUnit, hbb']
    congr 2
    abel
  rw [firstOrderRestrictionInnerIso_eq_restrictScalarsIsoOfUnit]
  -- Both equivariant structures are by definition those of `leftLinearRestrictScalarsOfUnits`, for
  -- the units `1 - e • b h` and `1 - e • b' h`.
  exact RingHom.isLeftLinear_restrictScalarsIsoOfUnit_hom _ (oneAddSmulUnit_mul_apply he ha hb)
    (val_oneAddSmulUnit_mul he ha hb) (oneAddSmulUnit_mul_apply he ha hb')
    (val_oneAddSmulUnit_mul he ha hb') _ _ hw

/-- **The unit comparison is equivariant.** For the zero correction, the comparison of restriction
of scalars along `1 + e • D`, when this is the identity of `B`, with the identity functor is
equivariant. -/
theorem isLeftLinear_restrictScalarsId'_firstOrderAlgEquiv_hom (hb₀ : ∀ h, b h = 0)
    (hD : (firstOrderAlgEquiv e he D).toRingHom = RingHom.id B) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := leftLinearRestrictScalarsFirstOrder.{v} he ha hb
    NatTrans.IsLeftLinear (ModuleCat.restrictScalarsId'.{v} _ hD).hom (Discrete H) :=
  -- The equivariant structure is by definition that of `leftLinearRestrictScalarsOfUnits`.
  RingHom.isLeftLinear_restrictScalarsId'_hom hD (oneAddSmulUnit_mul_apply he ha hb)
    (val_oneAddSmulUnit_mul he ha hb) fun h ↦ by rw [hb₀, neg_zero, oneAddSmulUnit_zero]

/-- **The composition comparison is equivariant.** Restriction of scalars along
`1 + e • F = (1 + e • D) ∘ (1 + e • E)`, for instance for `F = D + E`, with the correction
`b h + b' h`, is restriction along `1 + e • D` with the correction `b` followed by restriction along
`1 + e • E` with the correction `b'`. -/
theorem isLeftLinear_restrictScalarsComp'_firstOrderAlgEquiv_hom (hb' : IsInnerCorrection a E b')
    (hb'' : IsInnerCorrection a F b'') (hadd : ∀ h, b'' h = b h + b' h)
    (hF : (firstOrderAlgEquiv e he F).toRingHom =
      (firstOrderAlgEquiv e he D).toRingHom.comp (firstOrderAlgEquiv e he E).toRingHom) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := leftLinearRestrictScalarsFirstOrder.{v} he ha hb
    letI := leftLinearRestrictScalarsFirstOrder.{v} he ha hb'
    letI := leftLinearRestrictScalarsFirstOrder.{v} he ha hb''
    NatTrans.IsLeftLinear (ModuleCat.restrictScalarsComp'.{v} _ _ _ hF).hom (Discrete H) := by
  have hw (h : H) : (oneAddSmulUnit he (-b'' h) : B) =
      (firstOrderAlgEquiv e he D).toRingHom (oneAddSmulUnit he (-b' h)) *
        oneAddSmulUnit he (-b h) := by
    have hD : (firstOrderAlgEquiv e he D).toRingHom (oneAddSmulUnit he (-b' h) : B) =
        oneAddSmulUnit he (-b' h) := by
      rw [RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, val_oneAddSmulUnit, map_add, map_one,
        firstOrderAlgEquiv_apply_smul]
    rw [hD, ← Units.val_mul, oneAddSmulUnit_mul_oneAddSmulUnit, hadd, neg_add, add_comm]
  -- The equivariant structures are by definition those of `leftLinearRestrictScalarsOfUnits`.
  exact RingHom.isLeftLinear_restrictScalarsComp'_hom hF
    (oneAddSmulUnit_mul_apply he ha hb') (val_oneAddSmulUnit_mul he ha hb')
    (oneAddSmulUnit_mul_apply he ha hb) (val_oneAddSmulUnit_mul he ha hb)
    (oneAddSmulUnit_mul_apply he ha hb'') (val_oneAddSmulUnit_mul he ha hb'') hw

end Coherence

end TauCeti.derivationLieAlgebra

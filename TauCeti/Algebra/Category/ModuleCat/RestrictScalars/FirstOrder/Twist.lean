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

include ha in
/-- Automorphisms which fix the scalars are linear. -/
private lemma ringAut_apply_smul (h : H) (r : K) (x : B) : a h (r • x) = r • a h x := by
  rw [Algebra.smul_def, map_mul, ha, ← Algebra.smul_def]

include ha in
/-- The inverses of automorphisms which fix the scalars are linear. -/
private lemma ringAut_symm_apply_smul (h : H) (r : K) (x : B) :
    (a h).symm (r • x) = r • (a h).symm x := by
  rw [RingEquiv.symm_apply_eq, ringAut_apply_smul ha, RingEquiv.apply_symm_apply]

include ha hb in
/-- The automorphism `1 + e • D` commutes with `a h` up to conjugation by `1 - e • b h`. -/
private lemma oneAddSmulUnit_mul_apply (h : H) (x : B) :
    ↑(oneAddSmulUnit he (-b h)) * a h ((firstOrderAlgEquiv e he D).toRingHom x) =
      (firstOrderAlgEquiv e he D).toRingHom (a h x) * ↑(oneAddSmulUnit he (-b h)) := by
  -- The underlying ring homomorphism evaluates by the algebra equivalence.
  change _ * a h (firstOrderAlgEquiv e he D x) = firstOrderAlgEquiv e he D (a h x) * _
  simp only [val_oneAddSmulUnit, firstOrderAlgEquiv_apply, map_add, ringAut_apply_smul ha,
    hb.conj_apply, Ring.lie_def, add_mul, mul_add, one_mul, mul_one, mul_sub, smul_neg, neg_mul,
    mul_neg, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, he, zero_smul]
  abel

include ha hb in
/-- The units `1 - e • b h` form a cocycle, since the elements `b h` do. -/
private lemma val_oneAddSmulUnit_mul (g h : H) :
    (oneAddSmulUnit he (-b (g * h)) : B) =
      oneAddSmulUnit he (-b g) * a g (oneAddSmulUnit he (-b h)) := by
  have hg : a g (oneAddSmulUnit he (-b h) : B) = oneAddSmulUnit he (-a g (b h)) := by
    simp [ringAut_apply_smul ha]
  rw [hg, ← Units.val_mul, oneAddSmulUnit_mul_oneAddSmulUnit, hb.apply_mul, neg_add_rev]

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
  rw [val_oneAddSmulUnit, smul_neg,
    ← sub_eq_add_neg, map_sub, map_one, ringAut_symm_apply_smul ha]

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
  rw [val_inv_oneAddSmulUnit, smul_neg,
    sub_neg_eq_add, map_add, map_one, ringAut_symm_apply_smul ha]

/-- **Changing the derivation by an inner derivation.** Replacing `D` by `D + ad c`, and the
correction `b h` by `b h + (a h c - c)`, gives an isomorphic equivariant functor: the comparison
`TauCeti.derivationLieAlgebra.firstOrderRestrictionInnerIso` for `c` is equivariant. -/
theorem isLeftLinear_firstOrderRestrictionInnerIso_hom (c : B) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := leftLinearRestrictScalarsFirstOrder.{v} he ha hb
    letI := leftLinearRestrictScalarsFirstOrder.{v} he ha (hb.add_innerDerivation c)
    NatTrans.IsLeftLinear (firstOrderRestrictionInnerIso.{v} he c
      (D := D) (E := D + innerDerivation K c) rfl).hom (Discrete H) := by
  have hw (h : H) : (oneAddSmulUnit he (-(b h + (a h c - c))) : B) * a h (oneAddSmulUnit he c) =
      oneAddSmulUnit he c * oneAddSmulUnit he (-b h) := by
    have hc : a h (oneAddSmulUnit he c : B) = oneAddSmulUnit he (a h c) := by
      simp [ringAut_apply_smul ha]
    rw [hc, ← Units.val_mul, ← Units.val_mul, oneAddSmulUnit_mul_oneAddSmulUnit,
      oneAddSmulUnit_mul_oneAddSmulUnit]
    congr 2
    abel
  rw [firstOrderRestrictionInnerIso_eq_restrictScalarsIsoOfUnit]
  exact RingHom.isLeftLinear_restrictScalarsIsoOfUnit_hom _ _ _ _ _ _ _ hw

end TauCeti.derivationLieAlgebra

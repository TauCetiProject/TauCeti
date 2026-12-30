/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Twist

/-!
# Twists by inner automorphisms

Let a monoid `H` act on a ring `A` by automorphisms `a h`, and let `T_h` be the twist of
`A`-modules by `h`, that is, restriction of scalars along `(a h)⁻¹`. If `a h` is conjugation by a
unit `u` of `A`, that is, `a h x * u = u * x` for all `x`, then `x ↦ u • x` is an isomorphism
`T_h M ≅ M`, natural in the `A`-module `M`. The isomorphism depends on `u`, and not only on the
automorphism `a h`: units which differ by a central unit give different isomorphisms.

These isomorphisms are compatible with the unit and the product of `H`: if `u` and `u'` are units
for `g` and `h`, the isomorphism for `g * h` and `u * u'` is the composite
`T_(g * h) M ≅ T_g T_h M ≅ T_g M ≅ M`.

## Main definitions

* `MonoidHom.twistIsoOfUnit`: the natural isomorphism from a twist by an inner automorphism to the
  identity functor.

## Main results

* `MonoidHom.twistIsoOfUnit_one`: the isomorphism for the unit `1` at the identity of `H` is the
  unitor of the twisting action.
* `MonoidHom.twistIsoOfUnit_mul_hom_app`: the isomorphism for a product.
-/

public section

universe v u

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace MonoidHom

variable {H : Type*} [Monoid H] {A : Type u} [Ring A] (a : H →* RingAut A)

/-- **The twist by an inner automorphism is isomorphic to the identity.** If `a c.as` is conjugation
by the unit `u`, multiplication by `u` is an isomorphism from the twist of a module by `c` to the
module, natural in the module. -/
noncomputable def twistIsoOfUnit (c : Discrete H) (u : Aˣ) (hu : ∀ x, a c.as x * u = u * x) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    actionLeft (ModuleCat.{v} A) c ≅ 𝟭 (ModuleCat.{v} A) :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  NatIso.ofComponents
    (fun M ↦ a.twistIso c (DistribMulAction.toAddEquiv M u) fun t x ↦ by
      simp only [DistribMulAction.toAddEquiv_apply, Units.smul_def, ← mul_smul, hu])
    fun {M N} f ↦ by
      refine ModuleCat.hom_ext <| LinearMap.ext fun (x : M) ↦ ?_
      -- Evaluate both composites at `x`.
      refine (congrArg (a.twistIso c (DistribMulAction.toAddEquiv N u) _).hom.hom <|
        a.actionHomRight_hom_twistElem c f x).trans <|
        (a.twistIso_hom_twistElem c _ _ _).trans <| .trans ?_ <|
        .symm <| congrArg f.hom <| a.twistIso_hom_twistElem c _ _ x
      simp only [DistribMulAction.toAddEquiv_apply, Units.smul_def, map_smul]

variable {a}

/-- The isomorphism `T_h M ≅ M` multiplies the elements of `M` by `u`. -/
@[simp↓]
lemma twistIsoOfUnit_hom_app_twistElem {c : Discrete H} {u : Aˣ}
    (hu : ∀ x, a c.as x * u = u * x) (M : ModuleCat.{v} A) (x : M) :
    ((a.twistIsoOfUnit c u hu).hom.app M).hom (a.twistElem c x) = (u : A) • x :=
  a.twistIso_hom_twistElem c (DistribMulAction.toAddEquiv M u) _ x

/-- The inverse isomorphism `M ≅ T_h M` multiplies the elements of `M` by `u⁻¹`. -/
@[simp↓]
lemma twistIsoOfUnit_inv_app_apply {c : Discrete H} {u : Aˣ}
    (hu : ∀ x, a c.as x * u = u * x) (M : ModuleCat.{v} A) (x : M) :
    ((a.twistIsoOfUnit c u hu).inv.app M).hom x = a.twistElem c ((↑u⁻¹ : A) • x) :=
  a.twistIso_inv_apply c (DistribMulAction.toAddEquiv M u) _ x

variable (a) in
/-- At the identity of `H`, the unit `1` gives the unitor of the twisting action. -/
@[simp]
lemma twistIsoOfUnit_one :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    a.twistIsoOfUnit (𝟙_ (Discrete H)) 1 (by simp) =
      actionUnitNatIso (Discrete H) (ModuleCat.{v} A) := by
  let := a.restrictScalarsMonoidalLeftAction.{v}
  refine Iso.ext <| NatTrans.ext <| funext fun M ↦ ModuleCat.hom_ext <|
    LinearMap.ext fun (x : M) ↦ ?_
  exact (twistIsoOfUnit_hom_app_twistElem _ M x).trans <| (one_smul A x).trans <|
    (a.actionUnitIso_hom_twistElem x).symm

/-- **The product law.** If `a g` and `a h` are conjugation by `u` and `u'`, the isomorphism
`T_(g * h) M ≅ M` for the unit `u * u'` is the composite `T_(g * h) M ≅ T_g T_h M ≅ T_g M ≅ M`. -/
lemma twistIsoOfUnit_mul_hom_app {c c' : Discrete H} {u u' : Aˣ}
    (hu : ∀ x, a c.as x * u = u * x) (hu' : ∀ x, a c'.as x * u' = u' * x) (M : ModuleCat.{v} A) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (a.twistIsoOfUnit (c ⊗ c') (u * u') fun x ↦ by
        rw [Discrete.monoidal_tensorObj_as, map_mul, RingAut.mul_apply, Units.val_mul, ← mul_assoc,
          hu, mul_assoc, hu', mul_assoc]).hom.app M =
      (αₗ c c' M).hom ≫ c ⊴ₗ (a.twistIsoOfUnit c' u' hu').hom.app M ≫
        (a.twistIsoOfUnit c u hu).hom.app M := by
  let := a.restrictScalarsMonoidalLeftAction.{v}
  refine ModuleCat.hom_ext <| LinearMap.ext fun (x : M) ↦ ?_
  -- Evaluate both composites at `x`.
  refine (twistIsoOfUnit_hom_app_twistElem _ M x).trans <| (mul_smul (u : A) (u' : A) x).trans <|
    .symm <| (congrArg (c ⊴ₗ (a.twistIsoOfUnit c' u' hu').hom.app M ≫
      (a.twistIsoOfUnit c u hu).hom.app M).hom (a.actionAssocIso_hom_twistElem c c' x)).trans <|
    (congrArg ((a.twistIsoOfUnit c u hu).hom.app M).hom <|
      (a.actionHomRight_hom_twistElem c ((a.twistIsoOfUnit c' u' hu').hom.app M) _).trans <|
        congrArg (a.twistElem c) <| twistIsoOfUnit_hom_app_twistElem hu' M x).trans <|
    twistIsoOfUnit_hom_app_twistElem hu M _

end MonoidHom

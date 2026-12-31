/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.BaseChangeTwist.Basic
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

They are also compatible with change of coefficients. Let `R ⟶ S` be a morphism of commutative
`k`-algebras and `Λ` a `k`-algebra. If `H` acts compatibly on `R ⊗[k] Λ` and on `S ⊗[k] Λ`, and `u'`
is the image of `u`, the isomorphism for `S ⊗[R] M` and `u'` is the base change of the one for `M`
and `u`, up to the canonical isomorphism `T_h (S ⊗[R] M) ≅ S ⊗[R] T_h M`.

## Main definitions

* `MonoidHom.twistIsoOfUnit`: the natural isomorphism from a twist by an inner automorphism to the
  identity functor.

## Main results

* `MonoidHom.twistIsoOfUnit_one`: the isomorphism for the unit `1` at the identity of `H` is the
  unitor of the twisting action.
* `MonoidHom.twistIsoOfUnit_mul_hom_app`: the isomorphism for a product.
* `CommAlgCat.moduleCatBaseChangeLeftLinear_μₗ_comp_twistIsoOfUnit`: the compatibility with base
  change.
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
  -- The twist by `c` is by definition restriction of scalars along `(a c.as)⁻¹`.
  RingHom.restrictScalarsIsoOfUnit ((a c.as).symm : A →+* A) (.id A) u
    (fun x ↦ by simpa using (hu ((a c.as).symm x)).symm) ≪≫ ModuleCat.restrictScalarsId A

variable {a}

/-- The isomorphism `T_h M ≅ M` multiplies the elements of `M` by `u`. -/
@[simp↓]
lemma twistIsoOfUnit_hom_app_twistElem {c : Discrete H} {u : Aˣ}
    (hu : ∀ x, a c.as x * u = u * x) (M : ModuleCat.{v} A) (x : M) :
    ((a.twistIsoOfUnit c u hu).hom.app M).hom (a.twistElem c x) = (u : A) • x :=
  -- By definition the isomorphism is `restrictScalarsIsoOfUnit` followed by the identity map of
  -- `M`, and `twistElem` is the identity map on elements.
  RingHom.restrictScalarsIsoOfUnit_hom_app_apply _ _ _ _ M x

/-- The inverse isomorphism `M ≅ T_h M` multiplies the elements of `M` by `u⁻¹`. -/
@[simp↓]
lemma twistIsoOfUnit_inv_app_apply {c : Discrete H} {u : Aˣ}
    (hu : ∀ x, a c.as x * u = u * x) (M : ModuleCat.{v} A) (x : M) :
    ((a.twistIsoOfUnit c u hu).inv.app M).hom x = a.twistElem c ((↑u⁻¹ : A) • x) :=
  -- By definition the inverse is the identity map of `M` followed by the inverse of
  -- `restrictScalarsIsoOfUnit`, and `twistElem` is the identity map on elements.
  RingHom.restrictScalarsIsoOfUnit_inv_app_apply _ _ _ _ M x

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
  -- Evaluate both sides at `x`, which is `a.twistElem (𝟙_ _) x` by definition. The lemmas are
  -- applied as terms, since `rw` does not identify the underlying types of a module and its twist.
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
  -- Evaluate both composites at `x`, which is `a.twistElem (c ⊗ c') x` by definition. The lemmas
  -- are applied as terms, since `rw` does not identify the underlying types of a module and its
  -- twist.
  refine (twistIsoOfUnit_hom_app_twistElem _ M x).trans <| (mul_smul (u : A) (u' : A) x).trans <|
    .symm <| (congrArg (c ⊴ₗ (a.twistIsoOfUnit c' u' hu').hom.app M ≫
      (a.twistIsoOfUnit c u hu).hom.app M).hom (a.actionAssocIso_hom_twistElem c c' x)).trans <|
    (congrArg ((a.twistIsoOfUnit c u hu).hom.app M).hom <|
      (a.actionHomRight_hom_twistElem c ((a.twistIsoOfUnit c' u' hu').hom.app M) _).trans <|
        congrArg (a.twistElem c) <| twistIsoOfUnit_hom_app_twistElem hu' M x).trans <|
    twistIsoOfUnit_hom_app_twistElem hu M _

end MonoidHom

namespace CommAlgCat

open Functor.LaxLeftLinear
open scoped TensorProduct ModuleCat.Algebra

universe w v' u'

variable {k : Type w} [CommRing k] {Λ : Type v'} [Ring Λ] [Algebra k Λ] {R S : CommAlgCat.{u'} k}
  {H : Type*} [Monoid H] {aR : H →* RingAut (R ⊗[k] Λ)} {aS : H →* RingAut (S ⊗[k] Λ)} {g : R ⟶ S}
  (hR : ∀ h r, aR h (algebraMap R (R ⊗[k] Λ) r) = algebraMap R (R ⊗[k] Λ) r)
  (hS : ∀ h s, aS h (algebraMap S (S ⊗[k] Λ) s) = algebraMap S (S ⊗[k] Λ) s)
  (hg : ∀ h x, Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) (aR h x) =
    aS h (Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) x))

/-- **Twists by inner automorphisms are compatible with base change.** Let `aR c.as` and `aS c.as`
be conjugation by units `u` and `u'`, where `u'` is the image of `u`. The isomorphism
`T_c (S ⊗[R] M) ≅ S ⊗[R] M` for `u'` is the composite of the lineator
`T_c (S ⊗[R] M) ⟶ S ⊗[R] T_c M` with the base change of the isomorphism `T_c M ≅ M` for `u`. -/
theorem moduleCatBaseChangeLeftLinear_μₗ_comp_twistIsoOfUnit {c : Discrete H} {u : (R ⊗[k] Λ)ˣ}
    {u' : (S ⊗[k] Λ)ˣ} (hu : ∀ x, aR c.as x * u = u * x) (hu' : ∀ x, aS c.as x * u' = u' * x)
    (huu' : Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) (u : R ⊗[k] Λ) = u')
    (M : ModuleCat.{u'} (R ⊗[k] Λ)) :
    letI := aR.restrictScalarsMonoidalLeftAction.{u'}
    letI := aS.restrictScalarsMonoidalLeftAction.{u'}
    letI := moduleCatBaseChangeLeftLinear hR hS hg
    μₗ (moduleCatBaseChange Λ g) c M ≫
        (moduleCatBaseChange Λ g).map ((aR.twistIsoOfUnit c u hu).hom.app M) =
      (aS.twistIsoOfUnit c u' hu').hom.app ((moduleCatBaseChange Λ g).obj M) := by
  let := aR.restrictScalarsMonoidalLeftAction.{u'}
  let := aS.restrictScalarsMonoidalLeftAction.{u'}
  let := moduleCatBaseChangeLeftLinear hR hS hg
  refine twist_moduleCatBaseChange_hom_ext c fun s m ↦ ?_
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, moduleCatBaseChangeLeftLinear_μₗ_hom_twistElem]
  -- The lemmas are applied as terms, since `rw` does not identify the underlying types of a module
  -- and its twist.
  refine (moduleCatBaseChange_map_hom_tmul ..).trans <| .trans ?_
    (MonoidHom.twistIsoOfUnit_hom_app_twistElem hu' _ _).symm
  rw [← huu', tensorProductMap_smul_moduleCatBaseChangeTmul]
  exact congrArg _ (MonoidHom.twistIsoOfUnit_hom_app_twistElem hu M m)

end CommAlgCat

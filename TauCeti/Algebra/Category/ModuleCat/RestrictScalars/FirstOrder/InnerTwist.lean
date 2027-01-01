/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars.FirstOrder.Twist
public import TauCeti.Algebra.Category.ModuleCat.Twist.Inner

/-!
# First-order restrictions and infinitesimal inner twists

Let `B` be an algebra over a commutative ring `K`, and let `e` and `f` be scalars of square zero.
Let a monoid `H` act on `B` by automorphisms `a h`, and suppose that `a h = 1 + f • ad y` for an
element `y` of `B`: to first order in `f`, the element `h` acts through the inner derivation of `y`.
Let `T_h` be the twist of `B`-modules by `h`. Multiplication by `1 + f • y` is a natural isomorphism
`θ : T_h M ≅ M`, and these isomorphisms add the elements `y` when elements of `H` are multiplied.

Let `D` be a derivation of `B`, and let `F_D` be restriction of scalars along `1 + e • D`. The
identity `[D, ad y] = ad (D y)` says that conjugation by `a h` changes `D` by the inner derivation
of `-(f • D y)` (`TauCeti.derivationLieAlgebra.isInnerCorrection_neg_smul_apply`). If `F_D` is made
equivariant by an inner correction of `D` with this value at `h`, its lineator
`T_h F_D M ≅ F_D T_h M` is multiplication by `1 + (e * f) • D y`, and the triangle

```
T_h F_D M ⟶ F_D T_h M
      θ ↘    ↙ F_D θ
         F_D M
```

commutes. The term of order `e * f` in the lineator accounts for the action of `1 + f • y` on
`F_D M` as `1 + f • y + (e * f) • D y`.

## Main definitions

* `TauCeti.derivationLieAlgebra.firstOrderTwistIso`: the isomorphism `θ`.

## Main results

* `TauCeti.derivationLieAlgebra.firstOrderTwistIso_zero` and
  `TauCeti.derivationLieAlgebra.firstOrderTwistIso_add_hom_app`: compatibility of `θ` with the
  unitor and the associator of the twisting action.
* `leftLinearRestrictScalarsFirstOrder_μₗ_twistElem_of_eq_neg_smul` and
  `leftLinearRestrictScalarsFirstOrder_δₗ_twistElem_of_eq_neg_smul`, in the namespace
  `TauCeti.derivationLieAlgebra`: the lineators are multiplication by `1 + (e * f) • D y` and by
  `1 - (e * f) • D y`.
* `TauCeti.derivationLieAlgebra.leftLinearRestrictScalarsFirstOrder_μₗ_comp_firstOrderTwistIso`:
  the commutative triangle.
-/

public section

universe v u

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
  Functor.OplaxLeftLinear

-- The commutator bracket on an associative algebra, used by inner derivations.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.derivationLieAlgebra

variable {H : Type*} [Monoid H] {K : Type*} [CommRing K] {B : Type u} [Ring B] [Algebra K B]
  {e f : K} (he : e * e = 0) (hf : f * f = 0) {a : H →* RingAut B}

section TwistIso

variable (a) in
/-- **An infinitesimal inner twist is isomorphic to the identity.** If `c` acts on `B` by
`1 + f • ad y`, multiplication by `1 + f • y` is an isomorphism from the twist of a `B`-module by
`c` to the module, natural in the module. It depends on `y`, and not only on the derivation
`ad y`. -/
noncomputable def firstOrderTwistIso (c : Discrete H) (y : B)
    (hy : ∀ x, a c.as x = firstOrderAlgEquiv f hf (innerDerivation K y) x) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    actionLeft (ModuleCat.{v} B) c ≅ 𝟭 (ModuleCat.{v} B) :=
  a.twistIsoOfUnit c (oneAddSmulUnit hf y) fun x ↦ by
    simpa [hy] using (firstOrderAlgEquiv_intertwine hf (D := 0) (E := innerDerivation K y) y
      (by simp) x).symm

variable {c c' : Discrete H} {y y' : B}
  (hy : ∀ x, a c.as x = firstOrderAlgEquiv f hf (innerDerivation K y) x)
  (hy' : ∀ x, a c'.as x = firstOrderAlgEquiv f hf (innerDerivation K y') x)

/-- The isomorphism `T_h M ≅ M` is the isomorphism `MonoidHom.twistIsoOfUnit` for the unit
`1 + f • y`. -/
theorem firstOrderTwistIso_def :
    firstOrderTwistIso.{v} hf a c y hy = a.twistIsoOfUnit c (oneAddSmulUnit hf y) fun x ↦ by
      rw [hy, firstOrderAlgEquiv_innerDerivation_apply, ← val_oneAddSmulUnit hf,
        ← val_inv_oneAddSmulUnit hf, Units.inv_mul_cancel_right] :=
  (rfl)

/-- The isomorphism `T_h M ≅ M` multiplies the elements of `M` by `1 + f • y`. -/
@[simp↓]
theorem firstOrderTwistIso_hom_app_twistElem (M : ModuleCat.{v} B) (x : M) :
    ((firstOrderTwistIso hf a c y hy).hom.app M).hom (a.twistElem c x) = (1 + f • y) • x := by
  rw [firstOrderTwistIso, MonoidHom.twistIsoOfUnit_hom_app_twistElem, val_oneAddSmulUnit]

/-- The inverse isomorphism `M ≅ T_h M` multiplies the elements of `M` by `1 - f • y`. -/
@[simp↓]
theorem firstOrderTwistIso_inv_app_apply (M : ModuleCat.{v} B) (x : M) :
    ((firstOrderTwistIso hf a c y hy).inv.app M).hom x = a.twistElem c ((1 - f • y) • x) := by
  rw [firstOrderTwistIso, MonoidHom.twistIsoOfUnit_inv_app_apply, val_inv_oneAddSmulUnit]

variable (a) in
/-- At the identity of `H`, the element `0` gives the unitor of the twisting action. -/
@[simp]
theorem firstOrderTwistIso_zero :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    firstOrderTwistIso hf a (𝟙_ (Discrete H)) (0 : B) (by simp) =
      actionUnitNatIso (Discrete H) (ModuleCat.{v} B) := by
  simp only [firstOrderTwistIso, oneAddSmulUnit_zero, MonoidHom.twistIsoOfUnit_one]

/-- **Products of infinitesimal inner twists add the elements `y`.** The isomorphism
`T_(g * h) M ≅ M` for `y + y'` is the composite `T_(g * h) M ≅ T_g T_h M ≅ T_g M ≅ M`. -/
theorem firstOrderTwistIso_add_hom_app (M : ModuleCat.{v} B) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (firstOrderTwistIso hf a (c ⊗ c') (y + y') fun x ↦ by
        rw [Discrete.monoidal_tensorObj_as, map_mul, RingAut.mul_apply, hy', hy, map_add,
          firstOrderAlgEquiv_add, AlgEquiv.mul_apply]).hom.app M =
      (αₗ c c' M).hom ≫ c ⊴ₗ (firstOrderTwistIso hf a c' y' hy').hom.app M ≫
        (firstOrderTwistIso hf a c y hy).hom.app M := by
  simp only [firstOrderTwistIso, ← MonoidHom.twistIsoOfUnit_mul_hom_app,
    oneAddSmulUnit_mul_oneAddSmulUnit, add_comm y']

variable {D : derivationLieAlgebra K B}

/-- **The lineators compatible with infinitesimal inner twists.** A morphism
`μ : T_h F_D M ⟶ F_D T_h M` which multiplies the elements of `M` by `1 + (e * f) • D y`, followed by
the restriction of the isomorphism `T_h M ≅ M`, is the isomorphism `T_h F_D M ≅ F_D M`. -/
theorem comp_restrictScalars_map_firstOrderTwistIso (M : ModuleCat.{v} B)
    (μ : letI := a.restrictScalarsMonoidalLeftAction.{v}
      c ⊙ₗ (ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv e he D).toRingHom).obj M ⟶
        (ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv e he D).toRingHom).obj (c ⊙ₗ M))
    (hμ : ∀ x : M, μ.hom (a.twistElem c (X := (ModuleCat.restrictScalars _).obj M) x) =
      a.twistElem c ((1 + (e * f) • (D : Module.End K B) y) • x)) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    μ ≫ (ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv e he D).toRingHom).map
          ((firstOrderTwistIso hf a c y hy).hom.app M) =
      (firstOrderTwistIso hf a c y hy).hom.app
        ((ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv e he D).toRingHom).obj M) := by
  let := a.restrictScalarsMonoidalLeftAction.{v}
  refine ModuleCat.hom_ext <| LinearMap.ext fun (x : M) ↦ ?_
  have key : (1 + f • y) * (1 + (e * f) • (D : Module.End K B) y) =
      (firstOrderAlgEquiv e he D).toRingHom (1 + f • y) := by
    have hfef : f * (e * f) = 0 := by rw [mul_left_comm, hf, mul_zero]
    simp only [RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, firstOrderAlgEquiv_apply, map_add,
      map_smul, apply_one_eq_zero, mul_add, add_mul, mul_one, one_mul, smul_mul_smul_comm, hfef]
    module
  -- Evaluate both composites at `x`. The lemmas are applied as terms, since `rw` does not identify
  -- the underlying types of a module and of its restriction of scalars.
  refine (congrArg ((firstOrderTwistIso hf a c y hy).hom.app M).hom (hμ x)).trans <|
    (firstOrderTwistIso_hom_app_twistElem hf hy M _).trans <| .trans ?_ <| .symm <|
    (firstOrderTwistIso_hom_app_twistElem hf hy
      ((ModuleCat.restrictScalars (firstOrderAlgEquiv e he D).toRingHom).obj M) x).trans <|
    ModuleCat.restrictScalars.smul_def (firstOrderAlgEquiv e he D).toRingHom _ x
  rw [smul_smul, key]

variable (ha : ∀ h (r : K), a h (algebraMap K B r) = algebraMap K B r)
  {b : H → B} (hb : IsInnerCorrection a D b) (hby : b c.as = -(f • (D : Module.End K B) y))

include hy hby in
/-- **The lineator of a first-order restriction at an infinitesimal inner twist** multiplies the
elements of `M` by `1 + (e * f) • D y`. -/
theorem leftLinearRestrictScalarsFirstOrder_μₗ_twistElem_of_eq_neg_smul (M : ModuleCat.{v} B)
    (x : M) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := leftLinearRestrictScalarsFirstOrder.{v} he ha hb
    (μₗ (ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv e he D).toRingHom) c M).hom
        (a.twistElem c (X := (ModuleCat.restrictScalars _).obj M) x) =
      a.twistElem c ((1 + (e * f) • (D : Module.End K B) y) • x) := by
  rw [leftLinearRestrictScalarsFirstOrder_μₗ_twistElem, hby,
    smul_symm_apply_neg_smul_of_eq_firstOrderAlgEquiv hy, sub_neg_eq_add]

include hy hby in
/-- **The inverse lineator of a first-order restriction at an infinitesimal inner twist**
multiplies the elements of `M` by `1 - (e * f) • D y`. -/
theorem leftLinearRestrictScalarsFirstOrder_δₗ_twistElem_of_eq_neg_smul (M : ModuleCat.{v} B)
    (x : M) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := leftLinearRestrictScalarsFirstOrder.{v} he ha hb
    (δₗ (ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv e he D).toRingHom) c M).hom
        (a.twistElem c x) =
      a.twistElem c (X := (ModuleCat.restrictScalars _).obj M)
        ((1 - (e * f) • (D : Module.End K B) y) • x) := by
  rw [leftLinearRestrictScalarsFirstOrder_δₗ_twistElem, hby,
    smul_symm_apply_neg_smul_of_eq_firstOrderAlgEquiv hy, ← sub_eq_add_neg]

include hby in
/-- **First-order restrictions are compatible with infinitesimal inner twists.** The isomorphism
`T_h F_D M ≅ F_D M` is the composite of the lineator `T_h F_D M ⟶ F_D T_h M` with the restriction of
the isomorphism `T_h M ≅ M`. -/
theorem leftLinearRestrictScalarsFirstOrder_μₗ_comp_firstOrderTwistIso (M : ModuleCat.{v} B) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := leftLinearRestrictScalarsFirstOrder.{v} he ha hb
    μₗ (ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv e he D).toRingHom) c M ≫
        (ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv e he D).toRingHom).map
          ((firstOrderTwistIso hf a c y hy).hom.app M) =
      (firstOrderTwistIso hf a c y hy).hom.app
        ((ModuleCat.restrictScalars.{v} (firstOrderAlgEquiv e he D).toRingHom).obj M) :=
  comp_restrictScalars_map_firstOrderTwistIso he hf hy M _
    (leftLinearRestrictScalarsFirstOrder_μₗ_twistElem_of_eq_neg_smul he hf hy ha hb hby M)

end TwistIso

end TauCeti.derivationLieAlgebra

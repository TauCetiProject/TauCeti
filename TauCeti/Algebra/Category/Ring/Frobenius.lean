/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import TauCeti.Algebra.CharP.Frobenius.PowRingHom

/-!
# Iterates of the absolute Frobenius of a functor on rings

Let `p` be a prime and `U : CommRingCat ⥤ Type v` a functor whose points all lie over rings in
which `p` vanishes. Its *absolute Frobenius* moves a point `x ∈ U(B)` along the `p`-th power map
of `B` (`TauCeti.powRingHom`). Its `j`-th iterate `U.iterateFrobeniusPoints hU j` moves points
along `b ↦ b ^ p ^ j`; it is natural in `B` because ring maps commute with `p`-th powers.

## Main definitions

* `CategoryTheory.Functor.iterateFrobeniusPoints U hU j`: the `j`-th iterate of the absolute
  Frobenius of `U`.

## Main results

* `CategoryTheory.Functor.iterateFrobeniusPoints_app_apply`: its action on points.
* `CategoryTheory.Functor.iterateFrobeniusPoints_zero`,
  `CategoryTheory.Functor.iterateFrobeniusPoints_add`: the iteration laws.
* `CategoryTheory.Functor.iterateFrobeniusPoints_naturality`: it commutes with natural
  transformations.

## References

* `riemann-hypothesis`, https://github.com/leanprover-community/riemann-hypothesis at commit
  `bc0e48a9c6`, file `src/Lib/Shimura/CongruenceRelation/EichlerShimura.lean`
  (`New.Variety.ellAdicCohom.frobEnd`); Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC.
-/

public section

universe v u

namespace CategoryTheory.Functor

open TauCeti

variable {p : ℕ} [Fact p.Prime] (U : CommRingCat.{u} ⥤ Type v)
  (hU : ∀ B : CommRingCat.{u}, U.obj B → (p : B) = 0)

/-- The `j`-th iterate of the absolute Frobenius of a functor `U` on rings whose points lie over
rings in which the prime `p` vanishes: a point `x ∈ U(B)` moves along `b ↦ b ^ p ^ j`. -/
noncomputable def iterateFrobeniusPoints (j : ℕ) : U ⟶ U where
  app B := TypeCat.ofHom fun x ↦ U.map (CommRingCat.ofHom (powRingHom B p (hU B x) ^ j)) x
  naturality B C f := by
    ext x
    have h : f ≫ CommRingCat.ofHom (powRingHom C p (hU C (U.map f x)) ^ j) =
        CommRingCat.ofHom (powRingHom B p (hU B x) ^ j) ≫ f := by
      ext b
      simp [RingHom.coe_pow, iterate_powRingHom, map_pow]
    simp only [TypeCat.Fun.toFun_apply, types_comp_apply, TypeCat.ofHom_apply]
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, h]

/-- The `j`-th iterate of the absolute Frobenius moves a point `x ∈ U(B)` along
`b ↦ b ^ p ^ j`. -/
@[simp]
theorem iterateFrobeniusPoints_app_apply (j : ℕ) {B : CommRingCat.{u}} (x : U.obj B) :
    (U.iterateFrobeniusPoints hU j).app B x =
      U.map (CommRingCat.ofHom (powRingHom B p (hU B x) ^ j)) x :=
  (rfl)

/-- The `0`-th iterate of the absolute Frobenius is the identity. -/
@[simp]
theorem iterateFrobeniusPoints_zero : U.iterateFrobeniusPoints hU 0 = 𝟙 U := by
  ext B x
  rw [TypeCat.Fun.toFun_apply, TypeCat.Fun.toFun_apply, iterateFrobeniusPoints_app_apply, pow_zero,
    RingHom.one_def, CommRingCat.ofHom_id, Functor.map_id_apply, NatTrans.id_app, types_id_apply]

/-- Iterates of the absolute Frobenius compose by adding exponents. -/
theorem iterateFrobeniusPoints_add (i j : ℕ) :
    U.iterateFrobeniusPoints hU (i + j) =
      U.iterateFrobeniusPoints hU i ≫ U.iterateFrobeniusPoints hU j := by
  ext B x
  rw [TypeCat.Fun.toFun_apply, TypeCat.Fun.toFun_apply, NatTrans.comp_app, types_comp_apply,
    iterateFrobeniusPoints_app_apply,
    iterateFrobeniusPoints_app_apply, iterateFrobeniusPoints_app_apply,
    ← Functor.map_comp_apply]
  have h : CommRingCat.ofHom (powRingHom B p (hU B x) ^ (i + j)) =
      CommRingCat.ofHom (powRingHom B p (hU B x) ^ i) ≫
        CommRingCat.ofHom (powRingHom B p (hU B x) ^ j) := by
    ext b
    simp only [ConcreteCategory.hom_ofHom, CommRingCat.hom_comp, RingHom.coe_comp,
      Function.comp_apply, RingHom.coe_pow, iterate_powRingHom]
    rw [pow_add, pow_mul]
  rw [h]

/-- The iterates of the absolute Frobenius commute with natural transformations. -/
@[reassoc]
theorem iterateFrobeniusPoints_naturality {V : CommRingCat.{u} ⥤ Type v} (φ : U ⟶ V)
    (hV : ∀ B : CommRingCat.{u}, V.obj B → (p : B) = 0) (j : ℕ) :
    U.iterateFrobeniusPoints hU j ≫ φ = φ ≫ V.iterateFrobeniusPoints hV j := by
  ext B x
  rw [TypeCat.Fun.toFun_apply, TypeCat.Fun.toFun_apply, NatTrans.comp_app, NatTrans.comp_app,
    types_comp_apply, types_comp_apply, iterateFrobeniusPoints_app_apply,
    iterateFrobeniusPoints_app_apply, NatTrans.naturality_apply]
  -- `NatTrans.naturality_apply` states this at `CommRingCat.of B`, which is `B` by definition
  -- (`CommRingCat.of_carrier`)
  rfl

end CategoryTheory.Functor

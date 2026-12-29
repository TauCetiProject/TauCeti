/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Algebra.Tower
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.Algebra.Algebra.Subalgebra.LinearMap

/-!
# Additive and linear maps between `ℤ/nℤ`-modules commute with the `ℤ/nℤ`-scalars

Every additive map between `ZMod n`-modules is `ZMod n`-linear (`ZMod.map_smul`). So a map
between `ZMod n`-modules that is linear over any semiring `S` commutes with the `ZMod n`-scalars,
which is Mathlib's `LinearMap.CompatibleSMul M M₂ (ZMod n) S`. This is the `ZMod n` counterpart of
Mathlib's `LinearMap.CompatibleSMul.intModule`, and it lets `LinearMap.restrictScalars` and
`LinearEquiv.restrictScalars` turn a `ℤ`-linear map between `ZMod n`-modules into a `ZMod n`-linear
one.

For the same reason an additive map between modules over a `ZMod n`-algebra `A` is `A`-linear as
soon as it commutes with the elements of a set generating `A`, and a subgroup of an `A`-module is an
`A`-submodule as soon as it is stable under the elements of such a set.

## Main results

* `LinearMap.CompatibleSMul.zmodModule`: the instance `LinearMap.CompatibleSMul M M₂ (ZMod n) S`.
* `AddMonoidHom.map_smul_of_adjoin_zmod_eq_top`: an additive map which commutes with generators of a
  `ZMod n`-algebra commutes with the whole algebra.
* `AddSubgroup.smul_mem_of_adjoin_zmod_eq_top`: a subgroup which is stable under generators of a
  `ZMod n`-algebra is stable under the whole algebra.
-/

public section

/-- A map between `ZMod n`-modules that is linear over a semiring `S` commutes with the
`ZMod n`-scalars, since it is additive. -/
instance LinearMap.CompatibleSMul.zmodModule {n : ℕ} {M M₂ S : Type*} [AddCommMonoid M]
    [AddCommMonoid M₂] [Module (ZMod n) M] [Module (ZMod n) M₂] [Semiring S] [Module S M]
    [Module S M₂] : LinearMap.CompatibleSMul M M₂ (ZMod n) S :=
  ⟨fun f c x ↦ by
    -- a `ZMod n`-module is an additive group, which `ZMod.map_smul` needs
    let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup (ZMod n)
    let _ : AddCommGroup M₂ := Module.addCommMonoidToAddCommGroup (ZMod n)
    exact ZMod.map_smul f c x⟩

/-- An additive map between modules over a `ZMod n`-algebra `A` commutes with the action of `A` if
it commutes with the action of a set generating `A` as an algebra. -/
theorem AddMonoidHom.map_smul_of_adjoin_zmod_eq_top {n : ℕ} {A M N : Type*} [Semiring A]
    [Algebra (ZMod n) A] [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N]
    (f : M →+ N) {s : Set A} (hs : Algebra.adjoin (ZMod n) s = ⊤)
    (hf : ∀ a ∈ s, ∀ x, f (a • x) = a • f x) (a : A) (x : M) : f (a • x) = a • f x := by
  refine f.map_smul_of_adjoin_eq_top hs (fun c x ↦ ?_) hf a x
  let _ : Module (ZMod n) M := Module.compHom M (algebraMap (ZMod n) A)
  let _ : Module (ZMod n) N := Module.compHom N (algebraMap (ZMod n) A)
  simpa only [MulAction.compHom_smul_def] using! f.toNatLinearMap.map_smul_of_tower c x

/-- A subgroup of a module over a `ZMod n`-algebra `A` is stable under the action of `A` if it is
stable under the action of a set generating `A` as an algebra. -/
theorem AddSubgroup.smul_mem_of_adjoin_zmod_eq_top {n : ℕ} {A M : Type*} [Semiring A]
    [Algebra (ZMod n) A] [AddCommGroup M] [Module A M] (U : AddSubgroup M) {s : Set A}
    (hs : Algebra.adjoin (ZMod n) s = ⊤) (hU : ∀ a ∈ s, ∀ x ∈ U, a • x ∈ U) (a : A) {x : M}
    (hx : x ∈ U) : a • x ∈ U := by
  let _ : Module (ZMod n) M := Module.compHom M (algebraMap (ZMod n) A)
  have : IsScalarTower (ZMod n) A M := .of_compHom (ZMod n) A M
  exact (AddSubgroup.toZModSubmodule n U).smul_mem_of_mem_adjoin hU (hs ▸ Algebra.mem_top) hx

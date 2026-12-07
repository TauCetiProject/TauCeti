/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Group.Int.TypeTags
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Ring.Action.End

/-!
# The kernel of the automorphism representation of a group acting on a ring

A group `G` acting on a semiring `S` by ring automorphisms is represented by
`MulSemiringAction.toRingAut G S`. This file reads off the kernel of that representation: an
element lies in it exactly when it fixes every element of `S`, so a faithful action has trivial
kernel. When `S` is moreover generated over a base ring `R` by a single element `ξ` and a monoid
acts faithfully by `R`-algebra maps, the action is already determined by where it sends `ξ`.

A single ring automorphism also induces an integer-power action. When the automorphism
fixes the base scalars, this action commutes with scalar multiplication.

## Main results

* `TauCeti.MulSemiringAction.mem_ker_toRingAut_iff`: membership in the kernel is acting trivially
  on every element.
* `TauCeti.MulSemiringAction.ker_toRingAut_eq_bot`: a faithful action is a faithful
  representation.
* `TauCeti.smul_left_injective_of_adjoin_singleton_eq_top`: for a faithful action of a monoid by
  `R`-algebra maps, distinct elements move a single generator of `S` over `R` to distinct elements.
* `TauCeti.eq_one_of_smul_eq_of_adjoin_singleton_eq_top`: under the same hypotheses, only the
  identity fixes the generator.
-/

public section

namespace TauCeti.MulSemiringAction

variable {G : Type*} [Group G] {S : Type*} [Semiring S] [MulSemiringAction G S]

/-- Membership in the kernel of the automorphism representation means acting trivially on every
element. -/
theorem mem_ker_toRingAut_iff {σ : G} :
    σ ∈ MonoidHom.ker (_root_.MulSemiringAction.toRingAut G S) ↔ ∀ x : S, σ • x = x := by
  simp [MonoidHom.mem_ker, RingEquiv.ext_iff]

/-- A faithful action by ring automorphisms has trivial kernel. -/
theorem ker_toRingAut_eq_bot [FaithfulSMul G S] :
    MonoidHom.ker (_root_.MulSemiringAction.toRingAut G S) = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).2 fun σ hσ ↦ eq_of_smul_eq_smul fun x : S ↦ by
    rw [mem_ker_toRingAut_iff.1 hσ x, one_smul]

end TauCeti.MulSemiringAction

namespace TauCeti

variable {G : Type*} [Monoid G] {S : Type*} [Semiring S] [MulSemiringAction G S]
variable {R : Type*} [CommSemiring R] [Algebra R S] [SMulCommClass G R S]

/-- For a faithful action by `R`-algebra maps on `S = R[ξ]`, the orbit map at `ξ` is injective. -/
theorem smul_left_injective_of_adjoin_singleton_eq_top [FaithfulSMul G S] {ξ : S}
    (hξ : Algebra.adjoin R {ξ} = ⊤) : Function.Injective fun σ : G ↦ σ • ξ :=
  fun _ _ h ↦ MulSemiringAction.toAlgHom_injective R S <|
    AlgHom.ext_of_adjoin_eq_top hξ <| Set.eqOn_singleton.2 h

/-- For a faithful action by `R`-algebra maps on `S = R[ξ]`, an element fixing the generator `ξ`
is the identity. -/
theorem eq_one_of_smul_eq_of_adjoin_singleton_eq_top [FaithfulSMul G S] {ξ : S}
    (hξ : Algebra.adjoin R {ξ} = ⊤) {σ : G} (h : σ • ξ = ξ) : σ = 1 :=
  smul_left_injective_of_adjoin_singleton_eq_top hξ <| h.trans (one_smul G ξ).symm

end TauCeti

namespace RingEquiv

open Multiplicative

/-- The integer-power `MulSemiringAction` of `Multiplicative ℤ` on `R` induced by a ring
automorphism `σ`, where `ofAdd n` acts by `σ ^ n`. This is not a global instance because it
depends on `σ`. -/
abbrev zpowersMulSemiringAction {R : Type*} [Semiring R] (σ : R ≃+* R) :
    MulSemiringAction (Multiplicative ℤ) R :=
  MulSemiringAction.compHom R (zpowersHom (RingAut R) σ)

/-- In `σ.zpowersMulSemiringAction`, `ofAdd n` acts by `σ ^ n`. -/
@[simp]
theorem zpowersMulSemiringAction_smul {R : Type*} [Semiring R] (σ : R ≃+* R) (n : ℤ) (r : R) :
    letI := σ.zpowersMulSemiringAction
    (ofAdd n : Multiplicative ℤ) • r = (σ ^ n) r := by
  let := σ.zpowersMulSemiringAction
  exact (MulAction.compHom_smul_def (zpowersHom (RingAut R) σ) (ofAdd n) r).trans
    (by simp [zpowersHom_apply])

/-- In `σ.zpowersMulSemiringAction`, `ofAdd 1` acts by `σ`. -/
theorem zpowersMulSemiringAction_smul_one {R : Type*} [Semiring R] (σ : R ≃+* R) (r : R) :
    letI := σ.zpowersMulSemiringAction
    (ofAdd (1 : ℤ) : Multiplicative ℤ) • r = σ r := by
  simpa only [zpow_one] using zpowersMulSemiringAction_smul σ 1 r

/-- In `σ.zpowersMulSemiringAction`, `ofAdd (-1)` acts by `σ.symm`. -/
theorem zpowersMulSemiringAction_smul_neg_one {R : Type*} [Semiring R] (σ : R ≃+* R) (r : R) :
    letI := σ.zpowersMulSemiringAction
    (ofAdd (-1 : ℤ) : Multiplicative ℤ) • r = σ.symm r :=
  (zpowersMulSemiringAction_smul σ (-1) r).trans (by rw [zpow_neg_one]; rfl)

/-- When a ring automorphism fixes the image of a commutative scalar ring `k`, the induced
integer-power action commutes with `k`-scalar multiplication. -/
theorem smulCommClass_zpowersMulSemiringAction {k R : Type*} [CommSemiring k] [Semiring R]
    [Algebra k R] (σ : R ≃+* R) (h : ∀ c : k, σ (algebraMap k R c) = algebraMap k R c) :
    letI := σ.zpowersMulSemiringAction
    SMulCommClass (Multiplicative ℤ) k R := by
  let := σ.zpowersMulSemiringAction
  refine ⟨fun n c r ↦ ?_⟩
  obtain ⟨n, rfl⟩ := ofAdd.surjective n
  rw [zpowersMulSemiringAction_smul, zpowersMulSemiringAction_smul, Algebra.smul_def,
    Algebra.smul_def, map_mul]
  congr 1
  have hsymm (c : k) : σ.symm (algebraMap k R c) = algebraMap k R c :=
    σ.injective ((σ.apply_symm_apply _).trans (h c).symm)
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add, zpow_one, RingAut.mul_apply, h c, ih]
  | pred m ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, RingAut.mul_apply]
    have hsymm_eq : (σ⁻¹ : RingAut R) (algebraMap k R c) = algebraMap k R c := hsymm c
    rw [hsymm_eq, ih]

end RingEquiv

namespace AlgEquiv

/-- The integer-power action of a `k`-algebra automorphism commutes with the base scalars `k`. -/
theorem smulCommClass_zpowersMulSemiringAction {k R : Type*} [CommSemiring k] [Semiring R]
    [Algebra k R] (σ : R ≃ₐ[k] R) :
    letI := σ.toRingEquiv.zpowersMulSemiringAction
    SMulCommClass (Multiplicative ℤ) k R :=
  RingEquiv.smulCommClass_zpowersMulSemiringAction σ.toRingEquiv σ.commutes

end AlgEquiv

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Additive characters trivial on a subgroup

An additive character `ψ` of a commutative additive group `A` that is trivial on a subgroup `H`
factors through the quotient `A ⧸ H` (`AddChar.quotientLift`). When `A ⧸ H` is finite, the
orthogonality of characters of finite groups, Mathlib's `AddChar.sum_eq_ite`, then evaluates the
sum of the values of `ψ` at representatives of the cosets of `H`: it is the index of `H` if `ψ`
is trivial and `0` otherwise (`AddChar.sum_quotient_out_eq_ite`). This is the form in which finite
Fourier analysis on `A ⧸ H` is used for groups `A` that are not themselves finite, such as a
lattice of integral adelic vectors modulo a smaller lattice.

## Main definitions

* `AddChar.quotientLift`: the character of `A ⧸ H` induced by a character trivial on `H`.

## Main results

* `AddChar.quotientLift_mk`, `AddChar.quotientLift_eq_zero_iff`: the induced character
  evaluates at a coset as `ψ` at a representative, and it is trivial exactly when `ψ` is.
* `AddChar.sum_quotient_out_eq_ite`: the sum of `ψ` over representatives of the cosets of `H`.
-/

public section

namespace AddChar

variable {A M : Type*} [AddCommGroup A] [CommMonoid M]

/-- The additive character of `A ⧸ H` induced by an additive character `ψ` of `A` that is trivial
on the subgroup `H`. -/
def quotientLift (H : AddSubgroup A) (ψ : AddChar A M) (hψ : ∀ h ∈ H, ψ h = 1) :
    AddChar (A ⧸ H) M :=
  toAddMonoidHomEquiv.symm <| QuotientAddGroup.lift H (toAddMonoidHomEquiv ψ) fun h hh ↦ by
    rw [AddMonoidHom.mem_ker, coe_toAddMonoidHomEquiv, Function.comp_apply, hψ h hh, ofMul_one]

/-- The induced character takes the value of `ψ` at a representative. -/
@[simp]
theorem quotientLift_mk (H : AddSubgroup A) (ψ : AddChar A M) (hψ : ∀ h ∈ H, ψ h = 1) (a : A) :
    quotientLift H ψ hψ (a : A ⧸ H) = ψ a :=
  (rfl)

/-- The induced character is trivial exactly when `ψ` is. -/
@[simp]
theorem quotientLift_eq_zero_iff (H : AddSubgroup A) (ψ : AddChar A M)
    (hψ : ∀ h ∈ H, ψ h = 1) : quotientLift H ψ hψ = 0 ↔ ψ = 0 := by
  simp only [eq_zero_iff, QuotientAddGroup.forall_mk, quotientLift_mk]

/-- **Orthogonality over the cosets of a subgroup of finite index.** The values of an additive
character `ψ` trivial on `H` at representatives of the cosets of `H` sum to the index of `H` if `ψ`
is trivial, and to `0` otherwise. -/
theorem sum_quotient_out_eq_ite {R : Type*} [CommSemiring R] [IsDomain R] (H : AddSubgroup A)
    [Fintype (A ⧸ H)] (ψ : AddChar A R) (hψ : ∀ h ∈ H, ψ h = 1) [Decidable (ψ = 0)] :
    ∑ q : A ⧸ H, ψ q.out = if ψ = 0 then (Fintype.card (A ⧸ H) : R) else 0 := by
  classical
  have hout (q : A ⧸ H) : ψ q.out = quotientLift H ψ hψ q := by
    rw [← quotientLift_mk H ψ hψ, QuotientAddGroup.out_eq']
  simp_rw [hout]
  rw [sum_eq_ite]
  exact if_congr (quotientLift_eq_zero_iff H ψ hψ) rfl rfl

end AddChar

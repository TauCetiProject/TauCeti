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

An additive character `ψ` of an additive group `A` that is trivial on a normal subgroup `H`
factors through the quotient `A ⧸ H` (`AddChar.quotientLift`). When `A ⧸ H` is finite and
the character takes values in a commutative semiring that is a domain (`IsDomain`, including
multiplicative cancellation by nonzero elements), the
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
* `AddChar.quotientLift_comp_mk'`, `AddChar.eq_quotientLift_iff`: the pullback and uniqueness
  properties of the induced character.
* `AddChar.quotientLift_zero`, `AddChar.quotientLift_add`: descent of the trivial character and
  of a sum of characters.
* `AddChar.sum_quotient_out_eq_ite`: the sum of `ψ` over representatives of the cosets of `H`.
-/

public section

namespace AddChar

variable {A M : Type*} [AddGroup A] [Monoid M]

/-- The additive character of `A ⧸ H` induced by an additive character `ψ` of `A` that is trivial
on the normal subgroup `H`. -/
def quotientLift (ψ : AddChar A M) (H : AddSubgroup A) [H.Normal] (hψ : ∀ h ∈ H, ψ h = 1) :
    AddChar (A ⧸ H) M :=
  toAddMonoidHomEquiv.symm <| QuotientAddGroup.lift H (toAddMonoidHomEquiv ψ) fun h hh ↦ by
    rw [AddMonoidHom.mem_ker, coe_toAddMonoidHomEquiv, Function.comp_apply, hψ h hh, ofMul_one]

/-- The induced character takes the value of `ψ` at a representative. -/
@[simp]
theorem quotientLift_mk (ψ : AddChar A M) (H : AddSubgroup A) [H.Normal]
    (hψ : ∀ h ∈ H, ψ h = 1) (a : A) :
    quotientLift ψ H hψ (a : A ⧸ H) = ψ a := by
  simp [quotientLift]

/-- The induced character is trivial exactly when `ψ` is. -/
@[simp]
theorem quotientLift_eq_zero_iff (ψ : AddChar A M) (H : AddSubgroup A) [H.Normal]
    (hψ : ∀ h ∈ H, ψ h = 1) : quotientLift ψ H hψ = 0 ↔ ψ = 0 := by
  simp only [eq_zero_iff, QuotientAddGroup.forall_mk, quotientLift_mk]

/-- Pulling the quotient character back along the quotient map recovers the character. -/
@[simp]
theorem quotientLift_comp_mk' (ψ : AddChar A M) (H : AddSubgroup A) [H.Normal]
    (hψ : ∀ h ∈ H, ψ h = 1) :
    (ψ.quotientLift H hψ).compAddMonoidHom (QuotientAddGroup.mk' H) = ψ := by
  ext a
  simp

/-- A character of the quotient is the induced character exactly when its pullback is `ψ`. -/
theorem eq_quotientLift_iff (ψ : AddChar A M) (H : AddSubgroup A) [H.Normal]
    (hψ : ∀ h ∈ H, ψ h = 1) (χ : AddChar (A ⧸ H) M) :
    χ = ψ.quotientLift H hψ ↔ χ.compAddMonoidHom (QuotientAddGroup.mk' H) = ψ := by
  constructor
  · rintro rfl
    exact ψ.quotientLift_comp_mk' H hψ
  · intro h
    apply compAddMonoidHom_injective_left _ (QuotientAddGroup.mk'_surjective H)
    exact h.trans (ψ.quotientLift_comp_mk' H hψ).symm

/-- The trivial character descends to the trivial character. -/
@[simp]
theorem quotientLift_zero (H : AddSubgroup A) [H.Normal] (h : ∀ a ∈ H, (0 : AddChar A M) a = 1) :
    quotientLift 0 H h = 0 := by
  ext q
  induction q using QuotientAddGroup.induction_on
  simp

/-- Descent to the quotient commutes with the sum of characters, the pointwise product of their
values. -/
theorem quotientLift_add {M : Type*} [CommMonoid M] (ψ χ : AddChar A M) (H : AddSubgroup A)
    [H.Normal] (hψ : ∀ h ∈ H, ψ h = 1) (hχ : ∀ h ∈ H, χ h = 1)
    (hψχ : ∀ h ∈ H, (ψ + χ) h = 1) :
    quotientLift (ψ + χ) H hψχ = quotientLift ψ H hψ + quotientLift χ H hχ := by
  ext q
  induction q using QuotientAddGroup.induction_on
  simp

/-- **Orthogonality over the cosets of a subgroup of finite index.** The values of an additive
character `ψ` into a commutative semiring that is a domain (`IsDomain`, including multiplicative
cancellation by nonzero elements), trivial on the normal subgroup `H`, at representatives of the
cosets of `H` sum to the index of `H` if `ψ` is trivial, and to `0` otherwise. -/
theorem sum_quotient_out_eq_ite {R : Type*} [CommSemiring R] [IsDomain R] (ψ : AddChar A R)
    (H : AddSubgroup A) [H.Normal] [Fintype (A ⧸ H)] (hψ : ∀ h ∈ H, ψ h = 1) [Decidable (ψ = 0)] :
    ∑ q : A ⧸ H, ψ q.out = if ψ = 0 then (Fintype.card (A ⧸ H) : R) else 0 := by
  classical
  have hout (q : A ⧸ H) : ψ q.out = quotientLift ψ H hψ q := by
    rw [← quotientLift_mk ψ H hψ, QuotientAddGroup.out_eq']
  simp_rw [hout]
  rw [sum_eq_ite]
  exact if_congr (quotientLift_eq_zero_iff ψ H hψ) rfl rfl

end AddChar

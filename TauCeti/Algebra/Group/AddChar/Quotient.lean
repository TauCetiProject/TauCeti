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
* `AddChar.quotientLift_compAddMonoidHom_mk'`, `AddChar.eq_quotientLift_iff`: the pullback and
  uniqueness properties of the induced character.
* `AddChar.quotientLift_zero`, `AddChar.quotientLift_add`: descent of the trivial character and
  of a sum of characters.
* `AddChar.sum_quotient_out_eq_ite`, `AddChar.sum_eq_ite_of_bijective_quotient`: the sum of `ψ` over
  coset representatives of `H`.
-/

public section

namespace AddChar

variable {A M : Type*} [AddGroup A] [Monoid M]

/-- The additive character of `A ⧸ H` induced by an additive character `ψ` of `A` that is trivial
on the normal subgroup `H`. -/
def quotientLift (ψ : AddChar A M) (H : AddSubgroup A) [H.Normal] (hψ : ∀ h ∈ H, ψ h = 1) :
    AddChar (A ⧸ H) M :=
  toAddMonoidHomEquiv.symm <| QuotientAddGroup.lift H (toAddMonoidHomEquiv ψ) fun h hh ↦ by
    simp [hψ h hh]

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
theorem quotientLift_compAddMonoidHom_mk' (ψ : AddChar A M) (H : AddSubgroup A) [H.Normal]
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
    exact ψ.quotientLift_compAddMonoidHom_mk' H hψ
  · intro h
    apply compAddMonoidHom_injective_left _ (QuotientAddGroup.mk'_surjective H)
    exact h.trans (ψ.quotientLift_compAddMonoidHom_mk' H hψ).symm

/-- The trivial character descends to the trivial character. -/
@[simp]
theorem quotientLift_zero (H : AddSubgroup A) [H.Normal] :
    quotientLift (0 : AddChar A M) H (fun h _ ↦ AddChar.zero_apply h) = 0 :=
  (quotientLift_eq_zero_iff 0 H _).2 rfl

/-- Descent to the quotient commutes with the sum of characters, the pointwise product of their
values. -/
theorem quotientLift_add {M : Type*} [CommMonoid M] (ψ χ : AddChar A M) (H : AddSubgroup A)
    [H.Normal] (hψ : ∀ h ∈ H, ψ h = 1) (hχ : ∀ h ∈ H, χ h = 1) :
    quotientLift (ψ + χ) H (fun h hh ↦ by simp [hψ h hh, hχ h hh]) =
      quotientLift ψ H hψ + quotientLift χ H hχ := by
  ext q
  induction q using QuotientAddGroup.induction_on
  simp

/-- Choosing a coset representative via `Quotient.out` and projecting back by `QuotientAddGroup.mk`
is bijective (in fact equal to `id`). -/
theorem _root_.QuotientAddGroup.bijective_mk_comp_out (H : AddSubgroup A) :
    Function.Bijective (QuotientAddGroup.mk (s := H) ∘ (Quotient.out : A ⧸ H → A)) := by
  have hcomp : QuotientAddGroup.mk (s := H) ∘ (Quotient.out : A ⧸ H → A) = id :=
    funext QuotientAddGroup.out_eq'
  rw [hcomp]
  exact Function.bijective_id

/-- **Orthogonality over an arbitrary system of coset representatives.** For an additive character
`ψ` into a commutative semiring that is a domain, trivial on the normal subgroup `H`, and any
finite family `y : ι → A` whose composition with `QuotientAddGroup.mk` is bijective, the sum of
`ψ (y i)` equals `#ι` if `ψ = 0` and `0` otherwise. -/
theorem sum_eq_ite_of_bijective_quotient {R ι : Type*} [CommSemiring R] [IsDomain R] [Fintype ι]
    (ψ : AddChar A R) (H : AddSubgroup A) [H.Normal] (hψ : ∀ h ∈ H, ψ h = 1) {y : ι → A}
    (hy : Function.Bijective (QuotientAddGroup.mk (s := H) ∘ y)) [Decidable (ψ = 0)] :
    ∑ i : ι, ψ (y i) = if ψ = 0 then (Fintype.card ι : R) else 0 := by
  classical
  let : Fintype (A ⧸ H) := Fintype.ofBijective _ hy
  have hsum : ∑ i : ι, ψ (y i) = ∑ q : A ⧸ H, ψ.quotientLift H hψ q :=
    Fintype.sum_bijective _ hy _ _ fun i ↦ (quotientLift_mk ψ H hψ (y i)).symm
  rw [hsum, sum_eq_ite, Fintype.card_of_bijective hy]
  exact if_congr (quotientLift_eq_zero_iff ψ H hψ) rfl rfl

/-- **Orthogonality over the cosets of a subgroup of finite index.** The values of an additive
character `ψ` into a commutative semiring that is a domain (`IsDomain`, including multiplicative
cancellation by nonzero elements), trivial on the normal subgroup `H`, at representatives of the
cosets of `H` sum to the index of `H` if `ψ` is trivial, and to `0` otherwise. -/
theorem sum_quotient_out_eq_ite {R : Type*} [CommSemiring R] [IsDomain R] (ψ : AddChar A R)
    (H : AddSubgroup A) [H.Normal] [Fintype (A ⧸ H)] (hψ : ∀ h ∈ H, ψ h = 1) [Decidable (ψ = 0)] :
    ∑ q : A ⧸ H, ψ q.out = if ψ = 0 then (Fintype.card (A ⧸ H) : R) else 0 :=
  sum_eq_ite_of_bijective_quotient ψ H hψ (QuotientAddGroup.bijective_mk_comp_out H)

end AddChar

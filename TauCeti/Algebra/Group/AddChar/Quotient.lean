/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.GroupTheory.QuotientGroup.Defs
import TauCeti.GroupTheory.Coset.Basic

/-!
# Additive characters trivial on a subgroup

An additive character `ψ` of an additive group `A` that is trivial on a normal subgroup `H`
factors through the quotient `A ⧸ H` (`AddChar.quotientLift`). For any subgroup `H` (not
necessarily normal) with `A ⧸ H` finite and any additive character `ψ` trivial on `H` into a
semiring with right cancellation by nonzero elements (`IsRightCancelMulZero`), left translation on
the cosets of `H` gives orthogonality over any system of coset representatives: the sum of `ψ` over
representatives of `A ⧸ H` is `#(A ⧸ H)` if `ψ` is trivial and `0` otherwise
(`AddChar.sum_eq_ite_of_bijective_quotient`, `AddChar.sum_quotient_out_eq_ite`). This is the form in
which finite Fourier analysis on `A ⧸ H` is used for groups `A` that are not themselves finite, such
as a lattice of integral adelic vectors modulo a smaller lattice.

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

/-- **Orthogonality over an arbitrary system of coset representatives.** For an additive character
`ψ` into a semiring with right cancellation by nonzero elements (`IsRightCancelMulZero`), trivial
on the subgroup `H`, and any finite family `y : ι → A` whose composition with `QuotientAddGroup.mk`
is bijective, the sum of `ψ (y i)` equals `#ι` if `ψ = 0` and `0` otherwise.

Generalizes Mathlib's `AddChar.sum_eq_ite` by reindexing onto `A ⧸ H` via
`QuotientAddGroup.apply_out_mk` and applying left-translation invariance
(`QuotientAddGroup.finsum_addLeft_eq`). -/
theorem sum_eq_ite_of_bijective_quotient {R ι : Type*} [Semiring R] [IsRightCancelMulZero R]
    [Fintype ι] (ψ : AddChar A R) (H : AddSubgroup A) (hψ : ∀ h ∈ H, ψ h = 1) {y : ι → A}
    (hy : Function.Bijective (QuotientAddGroup.mk (s := H) ∘ y)) [Decidable (ψ = 0)] :
    ∑ i : ι, ψ (y i) = if ψ = 0 then (Fintype.card ι : R) else 0 := by
  split_ifs with h0
  · simp [h0]
  · obtain ⟨x, hx⟩ := AddChar.ne_zero_iff.mp h0
    have : Finite (A ⧸ H) := Finite.of_surjective _ hy.surjective
    have hinv : ∀ g, ∀ h ∈ H, ψ (g + h) = ψ g := fun g h hh ↦ by
      rw [map_add_eq_mul, hψ h hh, mul_one]
    have hsum : ∑ i : ι, ψ (y i) = ∑ᶠ q : A ⧸ H, ψ q.out := by
      rw [← finsum_eq_sum_of_fintype]
      refine (finsum_congr fun i ↦ (QuotientAddGroup.apply_out_mk hinv (y i)).symm).trans ?_
      exact finsum_eq_of_bijective (QuotientAddGroup.mk (s := H) ∘ y) hy fun _ ↦ rfl
    rw [hsum]
    refine eq_zero_of_mul_eq_self_left hx ?_
    rw [mul_finsum]
    exact (finsum_congr fun q : A ⧸ H ↦ (map_add_eq_mul ψ x q.out).symm).trans
      (QuotientAddGroup.finsum_addLeft_eq x ψ hinv)

/-- **Orthogonality over the cosets of a subgroup of finite index.** The values of an additive
character `ψ` into a semiring with right cancellation by nonzero elements (`IsRightCancelMulZero`),
trivial on the subgroup `H`, at representatives of the cosets of `H` sum to the index of `H` if `ψ`
is trivial, and to `0` otherwise. -/
theorem sum_quotient_out_eq_ite {R : Type*} [Semiring R] [IsRightCancelMulZero R] (ψ : AddChar A R)
    (H : AddSubgroup A) [Fintype (A ⧸ H)] (hψ : ∀ h ∈ H, ψ h = 1) [Decidable (ψ = 0)] :
    ∑ q : A ⧸ H, ψ q.out = if ψ = 0 then (Fintype.card (A ⧸ H) : R) else 0 :=
  sum_eq_ite_of_bijective_quotient ψ H hψ
    (AddSubgroup.mk_addEquiv_out_bijective (H := H) (H' := H) (AddEquiv.refl A) (fun _ ↦ Iff.rfl))

end AddChar

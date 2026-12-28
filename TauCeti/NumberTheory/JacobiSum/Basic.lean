/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.JacobiSum.Basic
public import TauCeti.NumberTheory.MulChar.Basic

/-!
# Jacobi sums: transport, shifts and scaling

Mathlib's `jacobiSum_ringHomComp` moves a Jacobi sum `J(χ, ψ) = ∑ x, χ x * ψ (1 - x)` along a
homomorphism of the coefficient ring. Here we also change the domain: if a ring isomorphism
`e : R ≃+* S` of finite rings and a coefficient homomorphism `f` carry `χ` to `χ'` and `ψ` to
`ψ'`, in the sense that `f (χ a) = χ' (e a)` and `f (ψ a) = ψ' (e a)`, then
`f (J(χ, ψ)) = J(χ', ψ')`. This is how a ring isomorphism of rings of integers acts on Jacobi
sums of characters of their residue fields, such as power residue symbols.

Point counts give the sum `∑ x, χ x * ψ (c - x)` with a general `c` in place of `1`. For a unit `c`
the substitution `x = c y` turns it into `(χ ψ)(c) J(χ, ψ)`. A unit factor `b` in `ψ (a - b x)`
comes out as `χ(b⁻¹)`, for every `a`. For `c = 0` the sum is `ψ(-1) ∑ x, (χ ψ)(x)`. If the
coefficient ring is a domain, this is `χ(-1) #Fˣ` if `χ ψ = 1` and zero otherwise; for a finite
field `F` with `q` elements, `#Fˣ = q - 1` (Mathlib's `Fintype.card_units`).

## Main results

* `TauCeti.map_jacobiSum`: transport of Jacobi sums along `e` and `f`.
* `MulChar.sum_mul_apply_sub_eq_mul_jacobiSum`: for a unit `c`,
  `∑ x, χ x ψ (c - x) = (χ ψ)(c) J(χ, ψ)`.
* `MulChar.sum_mul_apply_sub_mul_eq`: for a unit `b`,
  `∑ x, χ x ψ (a - b x) = χ(b⁻¹) ∑ x, χ x ψ (a - x)`.
* `MulChar.sum_mul_apply_sub_mul_eq_mul_jacobiSum`: for units `a` and `b`,
  `∑ x, χ x ψ (a - b x) = χ(b⁻¹) (χ ψ)(a) J(χ, ψ)`.
* `MulChar.sum_mul_apply_add_eq_mul_jacobiSum`: for a unit `a`,
  `∑ u, χ u ψ (u + a) = ψ(a) χ(-a) J(χ, ψ)`.
* `MulChar.sum_mul_apply_neg_eq_ite`: with values in a domain, `∑ x, χ x ψ (-x)` is `χ(-1) #Fˣ`
  if `χ ψ = 1` and zero otherwise.
* `MulChar.jacobiSum_one_right`: `J(χ, 1)` is the sum of `χ` over the `x` with `1 - x` a unit.
* `MulChar.sum_apply_add_mul_inv_apply_add_of_ne`: on a finite field, for nontrivial `χ` and
  `b ≠ c`, the autocorrelation `∑ x, χ (x + b) χ⁻¹ (x + c)` is `-1`.
* `MulChar.sum_apply_add_mul_inv_apply_add`: the same autocorrelation is `q - 1` if `b = c` and
  `-1` otherwise.
-/

public section

namespace TauCeti

variable {R S R' R'' F : Type*} [CommRing R] [Fintype R] [CommRing S] [Fintype S] [CommRing R']
  [CommRing R''] [FunLike F R' R''] [RingHomClass F R' R'']

/-- **Transport of Jacobi sums.** If a ring isomorphism `e` of the domains and a homomorphism
`f` of the coefficients carry `χ` to `χ'` and `ψ` to `ψ'`, then `f (J(χ, ψ)) = J(χ', ψ')`. -/
theorem map_jacobiSum {f : F} {e : R ≃+* S} {χ ψ : MulChar R R'} {χ' ψ' : MulChar S R''}
    (hχ : ∀ a, f (χ a) = χ' (e a)) (hψ : ∀ a, f (ψ a) = ψ' (e a)) :
    f (jacobiSum χ ψ) = jacobiSum χ' ψ' := by
  simp only [jacobiSum, map_sum, map_mul, hχ, hψ, map_sub, map_one]
  exact e.toEquiv.sum_comp fun x => χ' x * ψ' (1 - x)

end TauCeti

namespace MulChar

open Finset

variable {F R : Type*} [CommRing F] [Fintype F] [CommRing R]

/-- **Scaling a shifted sum.** For a unit `b`, `∑ x, χ x ψ (a - b x) = χ(b⁻¹) ∑ x, χ x ψ (a - x)`,
by the substitution `x = b⁻¹ y`. -/
theorem sum_mul_apply_sub_mul_eq (χ ψ : MulChar F R) (a : F) (b : Fˣ) :
    ∑ x, χ x * ψ (a - b * x) = χ ↑b⁻¹ * ∑ x, χ x * ψ (a - x) := by
  rw [mul_sum, ← Fintype.sum_bijective ((↑b⁻¹ : F) * ·) b⁻¹.mulLeft_bijective _ _ fun _ ↦ rfl]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [Units.mul_inv_cancel_left, map_mul, mul_assoc]

/-- **The shifted Jacobi sum.** For a unit `c`, `∑ x, χ x ψ (c - x) = (χ ψ)(c) J(χ, ψ)`: this is
`MulChar.sum_mul_apply_mul_sub_eq` at the shift `1`. -/
theorem sum_mul_apply_sub_eq_mul_jacobiSum (χ ψ : MulChar F R) (c : Fˣ) :
    ∑ x, χ x * ψ (c - x) = (χ * ψ) c * jacobiSum χ ψ := by
  rw [jacobiSum, ← sum_mul_apply_mul_sub_eq, mul_one]

/-- **The scaled Jacobi sum.** For units `a` and `b`,
`∑ x, χ x ψ (a - b x) = χ(b⁻¹) (χ ψ)(a) J(χ, ψ)`. -/
theorem sum_mul_apply_sub_mul_eq_mul_jacobiSum (χ ψ : MulChar F R) (a b : Fˣ) :
    ∑ x, χ x * ψ (a - b * x) = χ ↑b⁻¹ * ((χ * ψ) a * jacobiSum χ ψ) := by
  rw [sum_mul_apply_sub_mul_eq, sum_mul_apply_sub_eq_mul_jacobiSum]

/-- **The translated Jacobi sum.** For a unit `a`, `∑ u, χ u ψ (u + a) = ψ(a) χ(-a) J(χ, ψ)`. -/
theorem sum_mul_apply_add_eq_mul_jacobiSum (χ ψ : MulChar F R) (a : Fˣ) :
    ∑ u, χ u * ψ (u + a) = ψ a * χ (-(a : F)) * jacobiSum χ ψ := by
  -- This is `sum_mul_apply_sub_mul_eq_mul_jacobiSum` at `b = -1`.
  have h := sum_mul_apply_sub_mul_eq_mul_jacobiSum χ ψ a (-1)
  simp only [inv_neg, inv_one, Units.val_neg, Units.val_one, neg_one_mul, sub_neg_eq_add,
    mul_apply] at h
  simp_rw [add_comm _ (a : F)]
  rw [h, neg_eq_neg_one_mul (a : F), map_mul]
  ring

/-- **The Jacobi sum at `c = 0`.** With values in a domain, `∑ x, χ x ψ (-x)` is `χ(-1) #Fˣ` if
`χ ψ = 1` and zero otherwise. -/
theorem sum_mul_apply_neg_eq_ite [IsDomain R] (χ ψ : MulChar F R) [Decidable (χ * ψ = 1)] :
    ∑ x, χ x * ψ (-x) = if χ * ψ = 1 then χ (-1) * (Nat.card Fˣ : R) else 0 := by
  have h (x : F) : χ x * ψ (-x) = ψ (-1) * (χ * ψ) x := by
    rw [neg_eq_neg_one_mul x, map_mul, mul_apply]
    ring
  simp_rw [h, ← mul_sum]
  split_ifs with hχψ
  · classical
    rw [hχψ, sum_one_eq_card_units, Nat.card_eq_fintype_card]
    -- `χ(-1) ψ(-1) = 1` and `ψ(-1) ^ 2 = 1` give `ψ(-1) = χ(-1)`.
    have h1 : χ (-1) * ψ (-1) = 1 := by rw [← mul_apply, hχψ, one_apply isUnit_one.neg]
    congr 1
    linear_combination (-ψ (-1)) * h1 + χ (-1) * ψ.apply_neg_one_mul_self
  · rw [sum_eq_zero_of_ne_one hχψ, mul_zero]

/-- The Jacobi sum of `χ` and the trivial character is the sum of `χ` over the `x` with `1 - x` a
unit. -/
theorem jacobiSum_one_right [DecidablePred (IsUnit : F → Prop)] (χ : MulChar F R) :
    jacobiSum χ 1 = ∑ x with IsUnit (1 - x), χ x := by
  rw [jacobiSum, sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : IsUnit (1 - x)
  · simp [one_apply hx, hx]
  · simp [hx]

section Field

variable {F R : Type*} [Field F] [Fintype F] [CommRing R] [IsDomain R]

/-- **The autocorrelation of a nontrivial character.** On a finite field, for a nontrivial
character `χ` with values in a domain and distinct shifts `b ≠ c`,
`∑ x, χ (x + b) χ⁻¹ (x + c) = -1`. -/
theorem sum_apply_add_mul_inv_apply_add_of_ne {χ : MulChar F R} (hχ : χ ≠ 1) {b c : F}
    (hbc : b ≠ c) : ∑ x, χ (x + b) * χ⁻¹ (x + c) = -1 := by
  -- Shifting `x` by `b` gives the translated Jacobi sum of `χ` and `χ⁻¹` at `a = c - b`.
  set a : Fˣ := Units.mk0 (c - b) (sub_ne_zero.mpr hbc.symm)
  have h : ∑ x, χ (x + b) * χ⁻¹ (x + c) = ∑ u, χ u * χ⁻¹ (u + a) :=
    Fintype.sum_equiv (Equiv.addRight b) _ _ fun x ↦ by
      rw [Equiv.coe_addRight, Units.val_mk0, add_add_sub_cancel]
  rw [h, sum_mul_apply_add_eq_mul_jacobiSum, jacobiSum_nontrivial_inv hχ,
    neg_eq_neg_one_mul (a : F), map_mul, inv_apply']
  have h1 : χ (a : F)⁻¹ * χ a = 1 := by rw [← map_mul, inv_mul_cancel₀ a.ne_zero, map_one]
  linear_combination (-(χ (-1) * χ (-1))) * h1 - χ.apply_neg_one_mul_self

/-- **The autocorrelation of a nontrivial character**, on and off the diagonal. On a finite field
with `q` elements, for a nontrivial character `χ` with values in a domain,
`∑ x, χ (x + b) χ⁻¹ (x + c)` is `q - 1` if `b = c` and `-1` otherwise. -/
theorem sum_apply_add_mul_inv_apply_add [DecidableEq F] {χ : MulChar F R} (hχ : χ ≠ 1)
    (b c : F) :
    ∑ x, χ (x + b) * χ⁻¹ (x + c) = if b = c then (Fintype.card F : R) - 1 else -1 := by
  split_ifs with hbc
  · subst hbc
    -- On the diagonal the summand is the trivial character at `x + b`.
    have h : ∑ x, χ (x + b) * χ⁻¹ (x + b) = ∑ y, (1 : MulChar F R) y :=
      Fintype.sum_equiv (Equiv.addRight b) _ _ fun x ↦ by
        rw [← mul_apply, mul_inv_cancel, Equiv.coe_addRight]
    rw [h, sum_one_eq_card_units, Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  · exact sum_apply_add_mul_inv_apply_add_of_ne hχ hbc

end Field

end MulChar

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.Algebra.Group.Units.PowEq
import TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom

/-!
# The number of solutions of `y ^ d = a` in a finite group with zero

Let `F` be a finite group with zero whose units form a cyclic group, for instance a finite field.
Let `F` have `q` elements, let `d ≠ 0`, and write `d' = gcd(q - 1, d)`. A nonzero `a ∈ F` has
`d'` roots of `y ^ d = a` if `a ^ ((q - 1) / d') = 1`, and none otherwise; the equation
`y ^ d = 0` has the single root `0`. Summed over `x`, this counts the points of `y ^ d = g(x)`
for every function `g` from a finite type to `F`:
`#{(x, y) : y ^ d = g(x)} = #{x : g(x) = 0} + d' · #{x : g(x) ^ ((q - 1) / d') = 1}`.

For a finite field `F` and `g = f` a polynomial, this reduces Stepanov's count of the points of
`y ^ d = f(x)` to the size of `{x : f(x) ^ ((q - 1) / d') = 1}`, which the auxiliary polynomial
bounds.

## Main results

* `TauCeti.natCard_pow_eq_of_ne_zero`: the number of roots of `y ^ d = a` for `a ≠ 0`.
* `TauCeti.card_filter_pow_eq_eq_card_filter_zero_add_mul`: the number of points of
  `y ^ d = g(x)`.
* `TauCeti.card_filter_units_pow_eq_one`: exactly `gcd(q - 1, c)` units satisfy `a ^ c = 1`.
* `TauCeti.sum_card_filter_mul_pow_eq_one`: summed over the units `a`, the sizes of the sets
  `{x : (a * g(x)) ^ c = 1}` add up to `gcd(q - 1, c) · #{x : g(x) ≠ 0}`.

## Implementation notes

The roots of `y ^ d = a` with `a ≠ 0` are units (`Units.natCard_pow_eq_val`), and the unit group
`Fˣ` is cyclic of order `q - 1`, so `IsCyclic.natCard_pow_eq` counts them.

## References

* W. M. Schmidt, *Equations over Finite Fields: An Elementary Approach*, Lecture Notes in
  Mathematics 536, Springer (1976), Chapter I.
-/

public section

open Finset

namespace TauCeti

variable {F : Type*} [GroupWithZero F] [IsCyclic Fˣ]

/-- **The number of `d`-th roots of a nonzero element.** Let `F` be a finite group with zero whose
units form a cyclic group, for instance a finite field. Let `F` have `q` elements, and let
`d ≠ 0`. A nonzero `a` has `gcd(q - 1, d)` roots of `y ^ d = a` if
`a ^ ((q - 1) / gcd(q - 1, d)) = 1`, and no root otherwise. -/
theorem natCard_pow_eq_of_ne_zero [Finite F] [DecidableEq F] {d : ℕ} (hd : d ≠ 0) {a : F}
    (ha : a ≠ 0) :
    Nat.card {y : F // y ^ d = a} =
      if a ^ ((Nat.card F - 1) / (Nat.card F - 1).gcd d) = 1 then (Nat.card F - 1).gcd d
      else 0 := by
  lift a to Fˣ using IsUnit.mk0 a ha
  rw [Units.natCard_pow_eq_val hd, IsCyclic.natCard_pow_eq, Nat.card_units]
  exact if_congr (by rw [← Units.val_pow_eq_pow_val, Units.val_eq_one]) rfl rfl

/-- If the units of a finite group with zero are cyclic and `n ∣ #F - 1`, then exactly
`n` elements of `F` are `n`-th roots of unity. -/
theorem ncard_pow_eq_one [Finite F] {n : ℕ}
    (hn : n ∣ Nat.card F - 1) : {y : F | y ^ n = 1}.ncard = n := by
  classical
  have hn0 := Nat.pos_of_dvd_of_pos hn (Nat.sub_pos_of_lt Finite.one_lt_card)
  rw [← Nat.card_coe_set_eq]
  refine (natCard_pow_eq_of_ne_zero hn0.ne' (one_ne_zero : (1 : F) ≠ 0)).trans ?_
  rw [Nat.gcd_eq_right hn, one_pow, ite_eq_left rfl]

/-- **The number of points of `y ^ d = g(x)`.** Let `F` be a finite group with zero whose units
form a cyclic group, for instance a finite field. Let `F` have `q` elements, let `d ≠ 0`, and
write `d' = gcd(q - 1, d)`. For every function `g : α → F` on a finite type `α`, the number of
pairs `(x, y)` with `y ^ d = g(x)` is `#{x : g(x) = 0} + d' · #{x : g(x) ^ ((q - 1) / d') = 1}`.
-/
theorem card_filter_pow_eq_eq_card_filter_zero_add_mul {α : Type*} [Fintype α] [Fintype F]
    [DecidableEq F] {d : ℕ} (hd : d ≠ 0) (g : α → F) :
    #{z : α × F | z.2 ^ d = g z.1} = #{x | g x = 0} + (Nat.card F - 1).gcd d *
      #{x | g x ^ ((Nat.card F - 1) / (Nat.card F - 1).gcd d) = 1} := by
  have hq : 0 < Nat.card F - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  have hk : (Nat.card F - 1) / (Nat.card F - 1).gcd d ≠ 0 :=
    (Nat.div_pos (Nat.gcd_le_left d hq) (Nat.gcd_pos_of_pos_left d hq)).ne'
  have hfiber (x : α) : #{y | y ^ d = g x} = (if g x = 0 then 1 else 0) + (Nat.card F - 1).gcd d *
      if g x ^ ((Nat.card F - 1) / (Nat.card F - 1).gcd d) = 1 then 1 else 0 := by
    by_cases hx : g x = 0
    · simp only [hx, zero_pow hk, zero_ne_one, ↓reduceIte, mul_zero, add_zero]
      exact card_eq_one.mpr ⟨0, by ext y; simp [pow_eq_zero_iff hd]⟩
    · rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, natCard_pow_eq_of_ne_zero hd hx]
      simp only [hx, ↓reduceIte, zero_add, mul_ite, mul_one, mul_zero]
  rw [card_filter, Fintype.sum_prod_type]
  simp_rw [← card_filter, hfiber, sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id]

/-- **The number of `c`-th roots of unity.** Let `F` be a finite group with zero whose units form
a cyclic group, for instance a finite field, and let `F` have `q` elements. Then exactly
`gcd(q - 1, c)` units `a` satisfy `a ^ c = 1`. -/
theorem card_filter_units_pow_eq_one [Fintype F] [DecidableEq F] (c : ℕ) :
    #{a : Fˣ | a ^ c = 1} = (Nat.card F - 1).gcd c := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, IsCyclic.natCard_pow_eq,
    Nat.card_units]
  simp

/-- **Rescaling the values of a function by the units.** Let `F` be a finite group with zero whose
units form a cyclic group, for instance a finite field. Let `F` have `q` elements, and let `c ≠ 0`.
For every function `g : α → F` on a finite type `α`,
`∑_{a ∈ Fˣ} #{x : (a * g(x)) ^ c = 1} = gcd(q - 1, c) · #{x : g(x) ≠ 0}`: each `x` with
`g(x) ≠ 0` is counted by `gcd(q - 1, c)` units `a`, and each `x` with `g(x) = 0` by none. -/
theorem sum_card_filter_mul_pow_eq_one {α : Type*} [Fintype α] [Fintype F] [DecidableEq F]
    {c : ℕ} (hc : c ≠ 0) (g : α → F) :
    ∑ a : Fˣ, #{x | ((a : F) * g x) ^ c = 1} = (Nat.card F - 1).gcd c * #{x | g x ≠ 0} := by
  have hfiber (x : α) : #{a : Fˣ | ((a : F) * g x) ^ c = 1} =
      if g x ≠ 0 then (Nat.card F - 1).gcd c else 0 := by
    split_ifs with hx
    · -- Translating by the unit `g x` matches these units with the roots of `y ^ c = 1` in `Fˣ`.
      let u : Fˣ := Units.mk0 (g x) hx
      have hu (a : Fˣ) : ((a : F) * g x) ^ c = 1 ↔ (a * u) ^ c = 1 := by
        simp [u, ← Units.val_eq_one]
      simp_rw [hu, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      have he : Nat.card {a : Fˣ // (a * u) ^ c = 1} = Nat.card {y : Fˣ // y ^ c = 1} :=
        Nat.card_congr ((Equiv.mulRight u).subtypeEquiv fun _ ↦ Iff.rfl)
      rw [he, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter_units_pow_eq_one]
    · simp [not_not.mp hx, zero_pow hc]
  simp_rw [card_filter]
  rw [sum_comm]
  simp_rw [← card_filter, hfiber, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
  rw [mul_comm]

end TauCeti

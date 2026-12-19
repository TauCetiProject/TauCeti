/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.FieldTheory.Finite.Basic

/-!
# The power `x ^ (q - 1)` in a finite field

In a finite field with `q` elements, `x ^ (q - 1)` is `1` for `x ≠ 0` and `0` for `x = 0`; this is
the shape of Mathlib's `ZMod.pow_card_sub_one` for an arbitrary finite field.

## Main results

* `FiniteField.pow_card_sub_one`: `x ^ (q - 1) = if x ≠ 0 then 1 else 0` in a finite field.

## References

* Adapted from B. Braams, `lean-POLY`, file `POLY/FiniteField/ChevalleyWarning.lean`,
  <https://github.com/bjbraams/lean-POLY>.
-/

public section

/-- In a finite field with `q` elements, `x ^ (q - 1)` is `1` for `x ≠ 0` and `0` for `x = 0`. -/
theorem FiniteField.pow_card_sub_one {K : Type*} [GroupWithZero K] [Fintype K] [DecidableEq K]
    (x : K) :
    x ^ (Fintype.card K - 1) = if x ≠ 0 then 1 else 0 := by
  split_ifs with hx
  · exact FiniteField.pow_card_sub_one_eq_one x hx
  · have := Fintype.one_lt_card (α := K)
    rw [not_not.mp hx, zero_pow (by omega)]

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin

/-!
# Sums over the splits of a tuple

A tuple `b : Fin i → C` splits after its first `p` entries, for `p : Fin (i + 1)`, into the tuple of
the first `p` entries and the tuple of the remaining `i - p`. A sum over these splits whose terms
vanish unless one of the two parts is empty has a single term, in which the other part is `b`. The
lengths `p` and `i - p` of the parts depend on the split, so the terms are given by a function of a
length and a tuple of that length.

`TauCeti.sum_ite_val_eq` in `TauCeti.Data.Fin.Basic` evaluates sums against the indicator of an
index value when the terms are values of a family on `Fin n`.

## Main results

* `TauCeti.sum_ite_sub_val_eq_zero`: the sum over the splits with empty second part.
* `TauCeti.sum_ite_val_eq_zero`: the sum over the splits with empty first part.
-/

public section

namespace TauCeti

variable {C Y : Type*} [AddCommMonoid Y]

/-- Of the splits of a tuple of length `i`, only the one after all its entries has an empty second
part: a sum of terms in the first part which vanish unless the second part is empty is the term of
the whole tuple. -/
theorem sum_ite_sub_val_eq_zero (g : (p : ℕ) → (Fin p → C) → Y) (i : ℕ) (b : Fin i → C) :
    ∑ p : Fin (i + 1), (if i - (p : ℕ) = 0 then g p (fun l => b ⟨l, by omega⟩) else 0) = g i b := by
  rw [Fintype.sum_eq_single (Fin.last i) fun p hp =>
      ite_eq_right (by have := Fin.val_lt_last hp; omega), ite_eq_left (by simp)]
  -- The value of `Fin.last i` is `i` by definition, and `fun l => b ⟨l, _⟩` is `b` by eta.
  rfl

/-- Of the splits of a tuple of length `i`, only the one before all its entries has an empty first
part: a sum of terms in the second part which vanish unless the first part is empty is the term of
the whole tuple. -/
theorem sum_ite_val_eq_zero (g : (p : ℕ) → (Fin p → C) → Y) (i : ℕ) (b : Fin i → C) :
    ∑ p : Fin (i + 1), (if (p : ℕ) = 0 then g (i - p) (fun l => b ⟨p + l, by omega⟩) else 0) =
      g i b := by
  rw [Fintype.sum_eq_single 0 fun p hp => ite_eq_right (Fin.val_ne_zero_iff.mpr hp),
    ite_eq_left (Fin.val_zero _)]
  exact congrArg (g i) (funext fun l => congrArg b (Fin.ext (Nat.zero_add _)))

end TauCeti

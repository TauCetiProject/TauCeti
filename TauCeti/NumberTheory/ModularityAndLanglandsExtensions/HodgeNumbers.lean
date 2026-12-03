/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Nodup

/-!
# Predicted Hodge–Tate weights in genus two

For a Siegel weight `(k, r)`, `hodgeNumbers` records the four predicted Hodge–Tate
weights as a list of integers, with repetitions retained. Using Mathlib list
infrastructure, `hodgeNumbers_nodup_iff` characterizes when they are distinct and
`hodgeNumbers_two` computes the list at `r = 2`. These are numerical results and
do not assert the existence of a Hodge–Tate realization.

## References

* V. Pilloni, *Higher coherent cohomology and p-adic modular forms of singular weights*,
  Remark 5.3.2.
-/

namespace TauCeti.ModularityAndLanglandsExtensions

/-- The four predicted Hodge–Tate weights for the Siegel weight `(k, r)` in
Pilloni, Remark 5.3.2, with the cyclotomic character of weight `-1`. -/
public def hodgeNumbers (k : ℕ) (r : ℤ) : List ℤ :=
  [0, r - 2, r + k - 1, (k : ℤ) + 2 * r - 3]

/-- The entries of `hodgeNumbers k r` in the order of Pilloni, Remark 5.3.2. -/
@[simp] public theorem hodgeNumbers_apply (k : ℕ) (r : ℤ) :
    hodgeNumbers k r = [0, r - 2, r + k - 1, (k : ℤ) + 2 * r - 3] :=
  hodgeNumbers.eq_def k r

/-- The list `hodgeNumbers k r` has four entries, counted with repetition. -/
@[simp↓] public theorem hodgeNumbers_length (k : ℕ) (r : ℤ) : (hodgeNumbers k r).length = 4 := by
  simp only [hodgeNumbers_apply, List.length_cons, List.length_nil]

/-- The entries of `hodgeNumbers k r` are distinct exactly when `r ≠ 2`,
`(k : ℤ) + r ≠ 1`, and `(k : ℤ) + 2 * r ≠ 3`. -/
@[simp↓] public theorem hodgeNumbers_nodup_iff (k : ℕ) (r : ℤ) :
    (hodgeNumbers k r).Nodup ↔ r ≠ 2 ∧ (k : ℤ) + r ≠ 1 ∧ (k : ℤ) + 2 * r ≠ 3 := by
  simp only [hodgeNumbers_apply, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false,
    not_or, not_false_eq_true, List.nodup_nil, and_true]
  omega

/-- At `r = 2`, the list `hodgeNumbers k 2` repeats `0` and `(k : ℤ) + 1` twice each. -/
@[simp↓] public theorem hodgeNumbers_two (k : ℕ) :
    hodgeNumbers k 2 = [0, 0, (k : ℤ) + 1, (k : ℤ) + 1] := by
  have h₁ : 2 + (k : ℤ) - 1 = k + 1 := by omega
  have h₂ : (k : ℤ) + 2 * 2 - 3 = k + 1 := by omega
  rw [hodgeNumbers_apply, Int.sub_self, h₁, h₂]

end TauCeti.ModularityAndLanglandsExtensions

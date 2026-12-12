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

For a Siegel weight `(k, r)`, `hodgeTateWeights` records the four predicted Hodge–Tate
weights as a list of integers, with repetitions retained. Using Mathlib list
infrastructure, `mem_hodgeTateWeights_iff` identifies the weights that occur,
`hodgeTateWeights_nodup_iff` characterizes when they are distinct, and `hodgeTateWeights_two`
computes the list at `r = 2`. These are numerical results and do not assert the
existence of a Hodge–Tate realization.

## References

* V. Pilloni, *Higher coherent cohomology and p-adic modular forms of singular weights*,
  Remark 5.3.2.
-/

namespace TauCeti.SiegelModularForm

/-- The four predicted Hodge–Tate weights for the Siegel weight `(k, r)` in
Pilloni, Remark 5.3.2, with the cyclotomic character of weight `-1`. -/
public def hodgeTateWeights (k : ℕ) (r : ℤ) : List ℤ :=
  [0, r - 2, r + k - 1, (k : ℤ) + 2 * r - 3]

/-- The computation rule for `hodgeTateWeights k r`, with entries in the order of Pilloni,
Remark 5.3.2. Open the `TauCeti.SiegelModularForm` scope to enable this expansion in `simp`. -/
public theorem hodgeTateWeights_def (k : ℕ) (r : ℤ) :
    hodgeTateWeights k r = [0, r - 2, r + k - 1, (k : ℤ) + 2 * r - 3] :=
  hodgeTateWeights.eq_def k r

attribute [scoped simp] hodgeTateWeights_def

/-- An integer occurs in `hodgeTateWeights k r` exactly when it is one of the four predicted
Hodge–Tate weights. -/
@[simp] public theorem mem_hodgeTateWeights_iff {k : ℕ} {r x : ℤ} :
    x ∈ hodgeTateWeights k r ↔ x = 0 ∨ x = r - 2 ∨ x = r + k - 1 ∨ x = (k : ℤ) + 2 * r - 3 := by
  simp only [hodgeTateWeights_def, List.mem_cons, List.mem_nil_iff, or_false]

/-- The list `hodgeTateWeights k r` has four entries, counted with repetition. -/
@[simp] public theorem hodgeTateWeights_length (k : ℕ) (r : ℤ) :
    (hodgeTateWeights k r).length = 4 := by
  simp only [hodgeTateWeights_def, List.length_cons, List.length_nil]

/-- The entries of `hodgeTateWeights k r` are distinct exactly when `r ≠ 2`,
`(k : ℤ) + r ≠ 1`, and `(k : ℤ) + 2 * r ≠ 3`. -/
@[simp] public theorem hodgeTateWeights_nodup_iff (k : ℕ) (r : ℤ) :
    (hodgeTateWeights k r).Nodup ↔ r ≠ 2 ∧ (k : ℤ) + r ≠ 1 ∧ (k : ℤ) + 2 * r ≠ 3 := by
  simp only [hodgeTateWeights_def, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false,
    not_or, not_false_eq_true, List.nodup_nil, and_true]
  omega

/-- At `r = 2`, the list `hodgeTateWeights k 2` repeats `0` and `(k : ℤ) + 1` twice each. -/
@[simp] public theorem hodgeTateWeights_two (k : ℕ) :
    hodgeTateWeights k 2 = [0, 0, (k : ℤ) + 1, (k : ℤ) + 1] := by
  simp only [hodgeTateWeights_def, List.cons.injEq, true_and, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> omega

end TauCeti.SiegelModularForm

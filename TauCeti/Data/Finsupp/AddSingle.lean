/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Finsupp

/-!
# Two decompositions of a finitely supported function with a single-coordinate summand

If `f + single i a = g + single j b` for two different indices `i` and `j`, then both sides are
`h + single i a + single j b` for one function `h`.

## Main results

* `Finsupp.exists_eq_add_single_of_add_single_eq`: the existence of `h`.
-/

public section

namespace Finsupp

/-- If `f + single i a = g + single j b` with `i ≠ j`, then `f` is `h + single j b` and `g` is
`h + single i a` for one function `h`. -/
theorem exists_eq_add_single_of_add_single_eq {ι M : Type*} [AddZeroClass M] {f g : ι →₀ M}
    {i j : ι} {a b : M} (hij : i ≠ j) (h : f + single i a = g + single j b) :
    ∃ k, f = k + single j b ∧ g = k + single i a := by
  classical
  have h' (l : ι) : f l + single i a l = g l + single j b l := by
    rw [← add_apply, h, add_apply]
  refine ⟨f.update j (g j), Finsupp.ext fun l => ?_, Finsupp.ext fun l => ?_⟩ <;>
    rw [add_apply, update_apply] <;> have hl := h' l <;> split_ifs with hlj
  · subst hlj
    simpa [single_eq_of_ne hij.symm] using hl
  · simp [single_eq_of_ne hlj]
  · subst hlj
    simp [single_eq_of_ne hij.symm]
  · simpa [single_eq_of_ne hlj] using hl.symm

end Finsupp

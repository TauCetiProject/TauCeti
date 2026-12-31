/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coxeter.Length

/-!
# Splitting off a simple reflection

Every element `w ≠ 1` of a Coxeter group is a product `sᵢ v` with `ℓ w = ℓ v + 1`. This is the step
of an induction on the length by left multiplication with simple reflections.

## Main results

* `CoxeterSystem.exists_eq_simple_mul`: the factorization, for a left descent `i` of `w`.
-/

public section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Every `w ≠ 1` is a product `sᵢ v` with `ℓ w = ℓ v + 1`, and then `i` is not a left descent
of `v`. -/
theorem exists_eq_simple_mul {w : W} (hw : w ≠ 1) :
    ∃ i v, w = cs.simple i * v ∧ cs.length w = cs.length v + 1 ∧ ¬ cs.IsLeftDescent v i := by
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hw
  exact ⟨i, cs.simple i * w, by simp, (cs.isLeftDescent_iff.mp hi).symm,
    cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hi⟩

end CoxeterSystem

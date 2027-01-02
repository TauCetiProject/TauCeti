/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.EReal.Module

/-!
# Checks of the actions of `ℝ≥0` and `ℝ≥0∞` on `EReal`

* The action of `ℝ≥0∞` on `EReal` is not a module structure: `∞ • (1 + (-1)) = 0`, while
  `∞ • 1 + ∞ • (-1) = ⊥`. So the hypothesis of `EReal.ennreal_smul_add` cannot be removed.
* The action of `ℝ≥0` in the module structure of `EReal` is the restriction of the action of `ℝ≥0∞`
  which Mathlib defines, so `ENNReal.smul_def` applies to it.
-/

public section

open scoped ENNReal NNReal

namespace TauCeti.Examples.EReal

/-- The action of `∞` on `1 + (-1)` gives `0`. -/
theorem top_smul_one_add_neg_one : (∞ : ℝ≥0∞) • ((1 : EReal) + -1) = 0 := by
  have h : (1 : EReal) + -1 = 0 := by
    rw [← EReal.coe_one, ← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
  rw [h, smul_zero]

/-- The sum of the actions of `∞` on `1` and on `-1` is `⊥`. -/
theorem top_smul_one_add_top_smul_neg_one :
    (∞ : ℝ≥0∞) • (1 : EReal) + (∞ : ℝ≥0∞) • (-1 : EReal) = ⊥ := by
  simp [EReal.ennreal_smul_def]

/-- An infinite scalar does not distribute over the sums of extended real numbers. -/
theorem not_forall_top_smul_add :
    ¬ ∀ x y : EReal, (∞ : ℝ≥0∞) • (x + y) = (∞ : ℝ≥0∞) • x + (∞ : ℝ≥0∞) • y := fun h ↦ by
  simpa [top_smul_one_add_neg_one, top_smul_one_add_top_smul_neg_one] using h 1 (-1)

example (c : ℝ≥0) (x : EReal) : c • x = (c : ℝ≥0∞) • x := ENNReal.smul_def c x

end TauCeti.Examples.EReal

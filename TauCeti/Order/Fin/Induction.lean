/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Induction on ordered pairs and tuples indexed by `Fin`

`Fin.le_induction_castSucc` proves a property of all pairs `i ≤ j` in `Fin (n + 1)` from the
reflexive pairs `i ≤ i` and the step from `i ≤ k.castSucc` to `i ≤ k.succ`, which adds one
consecutive step to the right end. It is the shape of induction used for the arrows `i ⟶ j` of a
string of `n` composable arrows, built up one consecutive arrow at a time.

`Fin.tail_init_induction_on` proves a property of nonempty tuples by treating tuples with equal
endpoints directly and otherwise dropping the first or the last entry.
-/

public section

namespace Fin

/-- Induction over the pairs `i ≤ j` in `Fin (n + 1)`: a property of the reflexive pairs that
passes from `i ≤ k.castSucc` to `i ≤ k.succ` holds for every pair `i ≤ j`. -/
theorem le_induction_castSucc {n : ℕ} {P : ∀ i j : Fin (n + 1), i ≤ j → Prop}
    (refl : ∀ i, P i i le_rfl)
    (succ : ∀ i (k : Fin n) (hik : i ≤ k.castSucc), P i k.castSucc hik →
      P i k.succ (hik.trans k.castSucc_le_succ))
    (i j : Fin (n + 1)) (hij : i ≤ j) : P i j hij := by
  induction j using Fin.induction with
  | zero => obtain rfl := Fin.le_zero_iff.1 hij; exact refl 0
  | succ k ih =>
    by_cases hik : i ≤ k.castSucc
    · exact succ i k hik (ih hik)
    · obtain rfl : i = k.succ := le_antisymm hij (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 hik))
      exact refl _

/-- Induction on nonempty tuples. The case of equal first and last entries includes singletons.
When the entries at the two ends differ, the induction hypotheses apply to both `Fin.tail x`
and `Fin.init x`. -/
@[elab_as_elim] theorem tail_init_induction_on {α : Type*}
    {motive : (m : ℕ) → (Fin (m + 1) → α) → Prop} (m : ℕ) (x : Fin (m + 1) → α)
    (same : ∀ m (x : Fin (m + 1) → α), x (Fin.last m) = x 0 → motive m x)
    (step : ∀ m (x : Fin (m + 2) → α), x 0 ≠ x (Fin.last (m + 1)) →
      motive m (Fin.tail x) → motive m (Fin.init x) → motive (m + 1) x) :
    motive m x := by
  induction m with
  | zero => exact same 0 x (congrArg x Fin.last_zero)
  | succ m ih =>
    by_cases h : x 0 = x (Fin.last (m + 1))
    · exact same _ x h.symm
    · exact step m x h (ih _) (ih _)

end Fin

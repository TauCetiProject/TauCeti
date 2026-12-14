/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Data.Nat.Init

/-!
# Evaluation along natural-number recursion

A coherent family of maps has the same value after any number of successor transitions.
-/

public section

namespace Nat

/-- Applying a coherent family of maps after recursion to a later stage gives the value
at the original stage. -/
theorem apply_leRecOn_eq {X : ℕ → Sort*} {Y : Sort*}
    {f : ∀ n, X n → X (n + 1)} (g : ∀ n, X n → Y)
    (hcomp : ∀ n x, g (n + 1) (f n x) = g n x)
    {n m : ℕ} (hnm : n ≤ m) (x : X n) :
    g m (leRecOn hnm (f _) x) = g n x := by
  induction m, hnm using Nat.le_induction with
  | base => rw [Nat.leRecOn_self]
  | succ m hnm ih => rw [Nat.leRecOn_succ hnm, hcomp, ih]

end Nat

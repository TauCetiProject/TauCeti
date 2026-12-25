/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Data.Nat.Init
public import Mathlib.Basic.ExistsUnique

/-!
# Natural-number recursion

A coherent family of maps has the same value after any number of successor transitions.

A sequence is determined by a triangular system of conditions, in which the condition on the term
of index `k` involves only the earlier terms and has exactly one solution once they satisfy their
own conditions (`Nat.existsUnique_forall_of_existsUnique`). This is the form of the recursive
solution of equations coefficient by coefficient.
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

/-- A sequence is determined by a triangular system of conditions: if the condition `P k s x` on
the term `x` of index `k` depends only on the terms of `s` of index below `k`, and has exactly one
solution whenever those earlier terms satisfy their conditions, then exactly one sequence
satisfies all conditions. -/
theorem existsUnique_forall_of_existsUnique {α : Type*} [Nonempty α]
    (P : ℕ → (ℕ → α) → α → Prop)
    (hP : ∀ k f g x, (∀ j < k, f j = g j) → (P k f x ↔ P k g x))
    (h : ∀ k f, (∀ j < k, P j f (f j)) → ∃! x, P k f x) :
    ∃! s : ℕ → α, ∀ k, P k s (s k) := by
  let s : ℕ → α := Nat.strongRec fun k ih ↦ Classical.epsilon
    (P k fun j ↦ if hj : j < k then ih j hj else Classical.ofNonempty)
  have hs (k : ℕ) : s k = Classical.epsilon
      (P k fun j ↦ if j < k then s j else Classical.ofNonempty) := by
    simp only [s]
    rw [Nat.strongRec_eq]
    simp only [dite_eq_ite]
  have hgood (k : ℕ) : P k s (s k) := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have hf : ∀ j < k, (if j < k then s j else Classical.ofNonempty) = s j := by
        intro j hj
        simp [hj]
      have hpre : ∀ j < k, P j (fun i ↦ if i < k then s i else Classical.ofNonempty)
          (if j < k then s j else Classical.ofNonempty) := fun j hj ↦ by
        rw [hf j hj]
        exact (hP j _ s _ fun i hi ↦ hf i (Nat.lt_trans hi hj)).2 (ih j hj)
      obtain ⟨x, hx, -⟩ := h k _ hpre
      have := Classical.epsilon_spec ⟨x, hx⟩
      rw [← hs k] at this
      exact (hP k _ s _ hf).1 this
  refine ⟨s, hgood, fun t ht ↦ funext fun k ↦ ?_⟩
  induction k using Nat.strong_induction_on with
  | _ k ih => exact (h k s fun j _ ↦ hgood j).unique ((hP k t s _ ih).1 (ht k)) (hgood k)

end Nat

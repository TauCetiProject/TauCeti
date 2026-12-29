/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Fin.Tuple.Basic

/-!
# Reconstructing a chain from overlapping tuples

A sequence of pairs `(s i, t i)` with `t (i + 1) = s i` determines a chain of vertices.
The vertices may be enumerated from `t 0` or in reverse order from `s (Fin.last n)`.
-/

public section

namespace Fin

variable {α : Sort*} {n : ℕ}

/-- If the tail of `t` agrees with the initial segment of `s`, there is a tuple with tail `s`
and initial segment `t`. -/
theorem exists_eq_tail_eq_init_of_tail_eq_init {s t : Fin (n + 1) → α}
    (hst : tail t = init s) : ∃ x : Fin (n + 2) → α, s = tail x ∧ t = init x :=
  ⟨cons (t 0) s, by simp, by rw [init_cons, ← hst, cons_self_tail]⟩

/-- Reversing the reconstructed tuple presents each pair in source-to-target order,
with the pairs themselves indexed from the end of the chain. -/
theorem exists_eq_rev_castSucc_eq_rev_succ_of_chain (s t : Fin (n + 1) → α)
    (hst : ∀ j : Fin n, t j.succ = s j.castSucc) :
    ∃ X : Fin (n + 2) → α, s = (fun i ↦ X i.rev.castSucc) ∧ t = fun i ↦ X i.rev.succ := by
  obtain ⟨X, rfl, rfl⟩ :=
    Fin.exists_eq_tail_eq_init_of_tail_eq_init (s := s) (t := t) (funext hst)
  exact ⟨X ∘ Fin.rev, funext fun i ↦ by simp [Fin.rev_castSucc, Fin.tail_def],
    funext fun i ↦ by simp [Fin.rev_succ, Fin.init_def]⟩

end Fin

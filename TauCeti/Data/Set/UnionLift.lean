/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Function
import Mathlib.Data.Nat.Find

/-!
# Gluing functions along an increasing sequence of sets

Functions `u n` on an increasing sequence of sets `s n`, each extending the previous one, glue to
one function (`TauCeti.exists_forall_eqOn_of_monotone`). Mathlib's `Set.iUnionLift` glues functions
defined on the subtypes of the sets and returns a function on the subtype of their union; here all
functions are defined on the whole type and agreement is expressed by `Set.EqOn`.
-/

public section

open Set

namespace TauCeti

/-- **Gluing along an increasing sequence of sets.** If `s 0 ⊆ s 1 ⊆ ⋯` and `u (n + 1)` agrees with
`u n` on `s n` for every `n`, then a single function agrees with `u n` on `s n` for every `n`. -/
theorem exists_forall_eqOn_of_monotone {α β : Type*} {s : ℕ → Set α} (hs : Monotone s)
    {u : ℕ → α → β} (hu : ∀ n, EqOn (u (n + 1)) (u n) (s n)) :
    ∃ g : α → β, ∀ n, EqOn g (u n) (s n) := by
  classical
  have h {m n : ℕ} (hmn : m ≤ n) : EqOn (u n) (u m) (s m) := by
    induction n, hmn using Nat.le_induction with
    | base => exact fun _ _ ↦ rfl
    | succ n hn ih => exact fun x hx ↦ (hu n (hs hn hx)).trans (ih hx)
  -- At a point of the union, take the function of the first set that contains the point.
  refine ⟨fun x ↦ if hx : ∃ n, x ∈ s n then u (Nat.find hx) x else u 0 x, fun n x hx ↦ ?_⟩
  have hx' : ∃ n, x ∈ s n := ⟨n, hx⟩
  exact (dite_eq_left hx').trans (h (Nat.find_min' hx' hx) (Nat.find_spec hx')).symm

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Function

/-!
# Gluing functions along a family of sets

Functions `u i` on a nonempty family of sets `s i`, any two of which agree on the intersection of
their sets, glue to one function (`TauCeti.exists_forall_eqOn_of_eqOn_inter`). In particular,
functions `u n` on an increasing sequence of sets `s n`, each extending the previous one, glue to
one function (`TauCeti.exists_forall_eqOn_of_monotone`). Mathlib's `Set.iUnionLift` glues functions
defined on the subtypes of the sets and returns a function on the subtype of their union; here all
functions are defined on the whole type and agreement is expressed by `Set.EqOn`.
-/

public section

open Set

namespace TauCeti

/-- **Gluing along a family of sets.** If the functions `u i` on the members `s i` of a nonempty
family of sets agree on the intersections `s i ∩ s j`, then a single function agrees with `u i` on
`s i` for every `i`. -/
theorem exists_forall_eqOn_of_eqOn_inter {ι : Sort*} {α β : Type*} [Nonempty ι] {s : ι → Set α}
    {u : ι → α → β} (h : ∀ i j, EqOn (u i) (u j) (s i ∩ s j)) :
    ∃ g : α → β, ∀ i, EqOn g (u i) (s i) :=
  -- At a point of the union, take the function of some set that contains the point.
  ⟨fun x ↦ u (Classical.epsilon (x ∈ s ·)) x, fun i _ hx ↦
    h _ i ⟨Classical.epsilon_spec (p := (_ ∈ s ·)) ⟨i, hx⟩, hx⟩⟩

/-- **Gluing along an increasing sequence of sets.** If `s 0 ⊆ s 1 ⊆ ⋯` and `u (n + 1)` agrees with
`u n` on `s n` for every `n`, then a single function agrees with `u n` on `s n` for every `n`. -/
theorem exists_forall_eqOn_of_monotone {α β : Type*} {s : ℕ → Set α} (hs : Monotone s)
    {u : ℕ → α → β} (hu : ∀ n, EqOn (u (n + 1)) (u n) (s n)) :
    ∃ g : α → β, ∀ n, EqOn g (u n) (s n) := by
  have h {m n : ℕ} (hmn : m ≤ n) : EqOn (u m) (u n) (s m) := fun x hx ↦
    Nat.rel_of_forall_rel_succ_of_le_of_le (· = ·) (f := (u · x))
      (fun k hk ↦ (hu k (hs hk hx)).symm) le_rfl hmn
  exact exists_forall_eqOn_of_eqOn_inter fun m n x hx ↦
    (le_total m n).elim (fun hmn ↦ h hmn hx.1) fun hnm ↦ (h hnm hx.2).symm

end TauCeti

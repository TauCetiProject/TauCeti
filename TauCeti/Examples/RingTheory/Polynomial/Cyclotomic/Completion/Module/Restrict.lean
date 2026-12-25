/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Module.Restrict

/-!
# Restriction between completions of polynomial modules: checks

An infinite power of `ℤ` is separated at every prime, so its completion at all positive orders
embeds in the completion at the order `1` alone.

For the `ℤ`-module `ℤ/2` the orders `1` and `2` are adjacent, since `2` kills it, and restriction
from the orders `{1, 2}` to `{1}` is injective.

Separation is a condition on the module, not on the ring acting on it. Every `ℚ`-vector space `M` is
a module over `ℤ`, which is separated at every prime, but no two distinct orders are adjacent over
`M` unless it is zero. Over the zero module every nonempty set of orders is connected, for instance
`{1, 6}`, which is not connected over `ℤ`.
-/

open TauCeti CycloCompletionModule

/-- For an infinite power of `ℤ`, the completion at all positive orders embeds in the completion at
the order one. -/
example : Function.Injective (restrict (R := ℤ) (M := ℕ → ℤ)
    (Set.singleton_subset_iff.2 Nat.one_pos : ({1} : Set ℕ) ⊆ {n | 0 < n})) :=
  restrict_pos_injective (fun _ hp ↦
    have := hp.isHausdorff_int_span_singleton
    inferInstance) (Set.singleton_nonempty 1) _

/-- For the `ℤ`-module `ℤ/2`, restriction from the orders `{1, 2}` to `{1}` is injective. -/
example : Function.Injective (restrict (R := ℤ) (M := ZMod 2)
    (Set.singleton_subset_iff.2 (Set.mem_insert 1 {2}) : ({1} : Set ℕ) ⊆ {1, 2})) :=
  restrict_injective_of_isCycloAdjConnected (Relation.isChainConnectedOn_pair_iff.2
    ((cycloAdjacent_iff_of_charP (R := ZMod 2) Nat.prime_two (by decide)).2 ⟨1, one_pos, .inr rfl⟩))
    (Set.singleton_nonempty 1) _

/-- A pair of distinct orders is not connected over a nonzero `ℚ`-vector space. -/
example {M : Type*} [AddCommGroup M] [Module ℚ M] [Nontrivial M] :
    ¬IsCycloAdjConnected M {1, 2} := by
  simp [Relation.isChainConnectedOn_pair_iff]

/-- The orders `1` and `6` form a connected set over the zero module. -/
example : IsCycloAdjConnected PUnit {1, 6} :=
  Relation.isChainConnectedOn_pair_iff.2 (cycloAdjacent_of_subsingleton 1 6)

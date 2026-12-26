/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Enumerative.ExponentialStructure

/-!
# Chains are not an exponential structure

Let `Q_n` be a chain with `n` elements for `n ≠ 0`, and let `Q_0` be a point. Each `Q_n` has a
greatest element and, for `n ≠ 0`, its only maximal chain has `n` elements, as in an exponential
structure. But the elements of `Q_3` above its least element form a chain with three elements, while
the lattice of partitions of `Fin 3` is not a chain. So the condition on upper intervals in the
definition of an exponential structure does not follow from the conditions on maximal chains.
-/

open Finset TauCeti

/-- The chains `Fin 1, Fin 1, Fin 2, Fin 3, …` do not form an exponential structure. -/
example : ¬ IsExponentialStructure fun n => Fin (n - 1 + 1) := fun hQ => by
  obtain ⟨e⟩ := hQ.nonempty_orderIso_Ici_of_isMin (Q := fun n => Fin (n - 1 + 1)) (n := 3)
    (ρ := (0 : Fin 3)) isMin_bot
  have htotal (P R : Finpartition (univ : Finset (Fin 3))) : P ≤ R ∨ R ≤ P := by
    simpa using le_total (e.symm P) (e.symm R)
  have h := htotal (.pairPartition univ 0 1 (subset_univ _))
    (.pairPartition univ 1 2 (subset_univ _))
  simp only [Finpartition.pairPartition_le_iff] at h
  rcases h with h | h
  · rw [Finpartition.part_pairPartition_of_notMem (mem_univ _) (by decide)] at h
    exact absurd h (by decide)
  · rw [Finpartition.part_pairPartition_of_mem (by decide)] at h
    exact absurd h (by decide)

/-- The chain with `n` elements satisfies the condition on maximal chains. -/
example {n : ℕ} (hn : n ≠ 0) {C : Set (Fin (n - 1 + 1))} (hC : IsMaxChain (· ≤ ·) C) :
    C.ncard = n := by
  rw [hC.2 (fun x _ y _ _ => le_total x y) (Set.subset_univ C), Set.ncard_univ, Nat.card_fin]
  omega

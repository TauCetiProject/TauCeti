/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Bipartite
import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.ChvatalErdos.Path

/-!
# Sharpness of the Chvátal–Erdős theorem

For `m ≥ 1`, the complete bipartite graph `K_(m, m + 1)` has vertex connectivity `m` and
independence number `m + 1` and is not Hamiltonian, so the hypothesis `α ≤ κ` of
`SimpleGraph.isHamiltonian_of_indepNum_le_vertexConnectivity` cannot be relaxed to `α ≤ κ + 1`.
Likewise `K_(m, m + 2)` has vertex connectivity `m` and independence number `m + 2` and has no
Hamiltonian path, so the hypothesis `α ≤ κ + 1` of
`SimpleGraph.exists_isHamiltonian_walk_of_indepNum_le` cannot be relaxed to `α ≤ κ + 2`.
-/

open SimpleGraph

example (m : ℕ) : (completeBipartiteGraph (Fin m) (Fin (m + 1))).vertexConnectivity = m := by
  simp

example (m : ℕ) : (completeBipartiteGraph (Fin m) (Fin (m + 1))).indepNum = m + 1 := by
  simp

example (m : ℕ) (hm : 1 ≤ m) : ¬(completeBipartiteGraph (Fin m) (Fin (m + 1))).IsHamiltonian :=
  not_isHamiltonian_completeBipartiteGraph (by simp) (by simp; omega)

example (m : ℕ) : (completeBipartiteGraph (Fin m) (Fin (m + 2))).vertexConnectivity = m := by
  simp

example (m : ℕ) : (completeBipartiteGraph (Fin m) (Fin (m + 2))).indepNum = m + 2 := by
  simp

example (m : ℕ) :
    ¬∃ (a b : Fin m ⊕ Fin (m + 2))
      (p : (completeBipartiteGraph (Fin m) (Fin (m + 2))).Walk a b), p.IsHamiltonian :=
  not_exists_isHamiltonian_walk_completeBipartiteGraph (by simp)

/-- The case `m = 0` is degenerate: `K_(0, 1)` is a single vertex, which is Hamiltonian. -/
example : (completeBipartiteGraph (Fin 0) (Fin 1)).IsHamiltonian :=
  fun h ↦ (h (by simp)).elim

/-- The graph on two adjacent vertices, `K_(1, 1)`, has vertex connectivity and independence
number `1` and is not Hamiltonian: the bound `3 ≤ n` of the Chvátal–Erdős theorem is needed. -/
example : (completeBipartiteGraph (Fin 1) (Fin 1)).vertexConnectivity = 1 ∧
    (completeBipartiteGraph (Fin 1) (Fin 1)).indepNum = 1 ∧
    ¬(completeBipartiteGraph (Fin 1) (Fin 1)).IsHamiltonian :=
  ⟨by simp, by simp, not_isHamiltonian_of_card_eq_two (by simp)⟩

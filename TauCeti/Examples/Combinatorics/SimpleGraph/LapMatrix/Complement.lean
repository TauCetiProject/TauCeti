/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Combinatorics.SimpleGraph.Hasse
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Complement
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Threshold

/-!
# Laplacian eigenvalues of complements on small graphs

The complement formula `SimpleGraph.lapEigenvalues_compl`, `νᵢ(Gᶜ) = n - ν_j(G)` for
`i + j + 2 = n`, and its consequence that `ν₁ = n` exactly when the complement is disconnected
(`SimpleGraph.largestLapEigenvalue_eq_card_iff_not_connected_compl`), on small graphs.

* The path `0 - 1 - 2` has eigenvalues `3, 1, 0`. Its complement, the edge `{0, 2}` with the
  isolated vertex `1`, has eigenvalues `2, 0, 0`, read off from those of the path.
* The star `K_(1,4)` has `ν₁ = 5`, the number of vertices, and its complement is disconnected.
* The `5`-cycle has `ν₁ ≤ 2Δ = 4 < 5`, so its complement is connected.
* The index condition cannot be `i + j + 1 = n`: for `K₂`, with eigenvalues `2, 0`, that would
  give the eigenvalue `0` of the complement at index `0` as `2 - 0`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext, 2012, §1.3.2 and
  §3.9.
-/

open Finset SimpleGraph

-- The eigenvalues `2, 0, 0` of the complement of the path `0 - 1 - 2` are `3 - 1`, `3 - 3`, and
-- the final `0`, from the eigenvalues `3, 1, 0` of the path.
example : List.ofFn (pathGraph 3)ᶜ.lapEigenvalues = [2, 0, 0] := by
  have ht : (pathGraph 3).IsThreshold := by
    rw [show pathGraph 3 = starGraph 1 by ext a b; revert a b; decide]
    exact isThreshold_starGraph 1
  have h : ∀ j, (pathGraph 3).lapEigenvalues j = #{x | j.val + 1 ≤ (pathGraph 3).degree x} :=
    fun j ↦ by rw [ht.lapEigenvalues_eq, conjDegree_def]
  rw [List.ofFn_congr (Fintype.card_fin 3)]
  simp only [List.ofFn_succ, List.ofFn_zero]
  rw [(pathGraph 3).lapEigenvalues_compl (j := ⟨1, by simp⟩) (by simp),
    (pathGraph 3).lapEigenvalues_compl (j := ⟨0, by simp⟩) (by simp),
    (pathGraph 3)ᶜ.lapEigenvalues_eq_zero_of_add_one_eq (by simp), h, h]
  simp only [Fintype.card_fin, List.cons.injEq, and_true]
  norm_cast

-- The star `K_(1,4)` has `ν₁ = 5`, the number of vertices, so its complement is disconnected.
example : (starGraph (0 : Fin 5)).largestLapEigenvalue = Fintype.card (Fin 5) ∧
    ¬ (starGraph (0 : Fin 5))ᶜ.Connected := by
  have h : (starGraph (0 : Fin 5)).largestLapEigenvalue = Fintype.card (Fin 5) := by
    rw [largestLapEigenvalue_def, (isThreshold_starGraph 0).lapEigenvalues_eq, conjDegree_def]
    norm_cast
  exact ⟨h, (largestLapEigenvalue_eq_card_iff_not_connected_compl _).1 h⟩

-- The `5`-cycle has `ν₁ ≤ 2Δ = 4 < 5`, so its complement is connected.
example : (cycleGraph 5).largestLapEigenvalue < Fintype.card (Fin 5) ∧
    (cycleGraph 5)ᶜ.Connected := by
  have h : (cycleGraph 5).largestLapEigenvalue < Fintype.card (Fin 5) := by
    have hreg : (cycleGraph 5).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
    have := (cycleGraph 5).lapEigenvalues_le_two_mul_maxDegree ⟨0, Fintype.card_pos⟩
    rw [hreg.maxDegree_eq] at this
    have h5 : (Fintype.card (Fin 5) : ℝ) = 5 := by simp
    rw [largestLapEigenvalue_def, h5]
    push_cast at this
    linarith
  refine ⟨h, ?_⟩
  by_contra hc
  exact h.ne ((largestLapEigenvalue_eq_card_iff_not_connected_compl _).2 hc)

-- The index condition `i + j + 2 = n` cannot be weakened to `i + j + 1 = n`: for `K₂`, the
-- complement has the eigenvalue `0` at index `0`, while `2 - ν₂(K₂) = 2 - 0 = 2`.
example : (⊤ : SimpleGraph (Fin 2))ᶜ.lapEigenvalues ⟨0, by simp⟩ ≠
    Fintype.card (Fin 2) - (⊤ : SimpleGraph (Fin 2)).lapEigenvalues ⟨1, by simp⟩ := by
  rw [isThreshold_top.compl.lapEigenvalues_eq, isThreshold_top.lapEigenvalues_eq, conjDegree_def,
    conjDegree_def]
  norm_num

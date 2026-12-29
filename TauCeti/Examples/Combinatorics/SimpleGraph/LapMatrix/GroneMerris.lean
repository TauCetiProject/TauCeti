/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Combinatorics.SimpleGraph.Hasse
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Complement
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.GroneMerris
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Threshold

/-!
# Equality and strictness in the Grone–Merris inequality

The Grone–Merris inequality `ν₁ + ⋯ + νₜ ≤ d*₁ + ⋯ + d*ₜ`
(`SimpleGraph.prefixSum_lapEigenvalues_le_sum_conjDegree`) on small graphs.

* On a threshold graph it is an equality for every `t`.
* The star `K_(1,3)` is a threshold graph. Its largest eigenvalue is `4`, the number of vertices of
  positive degree, while its largest degree is `3`. So the conjugate degrees cannot be replaced by
  the degrees.
* On the path with four vertices the inequality is strict for `t = 1`: all four vertices have
  positive degree, but the largest eigenvalue is below `4`.
-/

open Finset SimpleGraph TauCeti

-- On a threshold graph both sides agree for every `t`.
example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsThreshold) (t : ℕ) :
    prefixSum t G.lapEigenvalues = ∑ i ∈ range t, (G.conjDegree (i + 1) : ℝ) := by
  rcases le_total t (Fintype.card V) with ht | ht
  · rw [funext hG.lapEigenvalues_eq, prefixSum_eq_sum_range t fun j ↦ (G.conjDegree (j + 1) : ℝ),
      min_eq_left ht]
  · rw [G.prefixSum_lapEigenvalues_of_card_le_add_one (by omega)]
    exact_mod_cast (G.sum_conjDegree_of_card_le_add_one (by omega)).symm

-- The star `K_(1,3)`, with centre `0`, is a threshold graph. Its largest eigenvalue is the number
-- of vertices of positive degree, and exceeds its largest degree.
example : (fromRel fun a _ : Fin 4 ↦ a = 0).IsThreshold ∧
    (fromRel fun a _ : Fin 4 ↦ a = 0).largestLapEigenvalue = 4 ∧
    (fromRel fun a _ : Fin 4 ↦ a = 0).maxDegree = 3 := by
  have hstar : (fromRel fun a _ : Fin 4 ↦ a = 0).IsThreshold :=
    isThreshold_def.2 ⟨fun a ↦ if a = 0 then 1 else 0, 0, fun x y hxy ↦ by
      by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp_all⟩
  refine ⟨hstar, ?_, by decide⟩
  rw [largestLapEigenvalue_def, hstar.lapEigenvalues_eq, conjDegree_def]
  exact_mod_cast (by decide : #{x | 0 + 1 ≤ (fromRel fun a _ : Fin 4 ↦ a = 0).degree x} = 4)

-- On the path with four vertices the inequality at `t = 1` is strict: `ν₁ < 4 = d*₁`, since the
-- complement is connected.
example : (pathGraph 4).largestLapEigenvalue < (pathGraph 4).conjDegree 1 ∧
    (pathGraph 4).conjDegree 1 = 4 := by
  have h4 : (pathGraph 4).conjDegree 1 = 4 := by
    rw [conjDegree_def]
    decide
  have hle : (pathGraph 4).largestLapEigenvalue ≤ (pathGraph 4).conjDegree 1 := by
    simpa [largestLapEigenvalue_def, prefixSum_succ] using
      (pathGraph 4).prefixSum_lapEigenvalues_le_sum_conjDegree 1
  refine ⟨hle.lt_of_ne fun h ↦ ?_, h4⟩
  exact (pathGraph 4).largestLapEigenvalue_eq_card_iff_not_connected_compl.1 (by simp [h, h4])
    (by decide)

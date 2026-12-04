/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.Matrix.MaxPlus.MaximumCycleMean
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Maximum cycle mean of a two-vertex matrix

For the matrix with a zero loop at the first vertex and both off-diagonal weights one,
the maximum cycle mean is one. A maximizing simple cycle has length two: the zero loop
cannot attain it, and the loop at the second vertex has bottom weight.

The matrix is from J. van der Woude and G. J. Olsder, *On a proof of the general version of
the spectral theorem in max-plus algebra* (2005), Example 4.1,
[doi:10.1109/CDC.2005.1583423](https://doi.org/10.1109/CDC.2005.1583423).
-/

open Matrix

namespace TauCeti.MaxPlus.Examples

/-- The two-cycle, rather than the loop, attains the maximum cycle mean. -/
example : let A : Matrix (Fin 2) (Fin 2) (WithBot ℚ) := !![0, 1; 1, ⊥]
    IsGreatest A.cycleMeans (1 : ℚ) ∧
      ∃ c : Fin 2 → Fin 2, Function.Injective c ∧ A.cycleWeight c = 2 := by
  intro A
  have hupper : (1 : ℚ) ∈ upperBounds A.cycleMeans := by
    apply (A.mem_upperBounds_cycleMeans_iff 1).mpr
    intro k c
    rw [cycleWeight_def]
    calc
      ∑ t, A (c t) (c (t + 1)) ≤ ∑ _t : Fin (k + 1), (1 : WithBot ℚ) := by
        apply Finset.sum_le_sum
        intro t _
        generalize c t = i
        generalize c (t + 1) = j
        fin_cases i <;> fin_cases j <;> norm_num [A]
      _ = ↑((k + 1) • (1 : ℚ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← WithBot.coe_one, ← WithBot.coe_nsmul]
  have hmem : (1 : ℚ) ∈ A.cycleMeans := by
    apply (A.mem_cycleMeans_iff 1).mpr
    exact ⟨1, id, by norm_num [cycleWeight_def, Fin.sum_univ_succ, A]⟩
  obtain ⟨μ, hμ, k, c, hcard, hinj, hc⟩ := A.exists_isGreatest_cycleMeans ⟨1, hmem⟩
  have hμ1 : μ = 1 := le_antisymm (hupper hμ.1) (hμ.2 hmem)
  subst μ
  refine ⟨hμ, ?_⟩
  have hk : k ≤ 1 := by simp only [Fintype.card_fin] at hcard; omega
  interval_cases k
  · have hloop : A (c 0) (c 0) = 1 := by simpa using hc
    generalize c 0 = i at hloop
    fin_cases i <;> norm_num [A] at hloop
  · exact ⟨c, hinj, by norm_num at hc ⊢; exact hc⟩

end TauCeti.MaxPlus.Examples

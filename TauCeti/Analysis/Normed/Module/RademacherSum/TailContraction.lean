/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Set.Card
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Module.RademacherSum.Levy
import TauCeti.Data.Fintype.Sort

/-!
# Tail contraction on the sign cube

Multiplying the vectors in a Rademacher sum by numbers in `[0, 1]` increases each upper
tail probability by at most a factor two. Sorting the multipliers and applying Abel's
inequality reduces this assertion to Lévy's maximal inequality.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Theorem 6.6.1.
-/

public section

open Finset

namespace TauCeti

/-- The tail contraction principle on the finite sign cube for nonnegative coefficients.
The estimate is uniform over the number of vectors and over real seminormed spaces. -/
theorem ncard_lt_norm_sum_smul_le_two_mul {ι E : Type*} [Fintype ι]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (a : ι → ℝ) (x : ι → E)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (t : ℝ) :
    {ε : ι → ℤˣ | t < ‖∑ i, ε i • (a i • x i)‖}.ncard ≤
      2 * {ε : ι → ℤˣ | t < ‖∑ i, ε i • x i‖}.ncard := by
  classical
  by_cases ht : 0 ≤ t
  · obtain ⟨e, he⟩ := Fintype.exists_equiv_fin_antitone_comp_symm a
    rw [← ncard_lt_norm_sum_comp_equiv e.symm (fun i ↦ a i • x i),
      ← ncard_lt_norm_sum_comp_equiv e.symm x]
    refine (Set.ncard_le_ncard (t := {ε : Fin (Fintype.card ι) → ℤˣ |
      ∃ k, t < ‖∑ j ∈ Iic k, ε j • x (e.symm j)‖}) ?_).trans
        (ncard_exists_lt_norm_sum_Iic_le (x ∘ e.symm) t)
    intro ε hε
    by_contra h
    simp only [Set.mem_ofPred_eq, not_exists, not_lt] at h
    have hbound := norm_sum_fin_smul_le_of_antitone (x := fun i ↦ ε i • x (e.symm i))
      ht h he (fun i ↦ ha0 _) (fun i ↦ ha1 _)
    apply (not_lt_of_ge hbound)
    simpa only [Set.mem_ofPred_eq, Function.comp_apply, smul_comm (_ : ℤˣ) (_ : ℝ)] using hε
  · have hlt (y : E) : t < ‖y‖ := (lt_of_not_ge ht).trans_le (norm_nonneg y)
    simp only [hlt, Set.ofPred_true]
    omega

end TauCeti

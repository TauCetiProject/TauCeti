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

Multiplying the vectors in a Rademacher sum by numbers in `[-1, 1]` increases each upper
tail probability by at most a factor of two. Flipping signs preserves the count, so we can
sort the absolute values and apply Abel's inequality and Lévy's maximal inequality.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Theorem 6.6.1.
-/

public section

open Finset

namespace TauCeti

/-- The tail contraction principle on the finite sign cube for real coefficients in `[-1, 1]`.
The estimate is uniform over the number of vectors and over real seminormed spaces. -/
theorem ncard_lt_norm_sum_smul_le_two_mul {ι E : Type*} [Fintype ι]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (a : ι → ℝ) (x : ι → E)
    (ha : ∀ i, |a i| ≤ 1) (t : ℝ) :
    {ε : ι → ℤˣ | t < ‖∑ i, ε i • (a i • x i)‖}.ncard ≤
      2 * {ε : ι → ℤˣ | t < ‖∑ i, ε i • x i‖}.ncard := by
  classical
  by_cases ht : 0 ≤ t
  · let δ (i : ι) : ℤˣ := if 0 ≤ a i then 1 else -1
    have hδ (i : ι) : δ i • (|a i| • x i) = a i • x i := by
      by_cases hi : 0 ≤ a i
      · simp [δ, hi, abs_of_nonneg hi]
      · simp [δ, hi, abs_of_neg (lt_of_not_ge hi), Units.neg_smul]
    have hcount : {ε : ι → ℤˣ | t < ‖∑ i, ε i • (a i • x i)‖}.ncard =
        {ε : ι → ℤˣ | t < ‖∑ i, ε i • (|a i| • x i)‖}.ncard := by
      refine Set.ncard_congr' ((Equiv.mulRight δ).subtypeEquiv fun ε ↦ ?_)
      simp [mul_smul, hδ]
    obtain ⟨e, he⟩ := Fintype.exists_equiv_fin_antitone_comp_symm (fun i ↦ |a i|)
    rw [hcount, ← ncard_lt_norm_sum_comp_equiv e.symm (fun i ↦ |a i| • x i),
      ← ncard_lt_norm_sum_comp_equiv e.symm x]
    refine (Set.ncard_le_ncard (t := {ε : Fin (Fintype.card ι) → ℤˣ |
      ∃ k, t < ‖∑ j ∈ Iic k, ε j • x (e.symm j)‖}) ?_).trans
        (ncard_exists_lt_norm_sum_Iic_le (x ∘ e.symm) t)
    intro ε hε
    by_contra h
    simp only [Set.mem_ofPred_eq, not_exists, not_lt] at h
    have hbound := norm_sum_fin_smul_le_of_antitone (x := fun i ↦ ε i • x (e.symm i))
      ht zero_le_one h he (fun i ↦ abs_nonneg _) (fun i ↦ ha _)
    apply not_lt_of_ge (hbound.trans_eq (mul_one t))
    simpa only [Set.mem_ofPred_eq, Function.comp_apply, smul_comm (_ : ℤˣ) (_ : ℝ)] using hε
  · have hlt (y : E) : t < ‖y‖ := (lt_of_not_ge ht).trans_le (norm_nonneg y)
    simp only [hlt, Set.ofPred_true]
    omega

end TauCeti

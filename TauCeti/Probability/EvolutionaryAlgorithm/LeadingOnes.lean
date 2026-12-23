/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.EvolutionaryAlgorithm.ElitistKernel

/-!
# Uniform suffixes for LeadingOnes

On level `i < n` the first zero is at position `i`. For a fixed mask, one elitist step
fixes every string on rejection, permutes the level on a tie, and maps it bijectively onto
the union of all higher levels on improvement. In each case a uniform suffix after `i`
stays uniform.

`Fin.sum_elitistStep_leadingOnes` expresses this one-step result as a finite sum.
It allows averaging the first-step equation for the mean hitting time over a level even
when the bits of a random mask are correlated, provided its law is independent of the string.

## References

* B. Doerr, *Better runtime guarantees via stochastic domination*, arXiv:1801.04487v5
  (2018), proof of Theorem 3, pp. 9–10 (uniformity of the suffix).
-/

public section

open Finset
open scoped symmDiff

namespace TauCeti

variable {n : ℕ}

/-- Starting from each string on level `i`, take one elitist step with the same mask and sum
`g` over the outputs. If the mask preserves the preceding ones and flips bit `i`, the result is
the sum over all strictly higher levels together. Otherwise the sum over level `i` is unchanged,
even on an accepted tie. -/
theorem _root_.Fin.sum_elitistStep_leadingOnes {A : Type*} [AddCommMonoid A] (i : Fin n)
    (m : Fin n → Bool) (g : (Fin n → Bool) → A) :
    (∑ x : Fin n → Bool with leadingOnes x = i.val, g (elitistStep leadingOnes x m)) =
    if (∀ j < i, m j = false) ∧ m i = true then
      ∑ y : Fin n → Bool with i.val < leadingOnes y, g y
    else
      ∑ y : Fin n → Bool with leadingOnes y = i.val, g y := by
  by_cases hm : ∀ j < i, m j = false
  · simp only [and_iff_right hm]
    -- Reindex both ties and improvements by the same involution.
    rw [← apply_ite (fun s => ∑ y ∈ s, g y)]
    refine sum_bijective (· ∆ m) (symmDiff_left_involutive m).bijective ?_ ?_
    · intro x
      cases hi : m i <;>
        simp +contextual [hi, leadingOnes_eq_iff, lt_leadingOnes_iff, le_iff_lt_or_eq,
          or_imp, forall_and, Bool.symmDiff_eq_xor, hm]
    · intro x hx
      have h := (mem_filter_univ x).mp hx
      have hle := h.ge.le_leadingOnes_symmDiff_iff.mpr hm
      exact congrArg g (elitistStep_of_le (h.trans_le hle))
  · rw [ite_eq_right (fun h => hm h.1)]
    refine sum_congr rfl fun x hx => ?_
    have h := (mem_filter_univ x).mp hx
    refine congrArg g (elitistStep_of_not_le ?_)
    rw [h, h.ge.le_leadingOnes_symmDiff_iff]
    exact hm

end TauCeti

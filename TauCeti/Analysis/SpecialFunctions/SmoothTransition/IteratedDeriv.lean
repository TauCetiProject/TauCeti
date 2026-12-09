/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Bounded derivatives of the smooth transition

`Real.smoothTransition` is constant outside `[0, 1]`, so each of its iterated derivatives is
bounded on `ℝ`, and so is each iterated derivative of `t ↦ smoothTransition (a * t + b)`. Such
reparametrised transitions are the smooth cutoffs used to approximate indicators of half-lines,
for instance to apply the Gaussian comparison principle, which needs a bounded second derivative.

## Main results

* `Real.smoothTransition.exists_bound_iteratedFDeriv`: `‖D^k smoothTransition‖` is bounded.
* `Real.smoothTransition.exists_bound_iteratedFDeriv_comp_mul_add`: the same for
  `t ↦ smoothTransition (a * t + b)`.
-/

public section

open Set

namespace Real.smoothTransition

/-- Each iterated derivative of `Real.smoothTransition` is bounded. -/
theorem exists_bound_iteratedFDeriv (k : ℕ) :
    ∃ C, ∀ t, ‖iteratedFDeriv ℝ k smoothTransition t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((smoothTransition.contDiff (n := k)).continuous_iteratedFDeriv
      (by exact_mod_cast le_rfl)).continuousOn
  refine ⟨max C 1, fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc 0 1
  · exact (hC t ht).trans (le_max_left _ _)
  rcases eq_or_ne k 0 with rfl | hk
  · simpa [abs_of_nonneg (nonneg t)] using (le_one t).trans (le_max_right C 1)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_eq_zero_of_notMem_Ioo hk fun h ↦ ht (Ioo_subset_Icc_self h), norm_zero]
  exact (zero_le_one).trans (le_max_right C 1)

/-- Each iterated derivative of an affine reparametrisation `t ↦ smoothTransition (a * t + b)`
of the smooth transition is bounded. -/
theorem exists_bound_iteratedFDeriv_comp_mul_add (a b : ℝ) (k : ℕ) :
    ∃ C, ∀ t, ‖iteratedFDeriv ℝ k (fun t ↦ smoothTransition (a * t + b)) t‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_iteratedFDeriv k
  let L : ℝ →L[ℝ] ℝ := a • ContinuousLinearMap.id ℝ ℝ
  have hf : (fun t ↦ smoothTransition (a * t + b)) = (fun z ↦ smoothTransition (z + b)) ∘ L :=
    funext fun t ↦ by simp [L]
  have hc : ContDiff ℝ k fun z ↦ smoothTransition (z + b) :=
    smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  refine ⟨C * ‖L‖ ^ k, fun t ↦ ?_⟩
  rw [hf, L.iteratedFDeriv_comp_right hc t le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Fin.prod_const, iteratedFDeriv_comp_add_right]
  gcongr
  exact hC _

end Real.smoothTransition

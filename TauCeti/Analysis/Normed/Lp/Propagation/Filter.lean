/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.MapCLM
public import TauCeti.Analysis.Normed.Lp.Propagation

/-!
# Testing propagation with coordinate projections

Multiplication by the indicator of a set is the coordinate projection `lp.filterCLM`.
For finite exponent, propagation at most `r` means precisely that cutting the input and
output down to sets with all cross distances strictly greater than `r` gives zero.
The distances need no uniform gap above `r`.
-/

public section

open scoped ENNReal

namespace ContinuousLinearMap

variable {X 𝕜 : Type*} {E : X → Type*} [∀ x, NormedAddCommGroup (E x)]
  [NontriviallyNormedField 𝕜] [∀ x, NormedSpace 𝕜 (E x)] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [EDist X] {r : ℝ≥0∞} {T : lp E p →L[𝕜] lp E p}

open Classical in
/-- Vanishing between separated sets bounds propagation even at infinite exponent,
since singleton sets detect every matrix block. -/
theorem propagation_le_of_filterCLM_comp_eq_zero
    (h : ∀ A B : Set X, (∀ x ∈ A, ∀ y ∈ B, r < edist x y) →
      (lp.filterCLM (· ∈ B)).comp (T.comp (lp.filterCLM (· ∈ A))) = 0) :
    T.propagation ≤ r := by
  refine propagation_le_iff.mpr fun x y v hxy => ?_
  have he := h {x} {y} (by simpa using hxy)
  simpa using congrArg (fun S : lp E p →L[𝕜] lp E p => S (lp.single p x v) y) he

open Classical in
/-- At finite exponent a propagation bound is equivalent to vanishing between
every pair of sets separated pointwise by more than the bound. -/
theorem propagation_le_iff_filterCLM_comp_eq_zero (hp : p ≠ ⊤) :
    T.propagation ≤ r ↔ ∀ A B : Set X, (∀ x ∈ A, ∀ y ∈ B, r < edist x y) →
      (lp.filterCLM (· ∈ B)).comp (T.comp (lp.filterCLM (· ∈ A))) = 0 := by
  refine ⟨fun h A B hAB => ?_, propagation_le_of_filterCLM_comp_eq_zero⟩
  ext f y
  by_cases hy : y ∈ B
  · simp only [comp_apply, lp.filterCLM_apply, hy, ite_true, zero_apply]
    refine (propagation_le_iff_forall_eq_zero hp).mp h _ y fun x hx => ?_
    have hxa : x ∉ A := fun ha => (hAB x ha y hy).not_ge hx
    simp [hxa]
  · simp [hy]

end ContinuousLinearMap

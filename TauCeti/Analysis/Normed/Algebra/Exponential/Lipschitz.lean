/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Local bounds for the exponential map

On a neighborhood of zero in a complete real normed algebra, the exponential
map and its inverse on the image have Lipschitz constant at most two.
-/

public section

open Filter NormedSpace
open scoped Topology

/-- Near zero the exponential changes distances by at most a factor of two
in either direction. -/
theorem NormedSpace.exists_exp_bounds_nhds_zero {E : Type*} [NormedRing E]
    [NormedAlgebra ℝ E] [CompleteSpace E] :
    ∃ U ∈ 𝓝 (0 : E), ∀ x ∈ U, ∀ y ∈ U, ‖exp x - exp y‖ ≤ 2 * ‖x - y‖ ∧
      ‖x - y‖ ≤ 2 * ‖exp x - exp y‖ := by
  obtain ⟨U, hu, ht⟩ := (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := E)).approximates_deriv_on_nhds
    (c := 1 / 2) (Or.inr (by norm_num))
  refine ⟨U, hu, fun x hx y hy ↦ ?_⟩
  have hl : |‖exp x - exp y‖ - ‖x - y‖| ≤ 1 / 2 * ‖x - y‖ := by
    simpa using (abs_norm_sub_norm_le _ _).trans (ht x hx y hy)
  obtain ⟨h₁, h₂⟩ := abs_le.mp hl
  constructor <;> linarith [norm_nonneg (x - y)]

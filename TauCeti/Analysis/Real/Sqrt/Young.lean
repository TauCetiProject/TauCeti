/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.Real.Sqrt

/-!
# The triangle inequality for square roots and Young's inequality

For `b, c ≥ 0`, the inequality `√a ≤ √b + √c` is equivalent to the family of inequalities
`a ≤ (1 + δ) b + (1 + δ⁻¹) c`, `δ > 0`, without square roots. The second form can be added up over a
finite family, and the coefficient of `b` can be taken close to `1`.

## Main results

* `TauCeti.sqrt_le_sqrt_add_sqrt_iff`: the equivalence.
-/

public section

namespace TauCeti

/-- For `b, c ≥ 0`, `√a ≤ √b + √c` if and only if `a ≤ (1 + δ) b + (1 + δ⁻¹) c` for every
`δ > 0`. -/
theorem sqrt_le_sqrt_add_sqrt_iff {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    √a ≤ √b + √c ↔ ∀ δ : ℝ, 0 < δ → a ≤ (1 + δ) * b + (1 + δ⁻¹) * c := by
  refine ⟨fun h δ hδ ↦ ?_, fun h ↦ ?_⟩
  · -- Young's inequality for the product `2 √b √c`.
    have hy := two_mul_le_add_mul_sq (a := √b) (b := √c) hδ
    have ha := (Real.sqrt_le_iff.1 h).2
    rw [add_sq, Real.sq_sqrt hb, Real.sq_sqrt hc] at ha
    rw [Real.sq_sqrt hb, Real.sq_sqrt hc] at hy
    linarith
  · have hopt : a - b - c ≤ √(2 * (2 * b) * c) := by
      refine (le_sqrt_two_mul_iff_forall_mul_le hc (by positivity)).2 fun t ht ↦ ?_
      rcases ht.eq_or_lt with rfl | ht
      · simpa using hc
      have hmul := mul_le_mul_of_nonneg_left (h t ht) ht.le
      field_simp at hmul
      linarith
    rw [show 2 * (2 * b) * c = 2 ^ 2 * b * c by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)] at hopt
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt hb, Real.sq_sqrt hc]
    linarith

end TauCeti

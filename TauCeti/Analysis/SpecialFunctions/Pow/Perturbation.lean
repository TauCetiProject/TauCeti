/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Relative perturbation of real powers

For `c > 1` the power `x ↦ x ^ c` is not uniformly continuous on `[0, ∞)`, but a perturbation of
the base by a small absolute amount changes the power by a small multiple of `1 + y ^ c`
(`Real.exists_pos_forall_abs_rpow_sub_rpow_le`). If measurable functions `f n` converge uniformly
to `g ≥ 0` and `g ^ c` lies in an `Lᵖ` space of a finite measure, then `f n ^ c` converges
to `g ^ c` in that space.
-/

public section

/-- For `c ≥ 0` and `η > 0` there is an `ε > 0` such that `|x ^ c - y ^ c| ≤ η (1 + y ^ c)` for all
`y ≥ 0` and all real `x` with `|x - y| ≤ ε`; `x` may be negative. -/
theorem Real.exists_pos_forall_abs_rpow_sub_rpow_le {c η : ℝ} (hc : 0 ≤ c) (hη : 0 < η) :
    ∃ ε > 0, ∀ x y : ℝ, 0 ≤ y → |x - y| ≤ ε → |x ^ c - y ^ c| ≤ η * (1 + y ^ c) := by
  -- uniform continuity on `[-1, 2]` for `y ≤ 1`, and continuity at `1` of the power of `x / y` else
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc (-1 : ℝ) 2)
      (Real.continuous_rpow_const hc).continuousOn) η hη
  obtain ⟨ε₂, hε₂, h₂⟩ := (Metric.continuousAt_iff (a := (1 : ℝ))).1
    (Real.continuous_rpow_const hc).continuousAt η hη
  refine ⟨min 1 (min ε₁ (ε₂ / 2)), by positivity, fun x y hy hxy ↦ ?_⟩
  obtain ⟨hε, hxy₁, hxy₂⟩ := (le_min_iff.1 hxy).imp_right le_min_iff.1
  obtain ⟨hl, hr⟩ := abs_le.1 hε
  have hyc := Real.rpow_nonneg hy c
  rcases le_total y 1 with hy1 | hy1
  · exact (h₁ x ⟨by linarith, by linarith⟩ y ⟨by linarith, by linarith⟩ hxy₁).trans
      (le_mul_of_one_le_right hη.le (by linarith))
  · have hy0 : 0 < y := one_pos.trans_le hy1
    have hs : dist (x / y) 1 < ε₂ := by
      rw [Real.dist_eq, div_sub_one hy0.ne', abs_div, abs_of_pos hy0]
      exact (div_le_self (abs_nonneg _) hy1).trans_lt (hxy₂.trans_lt (half_lt_self hε₂))
    have h := h₂ hs
    rw [Real.one_rpow, Real.dist_eq] at h
    calc |x ^ c - y ^ c| = |(x / y) ^ c - 1| * y ^ c := by
          rw [Real.div_rpow (by linarith) hy, div_sub_one (Real.rpow_pos_of_pos hy0 c).ne', abs_div,
            abs_of_nonneg hyc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hy0 c).ne']
      _ ≤ η * (1 + y ^ c) := by
          gcongr
          linarith

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Weighted differences of products

For a bounded Lipschitz factor, the smaller of the Lipschitz bound and twice the uniform bound
controls its variation at every scale.
-/

public section

open scoped ENNReal NNReal

/-- The pointwise bound behind the Lipschitz multiplier estimate:
`χ x f x - χ y f y = (χ x - χ y) f x + χ y (f x - f y)` with `|χ x - χ y| ≤ min (K ‖x - y‖, 2 M)`,
raised to the power `q ≥ 1` and divided by `‖x - y‖ ^ c`. -/
theorem LipschitzWith.eNorm_mul_sub_mul_rpow_div_le {G : Type*} [NormedAddCommGroup G]
    {K M : ℝ≥0} {χ f : G → ℝ} (hχ : LipschitzWith K χ) (hM : ∀ x, ‖χ x‖ₑ ≤ M)
    {q : ℝ} (hq : 1 ≤ q) (c : ℝ) (x y : G) :
    ‖χ x * f x - χ y * f y‖ₑ ^ q / ‖x - y‖ₑ ^ c ≤ 2 ^ (q - 1) *
      (min ((K : ℝ≥0∞) * ‖x - y‖ₑ) (2 * M) ^ q / ‖x - y‖ₑ ^ c * ‖f x‖ₑ ^ q +
        M ^ q * (‖f x - f y‖ₑ ^ q / ‖x - y‖ₑ ^ c)) := by
  have hχd : ‖χ x - χ y‖ₑ ≤ min ((K : ℝ≥0∞) * ‖x - y‖ₑ) (2 * M) :=
    le_min (by simpa [eDist_eq_eNorm_sub] using hχ.edist_le_mul x y)
      (eNorm_sub_le.trans (by rw [two_mul]; exact add_le_add (hM _) (hM _)))
  have h1 : ‖χ x * f x - χ y * f y‖ₑ ≤
      min ((K : ℝ≥0∞) * ‖x - y‖ₑ) (2 * M) * ‖f x‖ₑ + M * ‖f x - f y‖ₑ :=
    calc _ = ‖(χ x - χ y) * f x + χ y * (f x - f y)‖ₑ := by ring_nf
      _ ≤ _ := (eNorm_add_le _ _).trans (add_le_add (by rw [eNorm_mul]; gcongr)
        (by rw [eNorm_mul]; gcongr; exact hM _))
  calc _ ≤ (min ((K : ℝ≥0∞) * ‖x - y‖ₑ) (2 * M) * ‖f x‖ₑ + M * ‖f x - f y‖ₑ) ^ q /
        ‖x - y‖ₑ ^ c := by gcongr
    _ ≤ 2 ^ (q - 1) * ((min ((K : ℝ≥0∞) * ‖x - y‖ₑ) (2 * M) * ‖f x‖ₑ) ^ q +
        (M * ‖f x - f y‖ₑ) ^ q) / ‖x - y‖ₑ ^ c := by
      gcongr; exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith),
        ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
      simp only [div_eq_mul_inv]
      ring

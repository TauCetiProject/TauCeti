/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Weighted differences of products

This file gives a pointwise weighted bound on differences of products `χ • f` for bounded
Lipschitz `χ`, used to estimate fractional Sobolev energies.
-/

public section

open scoped ENNReal NNReal

/-- For `q ≥ 1`, a `K`-Lipschitz factor `χ` bounded by `M` satisfies, with `r = ‖x - y‖`,
`‖χ x • f x - χ y • f y‖ ^ q / r ^ c ≤ 2 ^ (q - 1) *
(min (K r) (2 M) ^ q / r ^ c * ‖f x‖ ^ q + M ^ q * (‖f x - f y‖ ^ q / r ^ c))`
in the extended nonnegative reals. -/
theorem LipschitzWith.eNorm_smul_sub_smul_rpow_div_le {G : Type*} [NormedAddCommGroup G]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K M : ℝ≥0} {χ : G → ℝ} {f : G → X}
    (hχ : LipschitzWith K χ) (hM : ∀ x, ‖χ x‖ₑ ≤ M)
    {q : ℝ} (hq : 1 ≤ q) (c : ℝ) (x y : G) :
    ‖χ x • f x - χ y • f y‖ₑ ^ q / ‖x - y‖ₑ ^ c ≤ 2 ^ (q - 1) *
      (min ((K : ℝ≥0∞) * ‖x - y‖ₑ) (2 * M) ^ q / ‖x - y‖ₑ ^ c * ‖f x‖ₑ ^ q +
        M ^ q * (‖f x - f y‖ₑ ^ q / ‖x - y‖ₑ ^ c)) := by
  have hχd : ‖χ x - χ y‖ₑ ≤ min ((K : ℝ≥0∞) * ‖x - y‖ₑ) (2 * M) :=
    le_min (by simpa [eDist_eq_eNorm_sub] using hχ.edist_le_mul x y)
      (eNorm_sub_le.trans (by rw [two_mul]; exact add_le_add (hM _) (hM _)))
  have h1 : ‖χ x • f x - χ y • f y‖ₑ ≤
      min ((K : ℝ≥0∞) * ‖x - y‖ₑ) (2 * M) * ‖f x‖ₑ + M * ‖f x - f y‖ₑ :=
    calc _ = ‖(χ x - χ y) • f x + χ y • (f x - f y)‖ₑ := by
            rw [sub_smul, smul_sub, sub_add_sub_cancel]
      _ ≤ _ := (eNorm_add_le _ _).trans (add_le_add (by rw [eNorm_smul]; gcongr)
        (by rw [eNorm_smul]; gcongr; exact hM _))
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

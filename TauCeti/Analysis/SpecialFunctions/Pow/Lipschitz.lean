/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.EMetricSpace.Lipschitz
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Weighted differences of products

This file gives a pointwise weighted bound on differences of products `χ • f` for bounded
Lipschitz `χ`, used to estimate fractional Sobolev energies.
-/

public section

open scoped ENNReal NNReal

/-- For `q ≥ 0`, a `K`-Lipschitz factor `χ` bounded by `M` satisfies, with `r = ‖x - y‖`,
`‖χ x • f x - χ y • f y‖ ^ q / r ^ c ≤ max 1 (2 ^ (q - 1)) *
(min (K r) (2 M) ^ q / r ^ c * ‖f x‖ ^ q + M ^ q * (‖f x - f y‖ ^ q / r ^ c))`
in the extended nonnegative reals. The constant is `1` for `q ≤ 1` and `2 ^ (q - 1)` for
`q ≥ 1`. -/
theorem LipschitzWith.eNorm_smul_sub_smul_rpow_div_le {G 𝕜 X : Type*}
    [SeminormedAddCommGroup G] [SeminormedRing 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]
    [IsBoundedSMul 𝕜 X] {K M : ℝ≥0} {χ : G → 𝕜} {f : G → X}
    (hχ : LipschitzWith K χ) (hM : ∀ x, ‖χ x‖ₑ ≤ M)
    {q : ℝ} (hq : 0 ≤ q) (c : ℝ) (x y : G) :
    ‖χ x • f x - χ y • f y‖ₑ ^ q / ‖x - y‖ₑ ^ c ≤ max 1 (2 ^ (q - 1)) *
      (min ((K : ℝ≥0∞) * ‖x - y‖ₑ) (2 * M) ^ q / ‖x - y‖ₑ ^ c * ‖f x‖ₑ ^ q +
        M ^ q * (‖f x - f y‖ₑ ^ q / ‖x - y‖ₑ ^ c)) := by
  have hχd : ‖χ x - χ y‖ₑ ≤ min ((K : ℝ≥0∞) * ‖x - y‖ₑ) (2 * M) :=
    le_min (by simpa [eDist_eq_eNorm_sub] using hχ.edist_le_mul x y)
      (eNorm_sub_le.trans (by rw [two_mul]; exact add_le_add (hM _) (hM _)))
  -- The power mean constant `2 ^ (max q 1 - 1)` is `max 1 (2 ^ (q - 1))`, since `y ↦ 2 ^ y` is
  -- monotone.
  have hmono : Monotone fun y : ℝ ↦ (2 : ℝ≥0∞) ^ y := fun _ _ h ↦
    ENNReal.rpow_le_rpow_of_exponent_le one_le_two h
  have hconst : (2 : ℝ≥0∞) ^ (max q 1 - 1) = max 1 (2 ^ (q - 1)) := by
    rw [← max_sub_sub_right, sub_self, max_comm, hmono.map_max, ENNReal.rpow_zero]
  have hadd (a b : ℝ≥0∞) : (a + b) ^ q ≤ max 1 (2 ^ (q - 1)) * (a ^ q + b ^ q) := by
    rw [← hconst]
    exact ENNReal.rpow_add_le_two_rpow_max_sub_one_mul_rpow_add_rpow a b hq
  have h1 : ‖χ x • f x - χ y • f y‖ₑ ≤
      min ((K : ℝ≥0∞) * ‖x - y‖ₑ) (2 * M) * ‖f x‖ₑ + M * ‖f x - f y‖ₑ :=
    calc _ = ‖(χ x - χ y) • f x + χ y • (f x - f y)‖ₑ := by
            rw [sub_smul, smul_sub, sub_add_sub_cancel]
      _ ≤ _ := (eNorm_add_le _ _).trans (add_le_add (eNorm_smul_le.trans (by gcongr))
        (eNorm_smul_le.trans (by gcongr; exact hM _)))
  calc _ ≤ (min ((K : ℝ≥0∞) * ‖x - y‖ₑ) (2 * M) * ‖f x‖ₑ + M * ‖f x - f y‖ₑ) ^ q /
        ‖x - y‖ₑ ^ c := by gcongr
    _ ≤ max 1 (2 ^ (q - 1)) * ((min ((K : ℝ≥0∞) * ‖x - y‖ₑ) (2 * M) * ‖f x‖ₑ) ^ q +
        (M * ‖f x - f y‖ₑ) ^ q) / ‖x - y‖ₑ ^ c := by
      gcongr; exact hadd _ _
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.mul_rpow_of_nonneg _ _ hq]
      simp only [div_eq_mul_inv]
      ring

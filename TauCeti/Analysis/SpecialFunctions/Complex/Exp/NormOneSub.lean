/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# A lower bound for the distance from a complex exponential to one

`Complex.le_norm_one_sub_exp` bounds the denominator of a geometric series when the
absolute angle is at least the radial decay parameter. The proof follows B. Braams,
`lean-COMB`, file `COMB/Asymptotics/HardyRamanujan/MinorArc.lean`,
<https://github.com/bjbraams/lean-COMB>.
-/

public section

open scoped Real

namespace Complex

/-- For `t ≤ 1 / 11` and `t ≤ |θ| ≤ π`, the point `e^{-(t + iθ)}` has distance at least
`11 t / 10` from `1`. -/
theorem le_norm_one_sub_exp {t θ : ℝ} (ht : t ≤ 1 / 11) (hθ1 : t ≤ |θ|) (hθ2 : |θ| ≤ π) :
    11 / 10 * t ≤ ‖1 - cexp (-(t + θ * I))‖ := by
  rcases le_or_gt t 0 with ht0 | ht0
  · exact (by linarith : 11 / 10 * t ≤ 0).trans (norm_nonneg _)
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  set r := Real.exp (-t)
  have hr : 1 - t ≤ r := Real.one_sub_le_exp_neg t
  have hr' : r ≤ 1 + -t + (-t) ^ 2 / 2 := Real.exp_le_one_add_add_sq_div_two_of_nonpos (by linarith)
  have hre : (cexp (-(t + θ * I))).re = r * Real.cos θ := by simp [exp_re, r]
  have hnorm : ‖1 - cexp (-(t + θ * I))‖ ^ 2 = (1 - r) ^ 2 + 2 * r * (1 - Real.cos θ) := by
    have hn : ‖cexp (-(t + θ * I))‖ = r := by simp [norm_exp, r]
    rw [← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq (cexp _), hn, one_mul, conj_re, hre,
      normSq_one]
    ring
  have hπ : π ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hcos : t ^ 2 / 5 ≤ 1 - Real.cos θ := by
    have hθ : t ^ 2 ≤ θ ^ 2 := sq_abs θ ▸ pow_le_pow_left₀ ht0.le hθ1 2
    calc t ^ 2 / 5 = 2 / 10 * t ^ 2 := by ring
      _ ≤ 2 / π ^ 2 * θ ^ 2 := by gcongr
      _ ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one_sub_mul_cos_sq hθ2]
  have h1 : (21 / 22 * t) ^ 2 ≤ (1 - r) ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have h2 : 2 * (10 / 11) * (t ^ 2 / 5) ≤ 2 * r * (1 - Real.cos θ) := by
    gcongr
    linarith
  rw [hnorm]
  linarith [sq_nonneg t]

end Complex

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# A lower bound for the distance from a complex exponential to one

`Complex.le_norm_one_sub_exp` bounds the denominator of a geometric series when the
absolute angle is at least the radial decay parameter. The proof follows B. Braams,
`lean-COMB`, file `COMB/Asymptotics/HardyRamanujan/MinorArc.lean`,
<https://github.com/bjbraams/lean-COMB>.

At `q = e^{-(t + iθ)}` with `0 < t ≤ 1 / 11` and `t ≤ |θ| ≤ π` it gives
`‖(1 - q)⁻¹‖ ≤ 10 / (11 t)` (`Complex.norm_inv_one_sub_exp_le`) and, since
`q / (1 - q²) = (1 / (1 - q) - 1 / (1 + q)) / 2` with `Re (1 / (1 + q)) ≥ 0`,
`Re (q / (1 - q²)) ≤ 5 / (11 t)` (`Complex.re_exp_div_one_sub_exp_sq_le`). Subtracting the value at
`θ = 0` gives the minor-arc estimate `Complex.re_exp_div_one_sub_exp_sq_sub_le` for partitions.

For factors `1 + w` of products over the closed unit disc, `Complex.norm_one_add_le_mul_exp`
bounds `‖1 + w‖` by `(1 + ‖w‖) exp ((Re w - ‖w‖) / 4)`.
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

/-- For `0 < t ≤ 1 / 11` and `t ≤ |θ| ≤ π`, `‖(1 - e^{-(t + iθ)})⁻¹‖ ≤ 10 / (11 t)`. -/
theorem norm_inv_one_sub_exp_le {t θ : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 11) (hθ1 : t ≤ |θ|)
    (hθ2 : |θ| ≤ π) : ‖(1 - cexp (-(t + θ * I)))⁻¹‖ ≤ 10 / (11 * t) := by
  rw [norm_inv, show 10 / (11 * t) = (11 / 10 * t)⁻¹ by field_simp]
  exact inv_anti₀ (by positivity) (le_norm_one_sub_exp ht hθ1 hθ2)

/-- For `0 < t ≤ 1 / 11` and `t ≤ |θ| ≤ π`, `Re (q / (1 - q²)) ≤ 5 / (11 t)` at
`q = e^{-(t + iθ)}`. -/
theorem re_exp_div_one_sub_exp_sq_le {t θ : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 11) (hθ1 : t ≤ |θ|)
    (hθ2 : |θ| ≤ π) :
    (cexp (-(t + θ * I)) / (1 - cexp (-(t + θ * I)) ^ 2)).re ≤ 5 / (11 * t) := by
  set q := cexp (-(t + θ * I))
  -- `q / (1 - q²) = (1 / (1 - q) - 1 / (1 + q)) / 2`, where `Re (1 / (1 + q)) ≥ 0`.
  have hq1 : ‖q‖ < 1 := by simpa [norm_exp, q] using ht0
  have hne : 1 - q ≠ 0 := TauCeti.one_sub_ne_zero_of_norm_lt_one hq1
  have hne' : 1 + q ≠ 0 := by
    simpa [sub_eq_add_neg] using
      TauCeti.one_sub_ne_zero_of_norm_lt_one (x := -q) (by rwa [norm_neg])
  have hsplit : q / (1 - q ^ 2) = ((1 - q)⁻¹ - (1 + q)⁻¹) / 2 := by
    rw [show 1 - q ^ 2 = (1 - q) * (1 + q) by ring]
    field_simp
    ring
  have hA := (re_le_norm _).trans (norm_inv_one_sub_exp_le ht0 ht hθ1 hθ2)
  have hB : 0 ≤ ((1 + q)⁻¹).re := by
    refine inv_re_nonneg.2 ?_
    have := neg_le_of_abs_le ((abs_re_le_norm q).trans hq1.le)
    simp only [add_re, one_re]
    linarith
  have : 10 / (11 * t) / 2 = 5 / (11 * t) := by field_simp; norm_num
  rw [hsplit, div_ofNat_re, sub_re]
  linarith

/-- On minor arcs, the real part of `q / (1 - q²)` minus its value at `‖q‖` is at most
`1/2 - 1/(22t)` for `q = e^{-(t + iθ)}`. -/
theorem re_exp_div_one_sub_exp_sq_sub_le {t θ : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 11)
    (hθ1 : t ≤ |θ|) (hθ2 : |θ| ≤ π) :
    (cexp (-(t + θ * I)) / (1 - cexp (-(t + θ * I)) ^ 2)).re -
      Real.exp (-t) / (1 - Real.exp (-t) ^ 2) ≤ 1 / 2 - 1 / (22 * t) := by
  refine (sub_le_sub (re_exp_div_one_sub_exp_sq_le ht0 ht hθ1 hθ2)
    (TauCeti.one_div_sub_one_div_two_le_exp_neg_div_one_sub_exp_neg_sq t)).trans_eq ?_
  field_simp
  ring

/-- On the closed unit disc, `‖1 + w‖ ≤ (1 + ‖w‖) exp ((Re w - ‖w‖) / 4)`. -/
theorem norm_one_add_le_mul_exp {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖1 + w‖ ≤ (1 + ‖w‖) * Real.exp ((w.re - ‖w‖) / 4) := by
  -- With `d = ‖w‖ - Re w ≥ 0`, `‖1 + w‖² = (1 + ‖w‖)² - 2d`, while `(1 + ‖w‖)² ≤ 4` and
  -- `exp (-d / 2) ≥ 1 - d / 2`.
  have hd : 0 ≤ ‖w‖ - w.re := sub_nonneg.2 (re_le_norm w)
  have hsq : ‖1 + w‖ ^ 2 = (1 + ‖w‖) ^ 2 - 2 * (‖w‖ - w.re) := by
    have h := norm_one_add_ofReal_mul_sq w 1
    rw [ofReal_one, one_mul] at h
    linear_combination h
  have hexp : Real.exp ((w.re - ‖w‖) / 4) ^ 2 = Real.exp (-((‖w‖ - w.re) / 2)) := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  have h1 := Real.add_one_le_exp (-((‖w‖ - w.re) / 2))
  have h4 : (1 + ‖w‖) ^ 2 ≤ 4 := by nlinarith [norm_nonneg w]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, hexp, hsq]
  nlinarith [sq_nonneg (1 + ‖w‖)]

end Complex

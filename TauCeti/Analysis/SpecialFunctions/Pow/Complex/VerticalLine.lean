/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Complex.VerticalStrip.Line.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Principal powers along two opposite vertical lines

Bounds and decay for principal powers of `w + it` and `z − it`, `t : ℝ`. The comparison
`Complex.norm_add_I_mul_le_mul_norm_sub_I_mul` of the two norms gives a comparison of their real
powers, hence a bound for the product `(w + it)^{−a} (z − it)^{−b}` by a power of `‖z − it‖`. These
estimates control integrands such as that of Cauchy's Beta integral.

## Main results

* `Complex.exists_norm_add_I_mul_rpow_le`: for `Re w, Re z ≠ 0`, `‖w + it‖ ^ σ ≤ C ‖z − it‖ ^ σ`.
* `Complex.exists_norm_add_I_mul_cpow_mul_sub_I_mul_cpow_le`: for `Re w, Re z ≠ 0`,
  `‖(w + it)^{−a} (z − it)^{−b}‖ ≤ C ‖z − it‖^{−Re (a + b)}`.
* `Complex.tendsto_add_I_mul_cpow_mul_sub_I_mul_cpow_cocompact`: for all `w`, `z` and
  `Re (a + b) > 0`, `(w + it)^{−a} (z − it)^{−b} → 0` as `|t| → ∞`.
-/

public section

open Asymptotics Filter
open scoped Topology

namespace Complex

/-- For `Re w ≠ 0`, `Re z ≠ 0` and real `σ`, `‖w + it‖ ^ σ` is at most a constant multiple of
`‖z − it‖ ^ σ`, uniformly in `t : ℝ`. -/
theorem exists_norm_add_I_mul_rpow_le (w : ℂ) {z : ℂ} (hw : w.re ≠ 0) (hz : z.re ≠ 0) (σ : ℝ) :
    ∃ C, ∀ t : ℝ, ‖w + I * t‖ ^ σ ≤ C * ‖z - I * t‖ ^ σ := by
  rcases le_total 0 σ with hσ | hσ
  · refine ⟨(1 + ‖w + z‖ / |z.re|) ^ σ, fun t => ?_⟩
    rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_add_I_mul_le_mul_norm_sub_I_mul w hz t) hσ
  · refine ⟨(1 + ‖z + w‖ / |w.re|)⁻¹ ^ σ, fun t => ?_⟩
    have hK : 0 < 1 + ‖z + w‖ / |w.re| := by positivity
    have h := norm_add_I_mul_le_mul_norm_sub_I_mul z hw (-t)
    rw [ofReal_neg, mul_neg, ← sub_eq_add_neg, sub_neg_eq_add] at h
    rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
    exact Real.rpow_le_rpow_of_nonpos
      (mul_pos (inv_pos.2 hK) (norm_sub_I_mul_pos z hz t))
      ((inv_mul_le_iff₀ hK).2 h) hσ

/-- For `Re w ≠ 0` and `Re z ≠ 0`, `‖(w + it)^{−a} (z − it)^{−b}‖` is at most a constant multiple
of `‖z − it‖ ^ (−Re (a + b))`, uniformly in `t : ℝ`. -/
theorem exists_norm_add_I_mul_cpow_mul_sub_I_mul_cpow_le {w z : ℂ} (hw : w.re ≠ 0)
    (hz : z.re ≠ 0) (a b : ℂ) :
    ∃ C, ∀ t : ℝ, ‖(w + I * t) ^ (-a) * (z - I * t) ^ (-b)‖ ≤
      C * ‖z - I * t‖ ^ (-(a + b).re) := by
  obtain ⟨C, hC⟩ := exists_norm_add_I_mul_rpow_le w hw hz (-a).re
  refine ⟨C * Real.exp (Real.pi * |(-a).im|) * Real.exp (Real.pi * |(-b).im|), fun t => ?_⟩
  have hx := norm_sub_I_mul_pos z hz t
  have h₁ := (norm_cpow_le_mul_exp (w + I * t) (-a)).trans
    (mul_le_mul_of_nonneg_right (hC t) (Real.exp_nonneg _))
  have h₂ := norm_cpow_le_mul_exp (z - I * t) (-b)
  rw [norm_mul, ← neg_re, neg_add, add_re, Real.rpow_add hx]
  refine (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans_eq ?_
  ring

/-- For all complex `w`, `z` and `Re (a + b) > 0`, `(w + it)^{−a} (z − it)^{−b}` tends to `0` as
`|t| → ∞`, `t` real. -/
theorem tendsto_add_I_mul_cpow_mul_sub_I_mul_cpow_cocompact (w z : ℂ) {a b : ℂ}
    (hab : 0 < (a + b).re) :
    Tendsto (fun t : ℝ => (w + I * t) ^ (-a) * (z - I * t) ^ (-b)) (cocompact ℝ) (𝓝 0) := by
  -- Both `w + it` and `z − it` have the form `c + s t` with `‖s‖ = 1`, of the order of `t`.
  have hlin (c : ℂ) {s : ℂ} (hs : ‖s‖ = 1) :
      (fun t : ℝ => c + s * t) =Θ[cocompact ℝ] fun t : ℝ => t := by
    have hn (t : ℝ) : ‖s * t‖ = ‖t‖ := by rw [norm_mul, hs, one_mul, norm_real]
    refine (IsEquivalent.refl.const_add_of_norm_tendsto_atTop ?_).isTheta.trans
      (.of_norm_eventuallyEq_norm (.of_forall hn))
    exact (tendsto_norm_cocompact_atTop (E := ℝ)).congr fun t => (hn t).symm
  have hpow (c : ℂ) {s : ℂ} (hs : ‖s‖ = 1) (p : ℂ) :
      (fun t : ℝ => (c + s * t) ^ p) =Θ[cocompact ℝ] fun t : ℝ => ‖t‖ ^ p.re := by
    refine (isTheta_cpow_const_rpow fun _ _ => ?_).trans ((hlin c hs).norm_left.norm_right.rpow
      (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ => norm_nonneg _))
    filter_upwards [(hlin c hs).eq_zero_iff,
      tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with t h ht h0
    exact norm_pos_iff.1 ht (h.1 h0)
  have hz := hpow z (s := -I) (by simp) (-b)
  simp only [neg_mul, ← sub_eq_add_neg] at hz
  refine ((hpow w norm_I (-a)).mul hz).isBigO.trans_tendsto ?_
  refine ((tendsto_rpow_neg_atTop hab).comp (tendsto_norm_cocompact_atTop (E := ℝ))).congr' ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with t ht
  simp only [Function.comp_apply, ← Real.rpow_add ht, add_re, neg_re, neg_add]

end Complex

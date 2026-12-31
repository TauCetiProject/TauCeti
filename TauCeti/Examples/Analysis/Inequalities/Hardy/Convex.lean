/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Calculus.Deriv.PositivePart
import TauCeti.Analysis.Normed.Module.InfDist
import TauCeti.MeasureTheory.Constructions.HaarToSphere.Inner

/-!
# Hardy's inequality for the distance to the boundary: explicit checks

Hardy's inequality on an open convex set `Ω` (`TauCeti.hardy_fderiv_infEDist_compl_le`) bounds
`∫_Ω (|u| / d)^p` by `(p / (p - 1))^p ∫_Ω ‖Du‖^p`, where `d` is the distance to the complement
of `Ω`. This file evaluates its two sides on one function, and shows why its proof is restricted to
real functions.

## An explicit function on an interval

Let `Ω = (0, 1)` and `p = 2`, and let `u(t) = (t - 1/4)³ (3/4 - t)³` for `1/4 ≤ t ≤ 3/4` and
`u(t) = 0` otherwise. This is a `C²` function supported in `Ω`, and `d(t) = min(t, 1 - t)`. Then

`∫_Ω (|u| / d)² = 1867655 / 968884224 - (729 / 262144) log 2 ≈ 5.194 · 10⁻⁸`,
`4 ∫_Ω |u'|² = 1 / 394240 ≈ 2.537 · 10⁻⁶`.

## Averaging over directions

The proof of the inequality recovers `‖Du(x)‖^p` from the average of `|Du(x) v|^p` over the unit
vectors `v`: for a linear functional `L` this average is `‖L‖^p A`, where `A` is the average of
`|⟪e, v⟫|^p` for any unit vector `e`. In dimension `n` and for `p = 2`, `A = 1 / n`
(`TauCeti.lintegral_toSphere_eNorm_inner_sq`). For linear maps with values in other normed spaces
the formula can fail. If `L` is a linear isometry of a space of dimension at least two and `p > 0`,
then `‖L v‖ = 1` for every unit vector `v`, so the average is `1`, whereas `‖L‖ = 1` and `A < 1`.

## Main results

* `TauCeti.Examples.HardyConvex.contDiff_testFunction` and
  `TauCeti.Examples.HardyConvex.tsupport_testFunction_subset`: `u` is an admissible function.
* `TauCeti.Examples.HardyConvex.lintegral_testFunction_div_infEDist_sq` and
  `TauCeti.Examples.HardyConvex.four_mul_lintegral_deriv_testFunction_sq`: the values of the two
  sides.
* `TauCeti.Examples.HardyConvex.lintegral_testFunction_div_infEDist_sq_lt`: their comparison.
* `TauCeti.Examples.HardyConvex.eNorm_rpow_mul_lintegral_lt_lintegral_linearIsometry`: averaging
  over directions fails for linear isometries.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace

namespace TauCeti.Examples.HardyConvex

/-! ### The test function -/

/-- The function `(t - 1/4)³ (3/4 - t)³` on `[1/4, 3/4]`, extended by zero. -/
def testFunction (t : ℝ) : ℝ := max ((t - 1 / 4) * (3 / 4 - t)) 0 ^ 3

private theorem mul_nonpos_of_notMem {t : ℝ} (ht : t ∉ Icc (1 / 4 : ℝ) (3 / 4)) :
    (t - 1 / 4) * (3 / 4 - t) ≤ 0 := by
  rcases not_and_or.1 ht with h | h <;> nlinarith

/-- The defining formula of the test function. -/
theorem testFunction_def (t : ℝ) : testFunction t = max ((t - 1 / 4) * (3 / 4 - t)) 0 ^ 3 := (rfl)

/-- The test function on `[1/4, 3/4]`. -/
theorem testFunction_of_mem {t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    testFunction t = (t - 1 / 4) ^ 3 * (3 / 4 - t) ^ 3 := by
  rw [testFunction_def, max_eq_left (mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 ht.2)), mul_pow]

/-- The test function vanishes outside `[1/4, 3/4]`. -/
theorem testFunction_of_notMem {t : ℝ} (ht : t ∉ Icc (1 / 4 : ℝ) (3 / 4)) :
    testFunction t = 0 := by
  rw [testFunction_def, max_eq_right (mul_nonpos_of_notMem ht), zero_pow three_ne_zero]

/-- The derivative of the test function. -/
theorem hasDerivAt_testFunction (t : ℝ) :
    HasDerivAt testFunction (3 * max ((t - 1 / 4) * (3 / 4 - t)) 0 ^ 2 * (1 - 2 * t)) t := by
  have h : HasDerivAt (fun t : ℝ ↦ (t - 1 / 4) * (3 / 4 - t)) (1 - 2 * t) t :=
    (((hasDerivAt_id t).sub_const _).mul ((hasDerivAt_id t).const_sub _)).congr_deriv (by
      simp only [id_eq]
      ring)
  exact_mod_cast h.max_zero_pow (n := 3) (by norm_num)

/-- The test function is of class `C²`. -/
theorem contDiff_testFunction : ContDiff ℝ 2 testFunction :=
  (contDiff_max_zero_pow (m := 2) (n := 3) (by norm_num)).comp (by fun_prop)

/-- The support of the test function lies in `[1/4, 3/4]`. -/
theorem tsupport_testFunction_subset_Icc : tsupport testFunction ⊆ Icc (1 / 4) (3 / 4) :=
  closure_minimal (fun _ ht ↦ not_not.1 fun h ↦ ht (testFunction_of_notMem h)) isClosed_Icc

/-- The support of the test function lies in the open interval `(0, 1)`. -/
theorem tsupport_testFunction_subset : tsupport testFunction ⊆ Ioo 0 1 :=
  tsupport_testFunction_subset_Icc.trans (Icc_subset_Ioo (by norm_num) (by norm_num))

/-! ### The two sides of the inequality -/

/-- A lower integral over `(0, 1)` of a function that vanishes off `[1/4, 3/4]`. -/
private theorem setLIntegral_eq_ofReal {f : ℝ → ℝ≥0∞} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (1 / 4) (3 / 4))) (hg0 : ∀ t, 0 ≤ g t)
    (hfg : ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4), f t = ENNReal.ofReal (g t))
    (hf : ∀ t ∉ Icc (1 / 4 : ℝ) (3 / 4), f t = 0) :
    ∫⁻ t in Ioo 0 1, f t = ENNReal.ofReal (∫ t in (1 / 4 : ℝ)..(3 / 4), g t) := by
  have hs : Function.support f ⊆ Icc (1 / 4) (3 / 4) := fun t ht ↦ not_not.1 fun h ↦ ht (hf t h)
  rw [setLIntegral_eq_of_support_subset
      (hs.trans (Icc_subset_Ioo (by norm_num) (by norm_num))),
    ← setLIntegral_eq_of_support_subset hs,
    setLIntegral_congr_fun measurableSet_Icc hfg,
    ← ofReal_integral_eq_lintegral_ofReal hg.integrableOn_Icc (.of_forall hg0),
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num)]

/-- The integral of `(u(t) / t)²` over the left half `[1/4, 1/2]` of the support of `u`. -/
private theorem integral_sq_div_id :
    ∫ t in (1 / 4 : ℝ)..(1 / 2), ((t - 1 / 4) ^ 3 * (3 / 4 - t) ^ 3 / t) ^ 2 =
      1867655 / 1937768448 - 729 / 524288 * Real.log 2 := by
  have hpos {t : ℝ} (ht : t ∈ uIcc (1 / 4 : ℝ) (1 / 2)) : 0 < t := by
    rw [uIcc_of_le (by norm_num)] at ht
    linarith [ht.1]
  -- An antiderivative, from the expansion of the integrand in powers of `t`.
  let F (t : ℝ) : ℝ := -(729 / 16777216) * t⁻¹ - 729 / 524288 * Real.log t + 10449 / 524288 * t -
    5535 / 65536 * t ^ 2 + 61695 / 196608 * t ^ 3 - 3717 / 4096 * t ^ 4 + 10159 / 5120 * t ^ 5 -
    413 / 128 * t ^ 6 + 6855 / 1792 * t ^ 7 - 205 / 64 * t ^ 8 + 43 / 24 * t ^ 9 - 3 / 5 * t ^ 10 +
    1 / 11 * t ^ 11
  have hF (t : ℝ) (ht : t ∈ uIcc (1 / 4 : ℝ) (1 / 2)) :
      HasDerivAt F (((t - 1 / 4) ^ 3 * (3 / 4 - t) ^ 3 / t) ^ 2) t := by
    have h0 := (hpos ht).ne'
    have hp (c : ℝ) (n : ℕ) := (hasDerivAt_pow n t).const_mul c
    refine ((((((((((((((hasDerivAt_inv h0).const_mul _).fun_sub
      ((Real.hasDerivAt_log h0).const_mul _)).fun_add ((hasDerivAt_id' t).const_mul _)).fun_sub
      (hp _ 2)).fun_add (hp _ 3)).fun_sub (hp _ 4)).fun_add (hp _ 5)).fun_sub (hp _ 6)).fun_add
      (hp _ 7)).fun_sub (hp _ 8)).fun_add (hp _ 9)).fun_sub (hp _ 10)).fun_add
      (hp _ 11)).congr_deriv ?_
    field_simp
    ring
  have hc : ContinuousOn (fun t : ℝ ↦ ((t - 1 / 4) ^ 3 * (3 / 4 - t) ^ 3 / t) ^ 2)
      (uIcc (1 / 4) (1 / 2)) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ (t - 1 / 4) ^ 3 * (3 / 4 - t) ^ 3).continuousOn.div
      continuousOn_id fun t ht ↦ (hpos ht).ne').pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc.intervalIntegrable]
  have h2 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have h4 : Real.log (1 / 4) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  simp only [F, h2, h4]
  ring

/-- The left side of Hardy's inequality with exponent `2` on the interval `(0, 1)`, for the test
function. -/
theorem lintegral_testFunction_div_infEDist_sq :
    ∫⁻ t in Ioo 0 1, (‖testFunction t‖ₑ / infEDist t (Ioo 0 1)ᶜ) ^ 2 =
      ENNReal.ofReal (1867655 / 968884224 - 729 / 262144 * Real.log 2) := by
  let g (t : ℝ) : ℝ := ((t - 1 / 4) ^ 3 * (3 / 4 - t) ^ 3 / min t (1 - t)) ^ 2
  have hpos {t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) (3 / 4)) : 0 < min t (1 - t) :=
    lt_min (by linarith [ht.1]) (by linarith [ht.2])
  have hg : ContinuousOn g (Icc (1 / 4) (3 / 4)) :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ (hpos ht).ne').pow 2
  have hint {a b : ℝ} (ha : a ∈ Icc (1 / 4 : ℝ) (3 / 4)) (hb : b ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
      IntervalIntegrable g volume a b :=
    (hg.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hleft : ∫ t in (1 / 4 : ℝ)..(1 / 2), g t =
      1867655 / 1937768448 - 729 / 524288 * Real.log 2 := by
    rw [← integral_sq_div_id]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num)] at ht
    simp only [g, min_eq_left (by linarith [ht.2] : t ≤ 1 - t)]
  -- The reflection `t ↦ 1 - t` exchanges the two halves of the support.
  have hright : ∫ t in (1 / 2 : ℝ)..(3 / 4), g t = ∫ t in (1 / 4 : ℝ)..(1 / 2), g t := by
    have h := intervalIntegral.integral_comp_sub_left g (a := 1 / 4) (b := 1 / 2) 1
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [g, sub_sub_cancel, min_comm (1 - t)]
    ring
  rw [setLIntegral_eq_ofReal hg (fun t ↦ sq_nonneg _) (fun t ht ↦ ?_)
      fun t ht ↦ by simp [testFunction_of_notMem ht],
    ← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
      (hint (by norm_num) (by norm_num)) (hint (by norm_num) (by norm_num)), hright, hleft]
  · congr 1
    ring
  · have hu : 0 ≤ (t - 1 / 4) ^ 3 * (3 / 4 - t) ^ 3 :=
      mul_nonneg (pow_nonneg (sub_nonneg.2 ht.1) 3) (pow_nonneg (sub_nonneg.2 ht.2) 3)
    rw [infEDist_compl_Ioo, sub_zero, testFunction_of_mem ht, Real.eNorm_of_nonneg hu,
      ← ENNReal.ofReal_div_of_pos (hpos ht), ← ENNReal.ofReal_pow (div_nonneg hu (hpos ht).le)]

/-- The right side of Hardy's inequality with exponent `2` on the interval `(0, 1)`, for the test
function. -/
theorem four_mul_lintegral_deriv_testFunction_sq :
    4 * ∫⁻ t in Ioo 0 1, ‖deriv testFunction t‖ₑ ^ 2 = ENNReal.ofReal (1 / 394240) := by
  have hI : ∫ t in (1 / 4 : ℝ)..(3 / 4), (3 * ((t - 1 / 4) * (3 / 4 - t)) ^ 2 * (1 - 2 * t)) ^ 2 =
      1 / 1576960 := by
    -- Centre the interval at `0`.
    have h := intervalIntegral.integral_comp_sub_right
      (fun s : ℝ ↦ 36 * s ^ 2 * (1 / 16 - s ^ 2) ^ 4) (a := 1 / 4) (b := 3 / 4) (1 / 2)
    have he (s : ℝ) : 36 * s ^ 2 * (1 / 16 - s ^ 2) ^ 4 = 9 / 16384 * s ^ 2 - 9 / 256 * s ^ 4 +
        27 / 32 * s ^ 6 - 9 * s ^ 8 + 36 * s ^ 10 := by ring
    have hc {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) : IntervalIntegrable g volume a b :=
      hg.intervalIntegrable _ _
    calc _ = ∫ t in (1 / 4 : ℝ)..(3 / 4), 36 * (t - 1 / 2) ^ 2 * (1 / 16 - (t - 1 / 2) ^ 2) ^ 4 :=
          intervalIntegral.integral_congr fun t _ ↦ by ring
      _ = 1 / 1576960 := by
          rw [h]
          simp only [he]
          rw [intervalIntegral.integral_add (hc (by fun_prop) _ _) (hc (by fun_prop) _ _),
            intervalIntegral.integral_sub (hc (by fun_prop) _ _) (hc (by fun_prop) _ _),
            intervalIntegral.integral_add (hc (by fun_prop) _ _) (hc (by fun_prop) _ _),
            intervalIntegral.integral_sub (hc (by fun_prop) _ _) (hc (by fun_prop) _ _)]
          simp only [intervalIntegral.integral_const_mul, integral_pow]
          norm_num
  rw [setLIntegral_eq_ofReal
    (g := fun t ↦ (3 * ((t - 1 / 4) * (3 / 4 - t)) ^ 2 * (1 - 2 * t)) ^ 2)
    (by fun_prop) (fun t ↦ sq_nonneg _) (fun t ht ↦ ?_) (fun t ht ↦ ?_), hI,
    ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
  · norm_num
  · rw [(hasDerivAt_testFunction t).deriv,
      max_eq_left (mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 ht.2)), ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  · rw [(hasDerivAt_testFunction t).deriv, max_eq_right (mul_nonpos_of_notMem ht)]
    simp

/-- On the interval `(0, 1)`, Hardy's inequality with exponent `2`, whose constant is `4`, is strict
for the test function. -/
theorem lintegral_testFunction_div_infEDist_sq_lt :
    ∫⁻ t in Ioo 0 1, (‖testFunction t‖ₑ / infEDist t (Ioo 0 1)ᶜ) ^ 2 <
      4 * ∫⁻ t in Ioo 0 1, ‖deriv testFunction t‖ₑ ^ 2 := by
  rw [lintegral_testFunction_div_infEDist_sq, four_mul_lintegral_deriv_testFunction_sq]
  refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 ?_
  linarith [Real.log_two_gt_d9]

/-! ### Averaging over directions -/

/-- For a linear isometry `L` of a space `E` of dimension at least two, the integral of `‖L v‖^p`
over the unit sphere is larger than `‖L‖^p` times the integral of `|⟪e, v⟫|^p`, for any unit vector
`e`. For a linear functional the two are equal (`TauCeti.lintegral_toSphere_eNorm_apply_rpow`). -/
theorem eNorm_rpow_mul_lintegral_lt_lintegral_linearIsometry {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure]
    (hn : 1 < Module.finrank ℝ E) {p : ℝ} (hp : 0 < p) {e : E} (he : ‖e‖ = 1) (L : E →ₗᵢ[ℝ] F) :
    ‖L.toContinuousLinearMap‖ₑ ^ p *
        ∫⁻ v : sphere (0 : E) 1, ‖⟪e, (v : E)⟫‖ₑ ^ p ∂μ.toSphere <
      ∫⁻ v : sphere (0 : E) 1, ‖L v‖ₑ ^ p ∂μ.toSphere := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (zero_lt_one.trans hn)
  have hL : ‖L.toContinuousLinearMap‖ₑ = 1 := by simp [← ofReal_norm, L.norm_toContinuousLinearMap]
  have hv (v : sphere (0 : E) 1) : ‖L v‖ₑ = 1 := by simp [← ofReal_norm]
  have he' : ‖e‖ₑ = 1 := by simp [← ofReal_norm, he]
  simpa [hL, hv, he'] using lintegral_toSphere_eNorm_inner_rpow_lt (μ := μ) hn hp
    (norm_ne_zero_iff.1 (he.trans_ne one_ne_zero))

end TauCeti.Examples.HardyConvex

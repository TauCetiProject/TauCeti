/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.Analysis.Normed.Algebra.PowerSeries.Truncation
import TauCeti.Analysis.Normed.Field.NatCast
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Convergence of the logarithm series in a Banach algebra

Mathlib defines the logarithm `NormedSpace.log x = ∑ n ≥ 1, (-1)^(n+1) / n • (x - 1)^n` as the
sum of `NormedSpace.logSeries` at `x - 1`. This file establishes the convergence and analyticity
of `NormedSpace.logSeries` and `NormedSpace.log`: over any nontrivially normed field the radius
of convergence of `NormedSpace.logSeries` is at least one. Over a characteristic-zero field the
series represents `NormedSpace.log` on the unit ball about one, so `NormedSpace.log` is analytic
at one; in other characteristics `NormedSpace.log` is Mathlib's junk value `0` on a nontrivial
algebra, so it is analytic there too.
It supplies the local logarithm needed to define the Baker–Campbell–Hausdorff map near the
origin.

In a complete normed algebra over a normed field of characteristic zero, the series for
`log (1 + z)` converges uniformly on each closed ball `‖z‖ ≤ r` with `r < 1`, even when
the scalar norm is trivial.

## Main results

* `NormedSpace.logSeries_apply`: the homogeneous terms of `NormedSpace.logSeries`.
* `NormedSpace.logSeries_partialSum_three`: its third partial sum, `u - 2⁻¹ • u ^ 2`.
* `NormedSpace.one_le_logSeries_radius`: the radius of convergence is at least one.
* `NormedSpace.hasSum_log_of_norm_sub_one_lt_one`: the series converges to `NormedSpace.log y`
  for `‖y - 1‖ < 1`.
* `NormedSpace.tendstoUniformlyOn_logSeries`: in characteristic zero the series for
  `log (1 + z)` converges uniformly on each closed ball `‖z‖ ≤ r` with `r < 1`.
* `NormedSpace.log_hasFPowerSeriesOnBall`: the series represents `NormedSpace.log` on the
  unit ball about one.
* `NormedSpace.analyticOnNhd_log_ball_one`: `NormedSpace.log` is analytic on `Metric.ball 1 1`.
* `NormedSpace.analyticAt_log_one`: `NormedSpace.log` is analytic at one.
* `NormedSpace.hasDerivAt_log_one`, `NormedSpace.eventually_log_ne_zero`: over a complete
  nontrivially normed field of characteristic zero, `log` has derivative `1` at one, so it does
  not vanish on a punctured neighbourhood of one.
* `NormedSpace.tendsto_log_of_tendsto_one`: the logarithms of a family tending to `1` tend to `0`.
* `NormedSpace.norm_log_le_neg_log_one_sub`: `‖NormedSpace.log y‖ ≤ -Real.log (1 - ‖y - 1‖)`
  for `‖y - 1‖ < 1`.
* `NormedSpace.norm_log_one_add_sub_self_le`: linear truncation remainder
  `‖log (1 + x) - x‖ ≤ ‖x‖ ^ 2 * (1 - ‖x‖)⁻¹ / 2` for `‖x‖ < 1`.
* `SemiconjBy.log_right`: `SemiconjBy a x y` passes to logarithms on `‖x - 1‖ < 1` and
  `‖y - 1‖ < 1`.
* `NormedSpace.isBigO_log_one_add_sub_quadratic`: `log (1 + u) - (u - 2⁻¹ • u ^ 2)` is
  `O(‖u‖ ^ 3)` at the origin.
* `NormedSpace.exists_log_one_add_eq_add_mul`: quadratic truncation remainder
  `log (1 + u) = u - 2⁻¹ • (u * u) + u * r` with `‖r‖ ≤ 2 * ‖u‖ ^ 2` for `‖u‖ ≤ 1 / 2`.
-/

public section

open Asymptotics Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace NormedSpace

section Algebra

variable (𝕂 A : Type*) [Field 𝕂] [Ring A] [Algebra 𝕂 A]
variable [TopologicalSpace A] [IsTopologicalRing A]

/-- The homogeneous terms of `logSeries`. -/
@[simp]
theorem logSeries_apply {n : ℕ} (v : Fin n → A) :
    logSeries 𝕂 A n v = ((-1 : 𝕂) ^ (n + 1) / n) • (List.ofFn v).prod := by
  simp only [logSeries, smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply]

/-- The third partial sum of the series for `log (1 + u)` is the quadratic truncation
`u - 2⁻¹ • u ^ 2`. -/
@[simp]
theorem logSeries_partialSum_three (u : A) :
    (logSeries 𝕂 A).partialSum 3 u = u - (2⁻¹ : 𝕂) • u ^ 2 := by
  simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, logSeries_apply, List.ofFn_const, List.prod_replicate]
  norm_num [neg_div, neg_smul, sub_eq_add_neg]

end Algebra

variable (𝕂 A : Type*) [NormedField 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A]
  [CompleteSpace A] [CharZero 𝕂] in
/-- In a complete normed algebra over a normed field of characteristic zero, the partial sums
of the logarithm series converge uniformly to `log (1 + z)` on `‖z‖ ≤ r` for `0 ≤ r < 1`. -/
theorem tendstoUniformlyOn_logSeries {r : ℝ≥0} (hr : r < 1) :
    TendstoUniformlyOn (fun n (z : A) ↦ ∑ k ∈ Finset.range n,
      ((-1) ^ (k + 1) / k : 𝕂) • z ^ k) (fun z ↦ log (1 + z)) atTop
      (Metric.closedBall 0 r) := by
  -- For r < s < 1, the factor (r / s)ⁿ absorbs the growth of ‖n⁻¹‖.
  obtain ⟨s, hrs, hs⟩ := exists_between (NNReal.coe_lt_one.mpr hr)
  have hs₀ := r.coe_nonneg.trans_lt hrs
  have hcoeff := NormedField.tendsto_norm_inv_natCast_mul_pow 𝕂
    (div_nonneg r.coe_nonneg hs₀.le) ((div_lt_one hs₀).mpr hrs)
  simp only [log_eq_tsum 𝕂, add_sub_cancel_left]
  refine tendstoUniformlyOn_tsum_nat_eventually (summable_geometric_of_lt_one hs₀.le hs) ?_
  filter_upwards [eventually_gt_atTop 0, hcoeff.eventually_lt_const zero_lt_one] with n hn hc z hz
  calc
    _ = ‖(n : 𝕂)⁻¹‖ * ‖z ^ n‖ := by simp [norm_smul, norm_div]
    _ ≤ ‖(n : 𝕂)⁻¹‖ * (r : ℝ) ^ n := by
      gcongr
      exact (norm_pow_le' z hn).trans
        (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hz) n)
    _ ≤ s ^ n := by
      apply (div_le_one (pow_pos hs₀ n)).mp
      simpa only [mul_div_assoc, ← div_pow] using hc.le

section Normed

variable (𝕂 A : Type*) [NontriviallyNormedField 𝕂]
variable [NormedRing A] [NormedAlgebra 𝕂 A]

/-- The radius of `logSeries` is at least one. -/
theorem one_le_logSeries_radius : 1 ≤ (logSeries 𝕂 A).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  have hr1 : (r : ℝ) < 1 := by exact_mod_cast ENNReal.coe_lt_one_iff.1 hr
  obtain ⟨B, hB⟩ := (NormedField.tendsto_norm_inv_natCast_mul_pow 𝕂 r.val_nonneg hr1).bddAbove_range
  refine FormalMultilinearSeries.le_radius_of_bound _ (max B ‖logSeries 𝕂 A 0‖) fun n ↦ ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · calc ‖logSeries 𝕂 A n‖ * (r : ℝ) ^ n ≤ ‖(n : 𝕂)⁻¹‖ * (r : ℝ) ^ n := by
          gcongr
          rw [logSeries_eq_ofScalars]
          refine (FormalMultilinearSeries.ofScalars_norm_le A _ n hn).trans (le_of_eq ?_)
          simp [norm_div, norm_inv]
      _ ≤ B := hB ⟨n, rfl⟩
      _ ≤ max B ‖logSeries 𝕂 A 0‖ := le_max_left _ _

variable [CompleteSpace A]

/-- The series for `log (1 + u)` is summable in the open unit ball. -/
theorem logSeries_summable_of_norm_lt_one {u : A} (hu : ‖u‖ < 1) :
    Summable fun n : ℕ ↦ ((-1 : 𝕂) ^ (n + 1) / n) • u ^ n := by
  simpa only [logSeries_apply_eq] using (logSeries 𝕂 A).summable
    (Metric.eball_subset_eball (one_le_logSeries_radius 𝕂 A) (by simpa [← ofReal_norm] using hu))

variable [CharZero 𝕂]

/-- `logSeries` represents `log` throughout the open unit ball about one. -/
theorem log_hasFPowerSeriesOnBall :
    HasFPowerSeriesOnBall (log : A → A) (logSeries 𝕂 A) 1 1 := by
  have h := ((logSeries 𝕂 A).hasFPowerSeriesOnBall
    (one_pos.trans_le (one_le_logSeries_radius 𝕂 A))).mono one_pos (one_le_logSeries_radius 𝕂 A)
  rw [log_eq_logSeries_sum 𝕂]
  simpa only [zero_add] using h.comp_sub 1

variable {A} in
/-- **The logarithm series on the open unit ball about one.** For `‖y - 1‖ < 1`,
`log y = ∑ (-1) ^ (n + 1) (y - 1) ^ n / n`. -/
theorem hasSum_log_of_norm_sub_one_lt_one {y : A} (hy : ‖y - 1‖ < 1) :
    HasSum (fun n : ℕ ↦ ((-1) ^ (n + 1) / n : 𝕂) • (y - 1) ^ n) (log y) := by
  rw [log_eq_tsum 𝕂]
  exact (logSeries_summable_of_norm_lt_one 𝕂 A hy).hasSum

omit [CharZero 𝕂] in
/-- `log` is analytic at one. Outside characteristic zero a nontrivial `𝕂`-algebra admits no
`ℚ`-algebra structure, so `log` is the junk value `0` there. -/
theorem analyticAt_log_one : AnalyticAt 𝕂 (log : A → A) 1 := by
  by_cases hK : CharZero 𝕂
  · exact log_hasFPowerSeriesOnBall 𝕂 A |>.analyticAt
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact (analyticAt_const (v := (0 : A))).congr (.of_forall fun _ ↦ Subsingleton.elim _ _)
  have : IsEmpty (Algebra ℚ A) :=
    ⟨fun _ ↦ hK (have := algebraRat.charZero A; (algebraMap 𝕂 A).charZero)⟩
  exact (analyticAt_const (v := (0 : A))).congr
    (.of_forall fun x ↦ (log_of_isEmpty_algebra_rat x).symm)

omit [NormedRing A] [NormedAlgebra 𝕂 A] [CompleteSpace A] in
variable [CompleteSpace 𝕂] in
/-- Over a complete nontrivially normed field of characteristic zero, `log` has derivative `1` at
one: the linear coefficient of the logarithm series. -/
theorem hasDerivAt_log_one : HasDerivAt (log : 𝕂 → 𝕂) 1 1 := by
  simpa [logSeries_eq_ofScalars, FormalMultilinearSeries.coeff_ofScalars] using
    (log_hasFPowerSeriesOnBall 𝕂 𝕂).hasFPowerSeriesAt.hasDerivAt

omit [NormedRing A] [NormedAlgebra 𝕂 A] [CompleteSpace A] in
variable [CompleteSpace 𝕂] in
/-- Over a complete nontrivially normed field of characteristic zero, `log x ≠ 0` for every `x ≠ 1`
close enough to one. In particular some principal unit has a nonzero logarithm. -/
theorem eventually_log_ne_zero : ∀ᶠ x in 𝓝[≠] (1 : 𝕂), log x ≠ 0 :=
  (hasDerivAt_log_one 𝕂).eventually_ne one_ne_zero

omit [CharZero 𝕂] in
include 𝕂 in
variable {A} in
/-- The logarithms of a family of elements tending to `1` tend to `0`. -/
theorem tendsto_log_of_tendsto_one {ι : Type*} {l : Filter ι} {f : ι → A}
    (hf : Tendsto f l (𝓝 1)) : Tendsto (fun i ↦ log (f i)) l (𝓝 0) := by
  have h := (analyticAt_log_one 𝕂 A).continuousAt.tendsto.comp hf
  rwa [log_one] at h

/-- **The quadratic Taylor estimate for the Banach algebra logarithm.**  The difference
`log (1 + u) - (u - 2⁻¹ • u ^ 2)` is `O(‖u‖ ^ 3)` as `u → 0`. -/
theorem isBigO_log_one_add_sub_quadratic :
    (fun u : A ↦ log (1 + u) - (u - (2⁻¹ : 𝕂) • u ^ 2)) =O[𝓝 (0 : A)] fun u ↦ ‖u‖ ^ 3 := by
  simpa only [logSeries_partialSum_three] using
    (log_hasFPowerSeriesOnBall 𝕂 A).hasFPowerSeriesAt.isBigO_sub_partialSum_pow 3

/-- `log` is analytic on the open unit ball about one. -/
theorem analyticOnNhd_log_ball_one :
    AnalyticOnNhd 𝕂 (log : A → A) (Metric.ball 1 1) := by
  simpa only [← ENNReal.ofReal_one, Metric.eball_ofReal] using
    (log_hasFPowerSeriesOnBall 𝕂 A).analyticOnNhd

/-- In a complete normed algebra over an `RCLike` field `𝕂`, for `‖u‖ ≤ 1 / 2`, `log (1 + u)`
after its quadratic truncation `u - 2⁻¹ • (u * u)` factors as `u * r` with `‖r‖ ≤ 2 * ‖u‖ ^ 2`. -/
theorem exists_log_one_add_eq_add_mul {𝕂 B : Type*} [RCLike 𝕂] [NormedRing B] [NormedAlgebra 𝕂 B]
    [CompleteSpace B] {u : B} (hu : ‖u‖ ≤ 2⁻¹) :
    ∃ r : B, log (1 + u) = u - (2⁻¹ : 𝕂) • (u * u) + u * r ∧ ‖r‖ ≤ 2 * ‖u‖ ^ 2 := by
  have hsub : ‖(1 + u) - 1‖ < 1 := by
    rw [add_sub_cancel_left]
    linarith
  have h_log := hasSum_log_of_norm_sub_one_lt_one 𝕂 hsub
  rw [add_sub_cancel_left] at h_log
  have hc (k : ℕ) : ‖((-1) ^ (k + 3 + 1) / ((k + 3 : ℕ) : 𝕂))‖ ≤ 1 := by
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, RCLike.norm_natCast]
    exact div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ k + 3 by omega)) (Nat.cast_nonneg _)
  obtain ⟨r, h_eq, hr⟩ := h_log.exists_eq_sum_range_three_add_mul hc hu
  have h_sum3 : ∑ i ∈ Finset.range 3, (((-1 : 𝕂) ^ (i + 1) / (i : 𝕂)) • u ^ i) =
      u - (2⁻¹ : 𝕂) • (u * u) := by
    simpa only [FormalMultilinearSeries.partialSum, logSeries_apply_eq, pow_two] using
      logSeries_partialSum_three 𝕂 B u
  exact ⟨r, h_sum3 ▸ h_eq, by linarith⟩

end Normed

/-- On the open unit ball about one, `‖log y‖ ≤ -Real.log (1 - ‖y - 1‖)`. -/
theorem norm_log_le_neg_log_one_sub {A : Type*} [NormedRing A] [NormedAlgebra ℚ A]
    [CompleteSpace A] {y : A} (hy : ‖y - 1‖ < 1) :
    ‖log y‖ ≤ -Real.log (1 - ‖y - 1‖) := by
  have hreal := Real.hasSum_pow_div_natCast (x := ‖y - 1‖) (by rwa [abs_of_nonneg (norm_nonneg _)])
  refine (hasSum_log_of_norm_sub_one_lt_one ℚ hy).norm_le_of_bounded hreal fun k ↦ ?_
  rcases k with _ | k
  · simp
  · refine (norm_smul_le _ _).trans ?_
    simp only [norm_div, norm_pow, norm_neg, norm_one, one_pow, ← Rat.norm_cast_real,
      Rat.cast_natCast, Real.norm_natCast, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (norm_pow_le' (y - 1) k.succ_pos) (Nat.cast_nonneg _)

/-- In a complete normed `ℚ`-algebra, `log (1 + x)` differs from its linear term `x` by at most
`‖x‖ ^ 2 * (1 - ‖x‖)⁻¹ / 2` when `‖x‖ < 1`. This is the analogue of
`Complex.norm_log_one_add_sub_self_le`. For the remainder after the quadratic term see
`NormedSpace.exists_log_one_add_eq_add_mul`. -/
theorem norm_log_one_add_sub_self_le {A : Type*} [NormedRing A] [NormedAlgebra ℚ A]
    [CompleteSpace A] {x : A} (hx : ‖x‖ < 1) :
    ‖log (1 + x) - x‖ ≤ ‖x‖ ^ 2 * (1 - ‖x‖)⁻¹ / 2 := by
  have hlog := hasSum_log_of_norm_sub_one_lt_one ℚ (y := 1 + x) (by rwa [add_sub_cancel_left])
  rw [add_sub_cancel_left] at hlog
  have hc (k : ℕ) : ‖(-1 : ℚ) ^ (k + (0 + 2) + 1) / ((k + (0 + 2) : ℕ) : ℚ)‖ ≤ 2⁻¹ := by
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div, ← Rat.norm_cast_real,
      Rat.cast_natCast, Real.norm_natCast]
    exact inv_anti₀ two_pos (by exact_mod_cast Nat.le_add_left 2 k)
  obtain ⟨r, h_eq, hr⟩ := hlog.exists_eq_sum_range_add_mul 0 hc hx
  have hsub : log (1 + x) - x = x * r := by
    rw [h_eq]
    simp [Finset.sum_range_succ]
  calc ‖log (1 + x) - x‖ ≤ ‖x‖ * (2⁻¹ * ‖x‖ ^ (0 + 1) * (1 - ‖x‖)⁻¹) :=
        hsub ▸ (norm_mul_le x r).trans (by gcongr)
    _ = ‖x‖ ^ 2 * (1 - ‖x‖)⁻¹ / 2 := by ring

/-- On the open unit ball about one, `SemiconjBy a x y` passes to logarithms. -/
theorem _root_.SemiconjBy.log_right {A : Type*} [NormedRing A] [NormedAlgebra ℚ A]
    [CompleteSpace A]
    {a x y : A} (h : SemiconjBy a x y) (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) :
    SemiconjBy a (log x) (log y) := by
  have hsub : SemiconjBy a (x - 1) (y - 1) := by
    rw [SemiconjBy, mul_sub, sub_mul, mul_one, one_mul, h.eq]
  have hL := (hasSum_log_of_norm_sub_one_lt_one ℚ hx).mul_left a
  have hR := (hasSum_log_of_norm_sub_one_lt_one ℚ hy).mul_right a
  exact hL.unique (hR.congr_fun fun k ↦ by
    rw [mul_smul_comm, smul_mul_assoc, (hsub.pow_right k).eq])

end NormedSpace

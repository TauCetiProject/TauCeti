/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Normed.Algebra.Logarithm

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Analysis.Analytic.Constructions
import TauCeti.Analysis.Normed.Field.NatCast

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

## Main results

* `NormedSpace.logSeries_apply`: the homogeneous terms of `NormedSpace.logSeries`.
* `NormedSpace.logSeries_partialSum_three`: its third partial sum, `u - 2⁻¹ • u ^ 2`.
* `NormedSpace.one_le_logSeries_radius`: the radius of convergence is at least one.
* `NormedSpace.hasSum_log_of_norm_sub_one_lt_one`: the series converges to `NormedSpace.log y`
  for `‖y - 1‖ < 1`.
* `NormedSpace.log_hasFPowerSeriesOnBall`: the series represents `NormedSpace.log` on the
  unit ball about one.
* `NormedSpace.analyticAt_log_one`: `NormedSpace.log` is analytic at one.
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

section Normed

variable (𝕂 A : Type*) [NontriviallyNormedField 𝕂]
variable [NormedRing A] [NormedAlgebra 𝕂 A]

/-- The radius of `logSeries` is at least one. -/
theorem one_le_logSeries_radius : 1 ≤ (logSeries 𝕂 A).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  have hr1 : (r : ℝ) < 1 := by exact_mod_cast ENNReal.coe_lt_one_iff.1 hr
  obtain ⟨B, hB⟩ := (NormedField.tendsto_norm_inv_natCast_mul_pow 𝕂 r.property hr1).bddAbove_range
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

/-- **The quadratic Taylor estimate for the Banach algebra logarithm.**  The difference
`log (1 + u) - (u - 2⁻¹ • u ^ 2)` is `O(‖u‖ ^ 3)` as `u → 0`. -/
theorem isBigO_log_one_add_sub_quadratic :
    (fun u : A ↦ log (1 + u) - (u - (2⁻¹ : 𝕂) • u ^ 2)) =O[𝓝 (0 : A)] fun u ↦ ‖u‖ ^ 3 := by
  simpa only [logSeries_partialSum_three] using
    (log_hasFPowerSeriesOnBall 𝕂 A).hasFPowerSeriesAt.isBigO_sub_partialSum_pow 3

/-- In a complete real normed algebra, for `‖u‖ ≤ 1 / 2`, `log (1 + u)` after its quadratic
truncation `u - 2⁻¹ • (u * u)` factors as `u * r` with `‖r‖ ≤ 2 * ‖u‖ ^ 2`. -/
theorem exists_log_one_add_eq_add_mul {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {u : B} (hu : ‖u‖ ≤ 2⁻¹) :
    ∃ r : B, log (1 + u) = u - (2⁻¹ : ℝ) • (u * u) + u * r ∧ ‖r‖ ≤ 2 * ‖u‖ ^ 2 := by
  have hsub : ‖(1 + u) - 1‖ < 1 := by
    rw [add_sub_cancel_left]
    linarith
  let term (k : ℕ) : B := ((-1 : ℝ) ^ ((k + 3) + 1) / ((k + 3 : ℕ) : ℝ)) • u ^ (k + 2)
  have h_geom : HasSum (fun k : ℕ ↦ ‖u‖ ^ 2 / 2 ^ k) (2 * ‖u‖ ^ 2) :=
    (hasSum_geometric_two' (2 * ‖u‖ ^ 2)).congr_fun fun k ↦ by ring
  have h_term (k : ℕ) : ‖term k‖ ≤ ‖u‖ ^ 2 / 2 ^ k := by
    have h1 : 1 ≤ k + 3 := by omega
    have hpos : 0 < k + 2 := by omega
    have hcoeff : ‖((-1 : ℝ) ^ ((k + 3) + 1) / ((k + 3 : ℕ) : ℝ))‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_nonneg (Nat.cast_nonneg _)]
      exact div_le_one_of_le₀ (by exact_mod_cast h1) (Nat.cast_nonneg _)
    calc ‖term k‖
        ≤ 1 * (‖u‖ ^ k * ‖u‖ ^ 2) := by
          rw [norm_smul, ← pow_add]
          exact mul_le_mul hcoeff (norm_pow_le' u hpos) (norm_nonneg _) zero_le_one
      _ ≤ 1 * ((2⁻¹ : ℝ) ^ k * ‖u‖ ^ 2) := by gcongr
      _ = ‖u‖ ^ 2 / 2 ^ k := by rw [one_mul, inv_pow, div_eq_inv_mul]
  have h_sum := Summable.of_norm_bounded h_geom.summable h_term
  refine ⟨∑' k, term k, ?_, tsum_of_norm_bounded h_geom h_term⟩
  have h_tail := h_sum.hasSum.mul_left u
  have h_log := hasSum_log_of_norm_sub_one_lt_one ℝ hsub
  simp only [add_sub_cancel_left] at h_log
  rw [← hasSum_nat_add_iff' 3] at h_log
  have h_eq := h_log.unique (h_tail.congr_fun fun k ↦ by
    simp only [term, mul_smul_comm, ← pow_succ'])
  have h_sum3 : ∑ i ∈ Finset.range 3, (((-1 : ℝ) ^ (i + 1) / (i : ℝ)) • u ^ i) =
      u - (2⁻¹ : ℝ) • (u * u) := by
    simpa only [FormalMultilinearSeries.partialSum, logSeries_apply_eq, pow_two] using
      logSeries_partialSum_three ℝ B u
  rw [h_sum3] at h_eq
  exact eq_add_of_sub_eq' h_eq

end Normed

end NormedSpace

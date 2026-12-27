/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Logarithm

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.GelfandRadius
import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic
import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse

/-!
# The Banach algebra logarithm under a spectral radius condition

In a real or complex Banach algebra the logarithm series `log x = ∑ (-1)^(n+1) (x - 1)ⁿ / n`
converges, and `exp (log x) = x`, as soon as the Gelfand radius `lim ‖(x - 1)ⁿ‖^(1/n)` is less
than one, however large the norm of `x - 1` is. In a complex Banach algebra the Gelfand radius is
the spectral radius. This is the form in which the logarithm enters backward error analysis of
matrix functions, where `x - 1` is a residual whose spectral radius, not its norm, is controlled.

## Main results

* `NormedSpace.hasSum_log_of_gelfandRadius_sub_one_lt_one`: over any nontrivially normed field
  of characteristic zero, the logarithm series converges to `log x` when the Gelfand radius
  `lim ‖(x - 1)ⁿ‖^(1/n)` is less than one; over `ℂ` this is `ρ(x - 1) < 1`.
* `NormedSpace.exp_log_of_gelfandRadius_sub_one_lt_one`: in a real Banach algebra,
  `exp (log x) = x` when the Gelfand radius of `x - 1` is less than one.
* `NormedSpace.exp_log_of_spectralRadius_sub_one_lt_one`: in a complex Banach algebra,
  `exp (log x) = x` when `ρ(x - 1) < 1`.
* `Commute.exp_add_log_exp_neg_mul`: if `x` and `y` commute and the Gelfand radius of
  `e^{-x} y - 1` is less than one, then `y = exp (x + log (e^{-x} y))`.

## Implementation notes

Write `u = x - 1`. The series `t ↦ ∑ (-1)^(n+1) tⁿ uⁿ / n` in the real variable `t` has radius
of convergence at least `1 / r(u) > 1`, where `r(u) = lim ‖uⁿ‖^(1/n)` is the Gelfand radius, and it
sums to `log (1 + t u)`. So `t ↦ exp (log (1 + t u))` and `t ↦ 1 + t u` are analytic on an
interval containing `0` and `1`.
They agree near `0` by `NormedSpace.exp_log_of_norm_sub_one_lt_one`, hence at `t = 1` by the
identity theorem.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008, (1.1), p. 2.
-/

public section

open Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- The power series `t ↦ ∑ ((-1) ^ (n + 1) / n) • tⁿ • uⁿ` of `t ↦ log (1 + t • u)`. -/
private def logOneAddSmulSeries (u : 𝔸) : FormalMultilinearSeries ℝ ℝ 𝔸 :=
  fun n ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (((-1) ^ (n + 1) / n : ℝ) • u ^ n)

omit [CompleteSpace 𝔸] in
/-- The radius of `logOneAddSmulSeries u` is at least `1 / gelfandRadius u`. -/
private theorem le_radius_logOneAddSmulSeries (u : 𝔸) {r : ℝ≥0}
    (hr : gelfandRadius u * r < 1) : (r : ℝ≥0∞) ≤ (logOneAddSmulSeries u).radius := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  have hr0' : (0 : ℝ) < r := by positivity
  obtain ⟨C, -, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt u
    (r := (r : ℝ)⁻¹) (by rwa [← one_div, lt_div_iff₀ hr0'])
  refine FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ ?_
  have hc : ‖((-1) ^ (n + 1) / n : ℝ)‖ ≤ 1 := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · simpa using inv_le_one_of_one_le₀ (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  calc ‖logOneAddSmulSeries u n‖ * (r : ℝ) ^ n
      ≤ ‖u ^ n‖ * (r : ℝ) ^ n := by
        gcongr
        rw [logOneAddSmulSeries, ContinuousMultilinearMap.norm_mkPiRing]
        exact (norm_smul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hc)
    _ ≤ C * (r : ℝ)⁻¹ ^ n * (r : ℝ) ^ n := by gcongr; exact hC n
    _ = C := by rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hr0'.ne', one_pow, mul_one]

/-- **The logarithm series under a spectral radius condition.** If the Gelfand radius
`lim ‖(x - 1)ⁿ‖^(1/n)` is less than one, then `log x = ∑ (-1) ^ (n + 1) (x - 1) ^ n / n`,
whatever the norm of `x - 1`. Over `ℂ` the hypothesis is `ρ(x - 1) < 1`, by
`spectralRadius_eq_gelfandRadius`. -/
theorem hasSum_log_of_gelfandRadius_sub_one_lt_one (𝕂 : Type*) [NontriviallyNormedField 𝕂]
    [CharZero 𝕂] {A : Type*} [NormedRing A] [NormedAlgebra 𝕂 A] [CompleteSpace A] {x : A}
    (hx : gelfandRadius (x - 1) < 1) :
    HasSum (fun n : ℕ ↦ ((-1) ^ (n + 1) / n : 𝕂) • (x - 1) ^ n) (log x) := by
  rw [log_eq_tsum 𝕂]
  refine Summable.hasSum ?_
  have := FormalMultilinearSeries.summable_norm_coeff_smul_pow_of_gelfandRadius_lt
    (logSeries 𝕂 𝕂) (a := x - 1) ?_
  · refine this.of_norm.congr fun n ↦ ?_
    simp [logSeries_eq_ofScalars]
  · exact (ENNReal.ofReal_lt_one.2 hx).trans_le (one_le_logSeries_radius 𝕂 𝕂)

/-- **`exp ∘ log` under a Gelfand radius condition.** In a real Banach algebra, if the Gelfand
radius `lim ‖(x - 1)ⁿ‖^(1/n)` is less than one, then `exp (log x) = x`, whatever the norm of
`x - 1`. -/
theorem exp_log_of_gelfandRadius_sub_one_lt_one {x : 𝔸}
    (hx : gelfandRadius (x - 1) < 1) : exp (log x) = x := by
  set u := x - 1 with hu
  set P := logOneAddSmulSeries u
  -- a radius `R > 1` of convergence of `P`
  obtain ⟨R, hR1, hRu⟩ : ∃ R : ℝ≥0, 1 < R ∧ gelfandRadius u * R < 1 := by
    have := gelfandRadius_nonneg u
    refine ⟨(2 / (1 + gelfandRadius u)).toNNReal, ?_, ?_⟩
    · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_one,
        one_lt_div (by positivity)]
      linarith
    · rw [Real.coe_toNNReal _ (by positivity), mul_div_assoc', div_lt_one (by positivity)]
      linarith
  have hR0 : (0 : ℝ≥0∞) < R := by simpa using zero_lt_one.trans hR1
  have hPR : (R : ℝ≥0∞) ≤ P.radius := le_radius_logOneAddSmulSeries u hRu
  have hP := (P.hasFPowerSeriesOnBall (hR0.trans_le hPR)).mono hR0 hPR
  -- on the interval of radius `R`, the sum of `P` is `t ↦ log (1 + t • u)`
  have hsum : ∀ t ∈ Metric.eball (0 : ℝ) R, P.sum t = log (1 + t • u) := by
    intro t _
    simp only [log_eq_tsum ℝ, add_sub_cancel_left, FormalMultilinearSeries.sum]
    refine tsum_congr fun n ↦ ?_
    simp [P, logOneAddSmulSeries, smul_pow, smul_comm (t ^ n)]
  have hF : AnalyticOnNhd ℝ (fun t : ℝ ↦ exp (P.sum t)) (Metric.eball 0 R) := fun t ht ↦
    (exp_analytic (P.sum t)).comp (hP.analyticOnNhd t (by simpa using ht))
  have hG : AnalyticOnNhd ℝ (fun t : ℝ ↦ 1 + t • u) (Metric.eball 0 R) := fun _ _ ↦
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have h1 : (1 : ℝ) ∈ Metric.eball 0 R := by simpa using hR1
  -- near `0`, `exp (log (1 + t • u)) = 1 + t • u` by the norm condition
  have hev : (fun t : ℝ ↦ exp (P.sum t)) =ᶠ[𝓝 0] fun t ↦ 1 + t • u := by
    have hlim : Tendsto (fun t : ℝ ↦ 1 + t • u) (𝓝 0) (𝓝 1) := by
      simpa using ((continuous_id.smul continuous_const).const_add (1 : 𝔸)).tendsto (0 : ℝ)
    filter_upwards [Metric.eball_mem_nhds 0 hR0,
      hlim.eventually (Metric.ball_mem_nhds 1 one_pos)] with t ht ht'
    rw [hsum t ht]
    exact exp_log_of_norm_sub_one_lt_one (by simpa [dist_eq_norm] using ht')
  have := hF.eqOn_of_preconnected_of_eventuallyEq hG Metric.isPreconnected_eball
    (Metric.mem_eball_self hR0) hev h1
  simpa [hsum 1 h1, hu] using this

/-- **`exp ∘ log` under a spectral radius condition.** In a complex Banach algebra, if
`ρ(x - 1) < 1`, then `exp (log x) = x`, whatever the norm of `x - 1`. -/
theorem exp_log_of_spectralRadius_sub_one_lt_one {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {x : A} (hx : spectralRadius ℂ (x - 1) < 1) : exp (log x) = x :=
  exp_log_of_gelfandRadius_sub_one_lt_one <| by
    rwa [spectralRadius_eq_gelfandRadius, ENNReal.ofReal_lt_one] at hx

/-- A bound below one on the distance to the identity controls both the spectral radius
of the difference and the norm of the logarithm. -/
theorem norm_log_le_of_norm_sub_one_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {y : A} {F : ℝ≥0∞}
    (hy : ‖y - 1‖ ≤ F.toReal) (hF : F < 1) :
    spectralRadius ℂ (y - 1) < 1 ∧ ‖log y‖ ≤ -Real.log (1 - F.toReal) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ _
  have hF' : F.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal (hF.trans ENNReal.one_lt_top).ne
      ENNReal.one_ne_top).mpr hF
  have hy' := hy.trans_lt hF'
  refine ⟨(spectralRadius_le_eNorm ℂ _).trans_lt ?_,
    (norm_log_le_neg_log_one_sub hy').trans (neg_le_neg (Real.log_le_log
      (sub_pos.mpr hF') (sub_le_sub_left hy 1)))⟩
  rwa [← ofReal_norm, ENNReal.ofReal_lt_one]

end NormedSpace

open NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

-- The names `NormedSpace.exp` and `NormedSpace.log` are written in full below: in the `Commute`
-- namespace, `exp` and `log` would resolve to `Commute.exp` and `Commute.log`.
/-- If `x` and `y` commute and the Gelfand radius of `e^{-x} y - 1` is less than one (in a complex
Banach algebra: `ρ(e^{-x} y - 1) < 1`), then `y = exp (x + log (e^{-x} y))`: the logarithm of
`e^{-x} y` measures how far `y` is from `e^x`. -/
theorem Commute.exp_add_log_exp_neg_mul {x y : 𝔸} (h : Commute x y)
    (hy : gelfandRadius (NormedSpace.exp (-x) * y - 1) < 1) :
    NormedSpace.exp (x + NormedSpace.log (NormedSpace.exp (-x) * y)) = y := by
  let +nondep : NormedAlgebra ℚ 𝔸 := TauCeti.normedAlgebraRatOfReal
  have hc : Commute x (NormedSpace.exp (-x) * y) :=
    (Commute.refl x).neg_right.exp_right.mul_right h
  rw [exp_add_of_commute hc.log_right, exp_log_of_gelfandRadius_sub_one_lt_one hy, ← mul_assoc,
    ← exp_add_of_commute (Commute.refl x).neg_right, add_neg_cancel, NormedSpace.exp_zero,
    one_mul]

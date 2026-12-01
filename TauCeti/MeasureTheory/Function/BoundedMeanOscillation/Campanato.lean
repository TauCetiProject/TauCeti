/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
public import TauCeti.MeasureTheory.Function.Campanato
import TauCeti.MeasureTheory.Integral.Average.Oscillation

/-!
# The Campanato space `𝓛^{1,n}` and bounded mean oscillation

Let `μ` be an additive Haar measure on a finite-dimensional real normed space `E` of dimension
`n`. At the endpoint `λ = n` of the Campanato scale, the quantity

`r^(-n) ∫_{B(x, r)} ‖f - f_{x,r}‖`

of `TauCeti.MeasureTheory.campanatoSeminormPow` with `p = 1` is, up to the factor
`μ(B(0, 1))`, the mean oscillation `⨍_{B(x, r)} ‖f - f_{x,r}‖` of `f` on the ball, so on the
whole space the Campanato space `𝓛^{1,n}(E)` is the space of functions of bounded mean
oscillation. This file compares the two seminorms in both directions.

* For every set `Ω`, the Campanato seminorm on `Ω` is at most `2ⁿ⁺¹ μ(B(0, 1))` times the BMO
  seminorm on the whole space
  (`TauCeti.MeasureTheory.campanatoSeminormPow_one_finrank_le_mul_bmoSeminorm`): replacing the
  average over `B(x, r) ∩ Ω` by the average over the open ball `B(x, 2r)` costs a factor `2`,
  and `μ(B(x, 2r)) = 2ⁿ rⁿ μ(B(0, 1))`. So a function of bounded mean oscillation on `E` lies
  in `𝓛^{1,n}(Ω)` for every `Ω`.
* On the whole space, conversely,
  `μ(B(0, 1)) ‖f‖_{BMO} ≤ 2 [f]_{1,n}`
  (`TauCeti.MeasureTheory.mul_bmoSeminorm_le_two_mul_campanatoSeminormPow`),
  since the BMO seminorm is taken over open balls and the Campanato seminorm over closed ones.
* Hence a locally integrable function has bounded mean oscillation exactly when it lies in
  `𝓛^{1,n}(E)` (`TauCeti.MeasureTheory.memBMO_iff_campanatoSeminormPow_one_finrank_ne_top`).

The two inequalities need only measurability of `f`, not integrability: the deviation of `f`
from its average over a set is at most twice its deviation from any constant, whether or not `f`
is integrable there (`TauCeti.setLIntegral_enorm_sub_setAverage_le_two_mul`).

This identification is why Campanato's characterization of Hölder continuity
(`TauCeti.MeasureTheory.exists_holderOnWith_ae_eq_iff_campanatoSeminormPow_ne_top`) needs
`λ > n`: functions of bounded mean oscillation need not be bounded, as `log ‖x‖` shows
(`TauCeti.campanatoSeminormPow_log_norm_ne_top`, `TauCeti.not_exists_holderOnWith_ae_eq_log_norm`).

## References

* S. Campanato, *Proprietà di hölderianità di alcune classi di funzioni*, Ann. Scuola Norm. Sup.
  Pisa (3) 17 (1963), 175–188.
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, Section 5.1.
-/

public section

open Metric Set MeasureTheory Module
open scoped ENNReal

namespace TauCeti

namespace MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- `r^(-n) (2 r)^n = 2^n` for `r > 0`. -/
private theorem ofReal_rpow_neg_mul_ofReal_pow {n : ℕ} {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ (-(n : ℝ))) * ENNReal.ofReal ((2 * r) ^ n) = 2 ^ n := by
  rw [← ENNReal.ofReal_mul (by positivity), mul_pow, Real.rpow_neg hr.le, Real.rpow_natCast,
    mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one, ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat]

/-- **Functions of bounded mean oscillation lie in `𝓛^{1,n}`.** On a finite-dimensional real
normed space of dimension `n` with an additive Haar measure `μ`, the Campanato seminorm of `f`
with exponents `p = 1` and `λ = n` on any set `Ω` is at most `2ⁿ⁺¹ μ(B(0, 1))` times the BMO
seminorm of `f` on the whole space. -/
theorem campanatoSeminormPow_one_finrank_le_mul_bmoSeminorm {Ω : Set E} {f : E → F}
    (hf : AEStronglyMeasurable f (μ.restrict Ω)) :
    campanatoSeminormPow μ Ω 1 (finrank ℝ E) f ≤
      2 ^ (finrank ℝ E + 1) * μ (ball (0 : E) 1) * bmoSeminorm f μ := by
  refine campanatoSeminormPow_le_iff.2 fun x _ r hr => ?_
  simp_rw [ENNReal.rpow_one]
  set B := ball x (2 * r)
  set c := ⨍ z in B, f z ∂μ
  have hB : μ B ≠ ∞ := measure_ball_lt_top.ne
  -- The deviation from the average over the open ball `B(x, 2r)` bounds the mean oscillation on
  -- `closedBall x r ∩ Ω`, and is at most `μ(B(x, 2r)) ‖f‖_{BMO}`.
  have hdev : ∫⁻ y in closedBall x r, ‖f y - ⨍ z in closedBall x r, f z ∂μ.restrict Ω‖ₑ
      ∂μ.restrict Ω ≤ 2 * (μ B * bmoSeminorm f μ) :=
    calc ∫⁻ y in closedBall x r, ‖f y - ⨍ z in closedBall x r, f z ∂μ.restrict Ω‖ₑ ∂μ.restrict Ω
        ≤ 2 * ∫⁻ y in closedBall x r, ‖f y - c‖ₑ ∂μ.restrict Ω :=
          setLIntegral_enorm_sub_setAverage_le_two_mul
            ((Measure.restrict_apply_le _ _).trans_lt measure_closedBall_lt_top).ne
            hf.restrict c
      _ ≤ 2 * ∫⁻ y in B, ‖f y - c‖ₑ ∂μ :=
          mul_le_mul_right (lintegral_mono' (Measure.restrict_mono
            (closedBall_subset_ball (by linarith)) Measure.restrict_le_self) le_rfl) 2
      _ = 2 * (μ B * ⨍⁻ y in B, ‖f y - c‖ₑ ∂μ) := by rw [measure_mul_setLAverage _ hB]
      _ ≤ 2 * (μ B * bmoSeminorm f μ) := by
          gcongr
          exact setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ x (2 * r)
  calc ENNReal.ofReal (r ^ (-(finrank ℝ E : ℝ))) *
        ∫⁻ y in closedBall x r, ‖f y - ⨍ z in closedBall x r, f z ∂μ.restrict Ω‖ₑ ∂μ.restrict Ω
      ≤ ENNReal.ofReal (r ^ (-(finrank ℝ E : ℝ))) * (2 * (μ B * bmoSeminorm f μ)) := by gcongr
    _ = 2 * (ENNReal.ofReal (r ^ (-(finrank ℝ E : ℝ))) *
          ENNReal.ofReal ((2 * r) ^ finrank ℝ E)) * μ (ball (0 : E) 1) * bmoSeminorm f μ := by
        rw [Measure.addHaar_ball_of_pos μ x (by positivity)]
        ring
    _ = 2 ^ (finrank ℝ E + 1) * μ (ball (0 : E) 1) * bmoSeminorm f μ := by
        rw [ofReal_rpow_neg_mul_ofReal_pow hr, pow_succ, mul_comm 2 (2 ^ _)]

/-- **`𝓛^{1,n}(E)` lies in BMO.** On a finite-dimensional real normed space of dimension `n` with
an additive Haar measure `μ`, the BMO seminorm of `f`, taken over open balls, is controlled by
its Campanato seminorm on the whole space with exponents `p = 1` and `λ = n`, taken over closed
balls: `μ(B(0, 1)) ‖f‖_{BMO} ≤ 2 [f]_{1,n}`. -/
theorem mul_bmoSeminorm_le_two_mul_campanatoSeminormPow {f : E → F}
    (hf : AEStronglyMeasurable f μ) :
    μ (ball (0 : E) 1) * bmoSeminorm f μ ≤ 2 * campanatoSeminormPow μ univ 1 (finrank ℝ E) f := by
  set n := finrank ℝ E
  set A := campanatoSeminormPow μ univ 1 n f
  have h1 : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have h1' : μ (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  suffices h : bmoSeminorm f μ ≤ (μ (ball (0 : E) 1))⁻¹ * (2 * A) by
    calc μ (ball (0 : E) 1) * bmoSeminorm f μ
        ≤ μ (ball (0 : E) 1) * ((μ (ball (0 : E) 1))⁻¹ * (2 * A)) := by gcongr
      _ = 2 * A := by rw [← mul_assoc, ENNReal.mul_inv_cancel h1 h1', one_mul]
  refine bmoSeminorm_le fun x r => ?_
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  set B := ball x r
  set s := closedBall x r
  have hrn : ENNReal.ofReal (r ^ n) ≠ 0 := by simp [hr]
  -- The Campanato seminorm bounds the integral over the closed ball `s` by `rⁿ A`.
  have hs : ∫⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ‖ₑ ∂μ ≤ ENNReal.ofReal (r ^ n) * A := by
    have h := le_campanatoSeminormPow (μ := μ) (p := 1) (lam := n) (f := f) (mem_univ x) hr
    simp_rw [ENNReal.rpow_one, Measure.restrict_univ] at h
    calc ∫⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ‖ₑ ∂μ
        = ENNReal.ofReal (r ^ n) * (ENNReal.ofReal (r ^ (-(n : ℝ))) *
            ∫⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ‖ₑ ∂μ) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (r ^ n) * A := by gcongr
  -- Replacing the average over `B` by the average over `s ⊇ B` costs a factor `2`.
  have hB : ∫⁻ y in B, ‖f y - ⨍ z in B, f z ∂μ‖ₑ ∂μ ≤ 2 * (ENNReal.ofReal (r ^ n) * A) :=
    calc ∫⁻ y in B, ‖f y - ⨍ z in B, f z ∂μ‖ₑ ∂μ
        ≤ 2 * ∫⁻ y in B, ‖f y - ⨍ z in s, f z ∂μ‖ₑ ∂μ :=
          setLIntegral_enorm_sub_setAverage_le_two_mul measure_ball_lt_top.ne hf.restrict _
      _ ≤ 2 * ∫⁻ y in s, ‖f y - ⨍ z in s, f z ∂μ‖ₑ ∂μ :=
          mul_le_mul_right (lintegral_mono_set ball_subset_closedBall) 2
      _ ≤ 2 * (ENNReal.ofReal (r ^ n) * A) := by gcongr
  rw [setLAverage_eq, Measure.addHaar_ball_of_pos μ x hr, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl hrn) (Or.inl ENNReal.ofReal_ne_top)]
  calc (ENNReal.ofReal (r ^ n))⁻¹ * (μ (ball (0 : E) 1))⁻¹ *
        ∫⁻ y in B, ‖f y - ⨍ z in B, f z ∂μ‖ₑ ∂μ
      ≤ (ENNReal.ofReal (r ^ n))⁻¹ * (μ (ball (0 : E) 1))⁻¹ *
          (2 * (ENNReal.ofReal (r ^ n) * A)) := by gcongr
    _ = (μ (ball (0 : E) 1))⁻¹ * (2 * A) := by
        rw [mul_comm (ENNReal.ofReal (r ^ n))⁻¹, mul_assoc, mul_left_comm _ 2, ← mul_assoc _ _ A,
          ENNReal.inv_mul_cancel hrn ENNReal.ofReal_ne_top, one_mul]

/-- **`𝓛^{1,n}(E)` is BMO.** On a finite-dimensional real normed space of dimension `n` with an
additive Haar measure, a locally integrable function has bounded mean oscillation exactly when
its Campanato seminorm on the whole space with exponents `p = 1` and `λ = n` is finite. -/
theorem memBMO_iff_campanatoSeminormPow_one_finrank_ne_top {f : E → F}
    (hf : LocallyIntegrable f μ) :
    MemBMO f μ ↔ campanatoSeminormPow μ univ 1 (finrank ℝ E) f ≠ ∞ := by
  rw [memBMO_iff, and_iff_right hf, lt_top_iff_ne_top]
  constructor
  · intro h
    exact ne_top_of_le_ne_top (by finiteness) (campanatoSeminormPow_one_finrank_le_mul_bmoSeminorm
      hf.aestronglyMeasurable.restrict)
  · intro h htop
    have h' := mul_bmoSeminorm_le_two_mul_campanatoSeminormPow hf.aestronglyMeasurable
    rw [htop, ENNReal.mul_top (measure_ball_pos μ 0 one_pos).ne'] at h'
    exact (ENNReal.mul_ne_top ENNReal.ofNat_ne_top h) (top_le_iff.1 h')

end MeasureTheory

end TauCeti

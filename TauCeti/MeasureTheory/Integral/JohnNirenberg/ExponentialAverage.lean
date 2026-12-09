/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.JohnNirenberg
-- Proof-only: a function with vanishing mean oscillation on a set equals its average there.
import TauCeti.MeasureTheory.Integral.Average.Oscillation
-- Proof-only: exponential moments from exponential tails.
import TauCeti.MeasureTheory.Integral.LayerCake
-- Proof-only: closed and open balls agree up to a null set for an additive Haar measure.
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Exponential averages of functions of bounded mean oscillation on cubes

On `ℝⁿ = ι → ℝ` with the sup distance, balls are cubes. For a locally integrable `f` with
`‖f‖_{BMO} ≤ M`, the John–Nirenberg inequality on closed cubes
(`TauCeti.measure_lt_norm_sub_setAverage_closedBall_le`) gives the tail bound

`μ {x ∈ Q : ‖f x - f_Q‖ > s} ≤ 2 exp (-c s) μ Q`, `c = log 2 / (2ⁿ⁺¹ M)`,

on every open cube `Q`, since open and closed cubes differ by a null set
(`TauCeti.measure_lt_norm_sub_setAverage_ball_le_of_bmoSeminorm_le`). Integrating this tail bound
by the layer-cake formula (`TauCeti.lintegral_exp_mul_le_of_measure_lt_le`) gives
`⨍_Q exp (ε ‖f - f_Q‖) ≤ 1 + 2ε / (c - ε)` for `ε < c`, so that

`⨍_Q exp (ε ‖f - f_Q‖) ≤ 2` whenever `3 · 2ⁿ⁺¹ ε M ≤ log 2`

(`TauCeti.setLAverage_exp_mul_norm_sub_setAverage_le_two_of_bmoSeminorm_le`). In particular the
average is at most `2` when `48 · 6ⁿ · e · ε M ≤ 1`, the constant of Hytönen, van Neerven, Veraar
and Weis (`TauCeti.setLAverage_exp_mul_norm_sub_setAverage_le_two_of_mul_le_one`). If the BMO
seminorm vanishes, then `f` agrees almost everywhere on each ball of positive finite measure with
its average there, so every exponential average equals `1`
(`TauCeti.setLAverage_exp_mul_norm_sub_setAverage_eq_one_of_bmoSeminorm_eq_zero`).

The normalization `⨍_Q exp (ε ‖f - f_Q‖) ≤ 2` says that on every cube `f - f_Q` has exponential
Orlicz (Luxemburg) norm at most `ε⁻¹` with respect to the normalized measure, uniformly in `Q`.

## Main results

* `TauCeti.measure_lt_norm_sub_setAverage_ball_le_of_bmoSeminorm_le`: the John–Nirenberg tail
  bound on open cubes for a function with `‖f‖_{BMO} ≤ M`.
* `TauCeti.setLAverage_exp_mul_norm_sub_setAverage_le_two_of_bmoSeminorm_le`: the exponential
  average on every cube is at most `2` when `3 · 2ⁿ⁺¹ ε M ≤ log 2`.
* `TauCeti.setLAverage_exp_mul_norm_sub_setAverage_le_two_of_mul_le_one`: the same under
  `48 · 6ⁿ · e · ε M ≤ 1`.
* `TauCeti.setLAverage_exp_mul_norm_sub_setAverage_eq_one_of_bmoSeminorm_eq_zero`: for a vanishing
  BMO seminorm the exponential averages equal `1`.

## References

* F. John and L. Nirenberg, *On functions of bounded mean oscillation*, Comm. Pure Appl. Math.
  **14** (1961), 415–426.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, Section 3.2, pp. 196–199.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal NNReal

section PseudoMetricSpace

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {μ : Measure X} {f : X → F}

/-- **Exponential averages of a function with vanishing BMO seminorm.** If `‖f‖_{BMO} = 0`, then
on every ball `B` of positive finite measure `f` agrees almost everywhere with its average `f_B`,
so `⨍_B exp (ε ‖f - f_B‖) = 1` for every `ε`. -/
theorem setLAverage_exp_mul_norm_sub_setAverage_eq_one_of_bmoSeminorm_eq_zero {c : X} {r : ℝ}
    (hf : AEStronglyMeasurable f (μ.restrict (ball c r))) (h : bmoSeminorm f μ = 0) (ε : ℝ)
    (h0 : μ (ball c r) ≠ 0) (htop : μ (ball c r) ≠ ∞) :
    ⨍⁻ x in ball c r, ENNReal.ofReal (Real.exp (ε * ‖f x - ⨍ y in ball c r, f y ∂μ‖)) ∂μ = 1 := by
  have hae := ae_restrict_eq_setAverage_of_setLAverage_enorm_sub_setAverage_eq_zero hf htop
    (le_antisymm ((setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ c r).trans h.le) zero_le)
  rw [setLAverage_eq, lintegral_congr_ae (g := fun _ => 1) (hae.mono fun x hx => by simp [hx]),
    lintegral_one, Measure.restrict_apply_univ, ENNReal.div_self h0 htop]

end PseudoMetricSpace

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {μ : Measure (ι → ℝ)} [μ.IsAddHaarMeasure] {f : (ι → ℝ) → E}

/-- **The John–Nirenberg inequality for functions of bounded mean oscillation on cubes.** On
`ℝⁿ = ι → ℝ`, `n ≥ 1`, with the sup distance and an additive Haar measure `μ`, let `f` be locally
integrable with `‖f‖_{BMO} ≤ M`. Then on every cube `Q` (open ball) and for every `s`,

`μ {x ∈ Q : ‖f x - f_Q‖ > s} ≤ 2 exp (-(log 2) s / (2ⁿ⁺¹ M)) μ Q`. -/
theorem measure_lt_norm_sub_setAverage_ball_le_of_bmoSeminorm_le [Nonempty ι]
    (hf : LocallyIntegrable f μ) {M : ℝ≥0} (hM : bmoSeminorm f μ ≤ M) (c : ι → ℝ) (r s : ℝ) :
    μ {x ∈ ball c r | s < ‖f x - ⨍ y in ball c r, f y ∂μ‖} ≤
      ENNReal.ofReal (2 * Real.exp (-(Real.log 2 * s / (2 ^ (Fintype.card ι + 1) * M)))) *
        μ (ball c r) := by
  -- Closed and open balls agree up to a null set, so the BMO bound applies to closed balls.
  have hMc : ∀ y ρ, closedBall y ρ ⊆ closedBall c r →
      ⨍⁻ x in closedBall y ρ, ‖f x - ⨍ z in closedBall y ρ, f z ∂μ‖ₑ ∂μ ≤ M := fun y ρ _ => by
    rw [μ.restrict_closedBall_eq_restrict_ball y ρ]
    exact (setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ y ρ).trans hM
  have hJN := measure_lt_norm_sub_setAverage_closedBall_le
    (hf.integrableOn_isCompact (isCompact_closedBall c r)) hMc s
  rw [μ.restrict_closedBall_eq_restrict_ball c r,
    measure_congr (μ.addHaar_closedBall_ae_eq_ball c r)] at hJN
  refine (measure_mono fun x hx => ?_).trans hJN
  exact ⟨ball_subset_closedBall hx.1, hx.2⟩

/-- **Exponential integrability of functions of bounded mean oscillation, normalized.** On
`ℝⁿ = ι → ℝ` with the sup distance and an additive Haar measure `μ`, let `f` be locally integrable
with `‖f‖_{BMO} ≤ M`. If `3 · 2ⁿ⁺¹ ε M ≤ log 2`, then on every cube `Q` (open ball),

`⨍_Q exp (ε ‖f - f_Q‖) ≤ 2`. -/
theorem setLAverage_exp_mul_norm_sub_setAverage_le_two_of_bmoSeminorm_le
    (hf : LocallyIntegrable f μ) {M : ℝ≥0} (hM : bmoSeminorm f μ ≤ M) {ε : ℝ}
    (hε : 3 * 2 ^ (Fintype.card ι + 1) * ε * M ≤ Real.log 2) (c : ι → ℝ) (r : ℝ) :
    ⨍⁻ x in ball c r, ENNReal.ofReal (Real.exp (ε * ‖f x - ⨍ y in ball c r, f y ∂μ‖)) ∂μ ≤ 2 := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  set B := ball c r
  have h0 : μ B ≠ 0 := (measure_ball_pos μ c hr).ne'
  have htop : μ B ≠ ∞ := measure_ball_lt_top.ne
  rw [setLAverage_eq, ENNReal.div_le_iff h0 htop]
  -- In dimension zero, or for `ε ≤ 0`, the integrand is at most `1`.
  have hle_one (h : ∀ x, ENNReal.ofReal (Real.exp (ε * ‖f x - ⨍ y in B, f y ∂μ‖)) ≤ 1) :
      ∫⁻ x in B, ENNReal.ofReal (Real.exp (ε * ‖f x - ⨍ y in B, f y ∂μ‖)) ∂μ ≤ 2 * μ B :=
    calc _ ≤ ∫⁻ _ in B, 1 ∂μ := lintegral_mono h
      _ = μ B := by rw [setLIntegral_const, one_mul]
      _ ≤ 2 * μ B := le_mul_of_one_le_left' one_le_two
  rcases le_or_gt ε 0 with hε0 | hε0
  · exact hle_one fun x => ENNReal.ofReal_le_one.2
      (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hε0 (norm_nonneg _)))
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine hle_one fun x => ?_
    have hfc : f = fun _ => f c := funext fun y => congrArg f (Subsingleton.elim _ _)
    rw [hfc, setAverage_const h0 htop, sub_self, norm_zero, mul_zero, Real.exp_zero,
      ENNReal.ofReal_one]
  -- Replace `M` by the largest admissible bound `M'`, for which the John–Nirenberg rate is `3ε`.
  set K : ℝ := 2 ^ (Fintype.card ι + 1)
  have hK : 0 < K := by positivity
  set M' : ℝ := Real.log 2 / (3 * K * ε)
  have hM'0 : 0 < M' := by positivity
  have hMM' : bmoSeminorm f μ ≤ M'.toNNReal := by
    refine hM.trans (ENNReal.coe_le_coe.2 (Real.le_toNNReal_iff_coe_le hM'0.le |>.2 ?_))
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hrate (s : ℝ) : Real.log 2 * s / (K * M') = 3 * ε * s := by
    simp only [M']
    field_simp
  -- Integrate the tail bound `μ {x ∈ B : s < ‖f x - f_B‖} ≤ 2 exp (-3ε s) μ B`.
  have hexp := lintegral_exp_mul_le_of_measure_lt_le (ν := μ.restrict B)
    (g := fun x => ‖f x - ⨍ y in B, f y ∂μ‖) (ae_of_all _ fun _ => norm_nonneg _)
    ((hf.aestronglyMeasurable.restrict.sub aestronglyMeasurable_const).norm.aemeasurable)
    (a := 2 * μ B) (c := 3 * ε) (σ := ε) (by linarith) fun s _ => by
      rw [Measure.restrict_apply' measurableSet_ball, inter_comm]
      refine (measure_lt_norm_sub_setAverage_ball_le_of_bmoSeminorm_le hf hMM' c r s).trans_eq ?_
      rw [Real.coe_toNNReal _ hM'0.le, hrate, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      ring
  have hhalf : ε / (3 * ε - ε) = 2⁻¹ := by
    field_simp
    ring
  rw [Measure.restrict_apply_univ, hhalf, ENNReal.ofReal_inv_of_pos zero_lt_two,
    ENNReal.ofReal_ofNat, mul_assoc, mul_comm (μ B), ← mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul] at hexp
  exact hexp.trans_eq (two_mul _).symm

/-- **Exponential integrability of functions of bounded mean oscillation**, with the constant of
Hytönen, van Neerven, Veraar and Weis. On `ℝⁿ = ι → ℝ` with the sup distance and an additive Haar
measure `μ`, let `f` be locally integrable with `‖f‖_{BMO} ≤ M`. If `48 · 6ⁿ · e · ε M ≤ 1`, then
on every cube `Q` (open ball),

`⨍_Q exp (ε ‖f - f_Q‖) ≤ 2`. -/
theorem setLAverage_exp_mul_norm_sub_setAverage_le_two_of_mul_le_one
    (hf : LocallyIntegrable f μ) {M : ℝ≥0} (hM : bmoSeminorm f μ ≤ M) {ε : ℝ}
    (hε : 48 * 6 ^ Fintype.card ι * Real.exp 1 * ε * M ≤ 1) (c : ι → ℝ) (r : ℝ) :
    ⨍⁻ x in ball c r, ENNReal.ofReal (Real.exp (ε * ‖f x - ⨍ y in ball c r, f y ∂μ‖)) ∂μ ≤ 2 := by
  refine setLAverage_exp_mul_norm_sub_setAverage_le_two_of_bmoSeminorm_le hf hM ?_ c r
  set n := Fintype.card ι
  rcases le_or_gt (ε * M) 0 with hεM | hεM
  · calc 3 * 2 ^ (n + 1) * ε * M = 3 * 2 ^ (n + 1) * (ε * M) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hεM
      _ ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  -- `3 · 2ⁿ⁺¹ = 6 · 2ⁿ ≤ 6 · 6ⁿ · e`, and `1 / 8 ≤ 1 - 2⁻¹ ≤ log 2`.
  have h26 : (2 : ℝ) ^ n ≤ 6 ^ n * Real.exp 1 :=
    (pow_le_pow_left₀ zero_le_two (by norm_num) n).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp zero_le_one))
  have hlog := Real.one_sub_inv_le_log_of_pos (zero_lt_two (α := ℝ))
  calc 3 * 2 ^ (n + 1) * ε * M = 6 * 2 ^ n * (ε * M) := by ring
    _ ≤ 6 * (6 ^ n * Real.exp 1) * (ε * M) := by gcongr
    _ = 48 * 6 ^ n * Real.exp 1 * ε * M / 8 := by ring
    _ ≤ Real.log 2 := by linarith

end TauCeti

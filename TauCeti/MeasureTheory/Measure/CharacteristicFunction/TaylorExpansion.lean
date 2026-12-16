/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# A Gaussian bound for a characteristic function near the origin

Let `X` be a real random variable with mean `0` and second moment `1`, and `φ` the characteristic
function of its law. Mathlib's second-order Taylor expansion `taylor_charFun_two` says that
`φ(t) = 1 - t² / 2 + o(t²)` as `t → 0`. Absorbing the error into half of the quadratic term
gives `‖φ(t)‖ ≤ 1 - t² / 4 ≤ exp (-t² / 4)` for all `t` near `0`.

This bound dominates the powers `φ(u / √n)ⁿ` by the integrable function `exp (-u² / 4)` on the
window `|u| ≤ δ √n`, which is how the Fourier-analytic proofs of local limit theorems control
the frequencies between a fixed bound and a small multiple of `√n`.

## Main results

* `MeasureTheory.eventually_norm_charFun_le_exp_neg_sq_div_four`: for `X` with `P[X] = 0` and
  `P[X ^ 2] = 1`, eventually near `0`, `‖φ(t)‖ ≤ exp (-(t² / 4))`.
* `MeasureTheory.exists_norm_charFun_mul_le_exp`: the same bound for the rescaled function
  `t ↦ φ(σ t)`, on an explicit window: `‖φ(σ t)‖ ≤ exp (-(σ² / 4) t²)` for `|t| ≤ δ`.
* `MeasureTheory.hasDerivAt_charFun_zero`: for a law on `ℝ` with a first moment, `φ'(0)` is `I`
  times the mean.
* `MeasureTheory.deriv_deriv_charFun`: for a law on `ℝ` with a second moment,
  `φ''(t) = -∫ x, x ^ 2 * exp (t x i) ∂μ`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, the proof of Theorem 3.5.3.
-/

public section

open Complex Filter
open scoped ProbabilityTheory Topology

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ}

/-- The characteristic function of a real random variable with mean `0` and second moment `1`
satisfies `‖φ(t)‖ ≤ exp (-(t² / 4))` for all `t` near `0`. -/
theorem eventually_norm_charFun_le_exp_neg_sq_div_four (hX : AEMeasurable X P) (h0 : P[X] = 0)
    (h1 : P[X ^ 2] = 1) :
    ∀ᶠ t in 𝓝 0, ‖charFun (P.map X) t‖ ≤ Real.exp (-(t ^ 2 / 4)) := by
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, t ^ 2 ≤ 2 :=
    ((continuous_pow 2).tendsto' 0 0 (by simp)).eventually_le_const (by norm_num)
  filter_upwards [(taylor_charFun_two hX h0 h1).def (show (0 : ℝ) < 1 / 4 by norm_num), hsmall]
    with t ht ht2
  have hnorm : ‖(1 - t ^ 2 / 2 : ℂ)‖ = 1 - t ^ 2 / 2 := by
    rw [show (1 - t ^ 2 / 2 : ℂ) = ((1 - t ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.norm_of_nonneg (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)] at ht
  calc ‖charFun (P.map X) t‖
      ≤ ‖(1 - t ^ 2 / 2 : ℂ)‖ + ‖charFun (P.map X) t - (1 - t ^ 2 / 2)‖ :=
        norm_le_norm_add_norm_sub' _ _
    _ ≤ -(t ^ 2 / 4) + 1 := by linarith
    _ ≤ Real.exp (-(t ^ 2 / 4)) := Real.add_one_le_exp _

/-- For a real random variable with mean `0` and second moment `1` and any `σ : ℝ`, the rescaled
characteristic function `t ↦ φ(σ t)` satisfies `‖φ(σ t)‖ ≤ exp (-(σ² / 4) t²)` on a window
`|t| ≤ δ` around the origin. -/
theorem exists_norm_charFun_mul_le_exp (hX : AEMeasurable X P) (h0 : P[X] = 0)
    (h1 : P[X ^ 2] = 1) (σ : ℝ) :
    ∃ δ, 0 < δ ∧ ∀ t, |t| ≤ δ →
      ‖charFun (P.map X) (σ * t)‖ ≤ Real.exp (-(σ ^ 2 / 4) * t ^ 2) := by
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_norm_charFun_le_exp_neg_sq_div_four hX h0 h1)
  refine ⟨ε / (2 * (|σ| + 1)), by positivity, fun t ht ↦ (hball ?_).trans_eq (by ring_nf)⟩
  rw [Real.dist_0_eq_abs, abs_mul]
  calc |σ| * |t| ≤ (|σ| + 1) * (ε / (2 * (|σ| + 1))) := by
        gcongr
        linarith
    _ < ε := by field_simp; linarith

/-- The characteristic function of a finite measure `μ` on `ℝ` with integrable identity has
derivative `I * ∫ x, x ∂μ` at `0`. -/
theorem hasDerivAt_charFun_zero {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ) :
    HasDerivAt (charFun μ) (I * ∫ x, x ∂μ) 0 := by
  have hmem : MemLp id ((1 : ℕ) : ENNReal) μ := by
    rwa [Nat.cast_one, memLp_one_iff_integrable]
  have hd := ((contDiff_charFun hmem).differentiable (by norm_num) 0).hasDerivAt
  rw [← iteratedDeriv_one, iteratedDeriv_charFun_zero hmem] at hd
  simpa only [pow_one] using hd

/-- The characteristic function of a finite measure `μ` on `ℝ` with a second moment has second
derivative `-∫ x, x ^ 2 * exp (t x i) ∂μ` at `t`. -/
theorem deriv_deriv_charFun {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : MemLp id 2 μ) (t : ℝ) :
    deriv (deriv (charFun μ)) t = -∫ x, (x : ℂ) ^ 2 * cexp (t * x * I) ∂μ := by
  rw [← iteratedDeriv_one (f := charFun μ), ← iteratedDeriv_succ,
    iteratedDeriv_charFun (by simpa using hμ : MemLp id ((2 : ℕ) : ENNReal) μ)]
  simp [I_sq]

end MeasureTheory

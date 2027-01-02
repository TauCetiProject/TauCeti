/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrating series in powers of a continuous real function

`IntervalIntegrable.hasSum_integral_pow_mul` integrates a complex series in powers of a
continuous real function against an integrable weight, provided the series converges
unconditionally at every point of the interval.

For a real power series `g(s) = ∑ₙ dₙ sⁿ` that converges absolutely at `b`,
`Summable.intervalIntegrable_of_hasSum_mul_pow` and `Summable.hasSum_mul_integral_pow` show that
`g` is integrable between `0` and `b` and may be integrated termwise there. The series only has to
represent `g` on `Ι 0 b`. For `0 ≤ b` this excludes `0`, so `g` may be singular-looking or
junk-valued there: this is how a power series `∑ₙ dₙ sⁿ` with `d₀ ≠ 0` represents
`s⁻¹ ∑ₙ dₙ sⁿ⁺¹` away from `0`, whose junk value `0` at `s = 0` differs from `d₀`. For `b < 0` the
excluded endpoint is `b`, and the series has to represent `g` at `0`.

The first result is adapted from `hasSum_integral_sinPow` in
`DLMF/Struve/AngerWeber/IntegralAndSeries.lean` of B. Braams' lean-DLMF (Apache-2.0).
-/

public section

open MeasureTheory Set

/-- Termwise integration of `f(t) = ∑ₖ cₖ φ(t)^{pₖ}` against an integrable weight `g` on
`[a, b]`, for a real function `φ` continuous on that interval and a series converging
unconditionally at every point of the interval. -/
theorem IntervalIntegrable.hasSum_integral_pow_mul {g : ℝ → ℂ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (uIcc a b))
    {c : ℕ → ℂ} (p : ℕ → ℕ) {f : ℝ → ℂ}
    (hf : ∀ t ∈ uIcc a b, HasSum (fun k => c k * (φ t : ℂ) ^ p k) (f t)) :
    HasSum (fun k => c k * ∫ t in a..b, (φ t : ℂ) ^ p k * g t)
      (∫ t in a..b, g t * f t) := by
  obtain ⟨θ₀, hθ₀, hmax⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc hφ.abs
  have hc : Summable fun k => ‖c k‖ * |φ θ₀| ^ p k :=
    (summable_norm_iff.2 (hf θ₀ hθ₀).summable).congr fun k => by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k θ => ‖c k‖ * |φ θ₀| ^ p k * ‖g θ‖) (fun k => ?_)
    (fun k => Filter.Eventually.of_forall fun θ hθ => ?_)
    (Filter.Eventually.of_forall fun θ _ => hc.mul_right _) ?_
    (Filter.Eventually.of_forall fun θ hθ =>
      ((hf θ (uIoc_subset_uIcc hθ)).mul_left (g θ)).congr_fun fun k => by ring)
  · exact ((hg.continuousOn_mul
      ((Complex.continuous_ofReal.comp_continuousOn hφ).pow (p k))).const_mul (c k)).def'.1
  · rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    gcongr ‖c k‖ * ?_ ^ p k * ‖g θ‖
    exact isMaxOn_iff.1 hmax θ (uIoc_subset_uIcc hθ)
  · simp_rw [tsum_mul_right]
    exact hg.norm.const_mul _

open scoped Interval

/-- A real power series `g(s) = ∑ₙ dₙ sⁿ` on `Ι 0 b` that converges absolutely at `b` defines an
interval integrable function between `0` and `b`. The value of `g` at the endpoint missing from
`Ι 0 b` is irrelevant: this is `0` for `0 ≤ b`, and `b` for `b < 0`. -/
theorem Summable.intervalIntegrable_of_hasSum_mul_pow {d : ℕ → ℝ} {b : ℝ}
    (hd : Summable fun n ↦ |d n| * |b| ^ n) {g : ℝ → ℝ}
    (hg : ∀ s ∈ Ι 0 b, HasSum (fun n ↦ d n * s ^ n) (g s)) :
    IntervalIntegrable g volume 0 b := by
  have hc : ContinuousOn (fun s ↦ ∑' n, d n * s ^ n) (uIcc 0 b) :=
    continuousOn_tsum (fun n ↦ (continuous_const.mul (continuous_pow n)).continuousOn) hd
      fun n s hs ↦ by
        rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
        gcongr |d n| * ?_ ^ n
        simpa using abs_sub_left_of_mem_uIcc hs
  exact hc.intervalIntegrable.congr fun s hs ↦ (hg s hs).tsum_eq

/-- **Termwise integration of a real power series.** If `g(s) = ∑ₙ dₙ sⁿ` on `Ι 0 b` and the
series converges absolutely at `b`, then `∫₀ᵇ g = ∑ₙ dₙ ∫₀ᵇ sⁿ`. The value of `g` at the
endpoint missing from `Ι 0 b` is irrelevant: this is `0` for `0 ≤ b`, and `b` for `b < 0`. -/
theorem Summable.hasSum_mul_integral_pow {d : ℕ → ℝ} {b : ℝ}
    (hd : Summable fun n ↦ |d n| * |b| ^ n) {g : ℝ → ℝ}
    (hg : ∀ s ∈ Ι 0 b, HasSum (fun n ↦ d n * s ^ n) (g s)) :
    HasSum (fun n ↦ d n * ∫ s in 0..b, s ^ n) (∫ s in 0..b, g s) := by
  simp_rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ ↦ |d n| * |b| ^ n)
    (fun n ↦ (continuous_const.mul (continuous_pow n)).aestronglyMeasurable)
    (fun n ↦ .of_forall fun s hs ↦ ?_) (.of_forall fun _ _ ↦ hd) intervalIntegrable_const
    (.of_forall hg)
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
  gcongr |d n| * ?_ ^ n
  simpa using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)

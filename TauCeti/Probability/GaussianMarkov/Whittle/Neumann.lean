/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaussianMarkov.Whittle.Matern
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Matern.Decay

/-!
# The Neumann covariance on an interval is a folded Matérn covariance

Let `κ > 0`, `α > 1/2` and `L > 0`, and let `r = σ² φ_{α-1/2,1/κ}` be the Matérn covariance on the
line with `σ² = whittleVariance 1 (α - 1/2) κ`, the covariance of the stationary solution of
Whittle's equation. The cosine series `∑_{k ≥ 0} λ_k cos(πku/L) cos(πkv/L)` with
`λ_0 = (κ^{2α} L)⁻¹` and `λ_k = 2 L⁻¹ (κ² + (πk/L)²)^{-α}` for `k ≥ 1`, whose terms are the
eigenfunctions and eigenvalues of `(κ² - Δ)^{-α}` on `[0, L]` with Neumann boundary conditions, is
the sum `∑_{k ∈ ℤ} (r(v - u - 2kL) + r(v + u - 2kL))` of `r` over the reflections of `u` at the
ends of the interval. The proof is Poisson summation for the Whittle density.

## Main results

* `TauCeti.Probability.hasSum_rpow_mul_cos_eq_tsum_maternCorrelation`: for `ν, κ, p > 0`, the
  Fourier series of the Matérn covariance of smoothness `ν` summed over the translates by `p ℤ`.
* `TauCeti.Probability.hasSum_neumannCovariance`: the cosine series has the folded sum as its sum,
  and `TauCeti.Probability.neumannCovariance_eq_folded`: the same as an equality of sums.
* `TauCeti.Probability.summable_foldedMaternCovariance`: the folded sum converges, for `L ≠ 0`.

## References

* F. Lindgren, H. Rue and J. Lindström, *An explicit link between Gaussian fields and Gaussian
  Markov random fields: the stochastic partial differential equation approach*, J. R. Stat. Soc.
  Ser. B 73 (2011), 423–498: Theorem 1, p. 446, for integer `α`, and (35), p. 453.
-/

public section

open Asymptotics Filter MeasureTheory
open scoped FourierTransform

namespace TauCeti.Probability

variable {ν κ : ℝ}

/-- The Fourier transform at `x` of the rescaled Whittle density on the line, modulated by `t`, is a
multiple of the Matérn covariance at `t - x p`. -/
private theorem fourier_exp_mul_rpow_eq_maternCorrelation (hν : 0 < ν) (hκ : 0 < κ) {p : ℝ}
    (hp : 0 < p) (t x : ℝ) :
    𝓕 (fun w : ℝ ↦ Complex.exp ((2 * Real.pi / p * w * t : ℝ) * Complex.I) *
        ((κ ^ 2 + (2 * Real.pi / p * w) ^ 2) ^ (-(ν + 1 / 2)) : ℝ)) x =
      ((p * (whittleVariance 1 ν κ * maternCorrelation ν (1 / κ) (t - x * p)) : ℝ) : ℂ) := by
  have hsub := Measure.integral_comp_mul_left (fun k : ℝ ↦
    Complex.exp ((k * (t - x * p) : ℝ) * Complex.I) *
      ((κ ^ 2 + k ^ 2) ^ (-(ν + 1 / 2)) : ℝ)) (2 * Real.pi / p)
  rw [integral_exp_mul_I_mul_rpow_eq_maternCorrelation hν hκ, abs_of_pos (by positivity),
    Complex.real_smul, ← Complex.ofReal_mul] at hsub
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun w ↦ ?_)) (hsub.trans ?_)
  · beta_reduce
    rw [smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring
  · congr 1
    field_simp

/-- **The Fourier series of the periodized Matérn covariance.** For `ν, κ, p > 0`, the sum of the
Matérn covariance `σ² φ_{ν,1/κ}` over the translates `t + k p`, `k ∈ ℤ`, has the Fourier
coefficients `p⁻¹ (κ² + (2πn/p)²)^{-(ν + 1/2)}`. -/
theorem hasSum_rpow_mul_cos_eq_tsum_maternCorrelation (hν : 0 < ν) (hκ : 0 < κ) {p : ℝ}
    (hp : 0 < p) (t : ℝ) :
    HasSum (fun n : ℤ ↦ (κ ^ 2 + (2 * Real.pi * n / p) ^ 2) ^ (-(ν + 1 / 2)) *
        Real.cos (2 * Real.pi * n * t / p))
      (p * ∑' k : ℤ, whittleVariance 1 ν κ * maternCorrelation ν (1 / κ) (t + k * p)) := by
  set r : ℝ → ℝ := fun h ↦ whittleVariance 1 ν κ * maternCorrelation ν (1 / κ) h
  let f : ℝ → ℂ := fun w ↦ Complex.exp ((2 * Real.pi / p * w * t : ℝ) * Complex.I) *
    ((κ ^ 2 + (2 * Real.pi / p * w) ^ 2) ^ (-(ν + 1 / 2)) : ℝ)
  have hbase (w : ℝ) : 0 < κ ^ 2 + (2 * Real.pi / p * w) ^ 2 := by positivity
  have hf : Continuous f := by
    refine (by fun_prop : Continuous _).mul (Complex.continuous_ofReal.comp ?_)
    exact Continuous.rpow_const (by fun_prop) fun w ↦ Or.inl (hbase w).ne'
  have hb : 1 < 2 * (ν + 1 / 2) := by linarith
  have hdecay : f =O[cocompact ℝ] fun w ↦ |w| ^ (-(2 * (ν + 1 / 2))) := by
    refine .of_bound (|2 * Real.pi / p| ^ (-(2 * (ν + 1 / 2)))) ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact] with w hw
    have hw0 : w ≠ 0 := hw
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (hbase w).le _), Real.norm_of_nonneg (by positivity),
      ← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul, ← mul_neg,
      Real.rpow_mul (abs_nonneg _), Real.rpow_two, sq_abs]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (le_add_of_nonneg_left (sq_nonneg κ))
      (by linarith)
  have hFf (n : ℤ) : 𝓕 f n = ((p * r (t + (-n : ℤ) * p) : ℝ) : ℂ) := by
    rw [fourier_exp_mul_rpow_eq_maternCorrelation hν hκ hp, Int.cast_neg, neg_mul,
      ← sub_eq_add_neg]
  have hsum : Summable fun n : ℤ ↦ r (t + (n : ℤ) * p) :=
    (summable_maternCorrelation_add_intCast_mul ν (1 / κ) t hp.ne').mul_left _
  have hsum' : Summable fun n : ℤ ↦ 𝓕 f n := by
    simp only [hFf]
    exact Complex.summable_ofReal.2 (((Equiv.neg ℤ).summable_iff.2 hsum).mul_left p)
  have hpoisson := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hf hb hdecay hsum' 0
  have hfs : Summable fun n : ℤ ↦ f n :=
    summable_of_isBigO (Real.summable_abs_int_rpow hb)
      (hdecay.comp_tendsto Int.tendsto_coe_cofinite)
  have hS : ∑' n : ℤ, f n = ((p * ∑' k : ℤ, r (t + k * p) : ℝ) : ℂ) := by
    simp only [zero_add, hFf, QuotientAddGroup.mk_zero, AddCircle.fourier_eval_zero, mul_one]
      at hpoisson
    rw [hpoisson, ← Complex.ofReal_tsum, tsum_mul_left,
      ← (Equiv.neg ℤ).tsum_eq fun k : ℤ ↦ r (t + k * p)]
    simp only [Equiv.neg_apply]
  have h := Complex.hasSum_re (hS ▸ hfs.hasSum)
  rw [Complex.ofReal_re] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [f, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
  rw [mul_comm]
  congr 3 <;> ring

/-- The sum of the Matérn covariance over the reflections `v ∓ u - 2kL`, `k ∈ ℤ`, converges for
`L ≠ 0`. -/
theorem summable_foldedMaternCovariance (σ2 ν θ : ℝ) {L : ℝ} (hL : L ≠ 0) (u v : ℝ) :
    Summable fun k : ℤ ↦ σ2 * maternCorrelation ν θ (v - u - 2 * k * L) +
      σ2 * maternCorrelation ν θ (v + u - 2 * k * L) := by
  have h (t : ℝ) : Summable fun k : ℤ ↦ σ2 * maternCorrelation ν θ (t - 2 * k * L) := by
    refine ((summable_maternCorrelation_add_intCast_mul ν θ t
      (neg_ne_zero.2 (mul_ne_zero two_ne_zero hL))).mul_left σ2).congr fun k ↦ ?_
    congr 2
    ring
  exact (h _).add (h _)

/-- **The Neumann covariance is a folded Matérn covariance**: for `α > 1/2`, `κ > 0` and `L > 0`,
the cosine series with the coefficients `λ_0 = (κ^{2α} L)⁻¹` and
`λ_k = 2 L⁻¹ (κ² + (πk/L)²)^{-α}`, `k ≥ 1`, converges to the sum of the Matérn covariance
`σ² φ_{α-1/2,1/κ}`, `σ² = whittleVariance 1 (α - 1/2) κ`, over the reflections `v ∓ u - 2kL`. -/
theorem hasSum_neumannCovariance {α κ L : ℝ} (hα : 1 / 2 < α) (hκ : 0 < κ) (hL : 0 < L)
    (u v : ℝ) :
    HasSum (fun k : ℕ ↦ (if k = 0 then 1 / L else 2 / L) *
        (κ ^ 2 + (Real.pi * k / L) ^ 2) ^ (-α) *
          Real.cos (Real.pi * k * u / L) * Real.cos (Real.pi * k * v / L))
      (∑' k : ℤ, (whittleVariance 1 (α - 1 / 2) κ *
          maternCorrelation (α - 1 / 2) (1 / κ) (v - u - 2 * k * L) +
        whittleVariance 1 (α - 1 / 2) κ *
          maternCorrelation (α - 1 / 2) (1 / κ) (v + u - 2 * k * L))) := by
  set r : ℝ → ℝ := fun h ↦
    whittleVariance 1 (α - 1 / 2) κ * maternCorrelation (α - 1 / 2) (1 / κ) h
  have hr (t : ℝ) : HasSum (fun k : ℤ ↦ r (t - 2 * k * L)) (∑' k : ℤ, r (t + k * (2 * L))) := by
    refine ((Equiv.neg ℤ).hasSum_iff.2 ((summable_maternCorrelation_add_intCast_mul (α - 1 / 2)
      (1 / κ) t (by positivity : 2 * L ≠ 0)).mul_left _).hasSum).congr_fun fun k ↦ ?_
    simp only [r, Function.comp_apply, Equiv.neg_apply, Int.cast_neg]
    congr 2
    ring
  -- the two-sided cosine series
  let a : ℤ → ℝ := fun n ↦ 1 / L * (κ ^ 2 + (Real.pi * n / L) ^ 2) ^ (-α) *
    Real.cos (Real.pi * n * u / L) * Real.cos (Real.pi * n * v / L)
  have ha : HasSum a (∑' k : ℤ, (r (v - u - 2 * k * L) + r (v + u - 2 * k * L))) := by
    have h (t : ℝ) := hasSum_rpow_mul_cos_eq_tsum_maternCorrelation (sub_pos.2 hα) hκ
      (by positivity : 0 < 2 * L) t
    rw [((hr (v - u)).add (hr (v + u))).tsum_eq]
    have h2 := ((h (v - u)).add (h (v + u))).mul_left (1 / (2 * L))
    rw [← mul_add, ← mul_assoc, one_div_mul_cancel (by positivity), one_mul] at h2
    refine h2.congr_fun fun n ↦ ?_
    have harg (x : ℝ) : 2 * Real.pi * n * x / (2 * L) = Real.pi * n * x / L := by field_simp
    have hfreq : 2 * Real.pi * n / (2 * L) = Real.pi * n / L := by field_simp
    have hcos : Real.cos (Real.pi * n * (v - u) / L) + Real.cos (Real.pi * n * (v + u) / L) =
        2 * Real.cos (Real.pi * n * u / L) * Real.cos (Real.pi * n * v / L) := by
      rw [Real.two_mul_cos_mul_cos, ← Real.cos_neg (_ - _)]
      congr 2 <;> ring
    rw [harg, harg, hfreq, ← mul_add, hcos, sub_add_cancel]
    ring
  have h := ha.nat_add_neg.sub (hasSum_ite_eq (0 : ℕ) (a 0))
  rw [add_sub_cancel_right] at h
  refine h.congr_fun fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp [a]
  · simp only [a, hk, ↓reduceIte, Int.cast_natCast, Int.cast_neg, mul_neg, neg_mul, neg_div,
      Real.cos_neg, neg_sq]
    ring

/-- The equality of sums in `hasSum_neumannCovariance`: the cosine series of the Neumann problem on
an interval is the folded Matérn covariance. -/
theorem neumannCovariance_eq_folded {α κ L : ℝ} (hα : 1 / 2 < α) (hκ : 0 < κ) (hL : 0 < L)
    (u v : ℝ) :
    ∑' k : ℕ, (if k = 0 then 1 / L else 2 / L) * (κ ^ 2 + (Real.pi * k / L) ^ 2) ^ (-α) *
        Real.cos (Real.pi * k * u / L) * Real.cos (Real.pi * k * v / L) =
      ∑' k : ℤ, (whittleVariance 1 (α - 1 / 2) κ *
          maternCorrelation (α - 1 / 2) (1 / κ) (v - u - 2 * k * L) +
        whittleVariance 1 (α - 1 / 2) κ *
          maternCorrelation (α - 1 / 2) (1 / κ) (v + u - 2 * k * L)) :=
  (hasSum_neumannCovariance hα hκ hL u v).tsum_eq

end TauCeti.Probability

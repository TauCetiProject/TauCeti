/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.ComplexHurwitz.Kernel
public import TauCeti.NumberTheory.LSeries.ComplexHurwitz.Series
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.RCLike.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Analytic continuation of the Hurwitz zeta function with a complex parameter

The Hurwitz series `ζ_H(s, c) = ∑_{n ≥ 0} (n + c) ^ (-s)` (`TauCeti.complexHurwitzSeries`)
converges on `1 < re s`. This file continues it jointly in `(s, c)` to `s ≠ 1`, `0 < re c`, with
a simple pole of residue `1` at `s = 1`, and computes its values at the nonpositive integers:
`ζ_H(-m, c) = -B_{m + 1}(c) / (m + 1)`, where `B_k` is the Bernoulli polynomial. In particular
`ζ_H(0, c) = 1 / 2 - c`.

The continuation subtracts Taylor terms of the Hurwitz kernel
`F_c(t) = t e^{-ct} / (1 - e^{-t})` in the Gamma integral of the series
(`TauCeti.complexHurwitzSeries_eq_integral`). Writing `b_k(c) = (-1) ^ k B_k(c) / k!` for the
Taylor coefficients of `F_c` at `0` (`TauCeti.hasSum_hurwitzKernel`), for every `M` the function
```
H_M(s, c) = Γ(s)⁻¹ (∫₀¹ t ^ (s - 2) (F_c(t) - ∑_{k ≤ M} b_k(c) tᵏ) dt
    + ∫₁^∞ t ^ (s - 1) e^{-ct} / (1 - e^{-t}) dt + ∑_{k ≤ M} b_k(c) / (s + k - 1))
```
agrees with `ζ_H` on `1 < re s` and is holomorphic on `-M < re s`, `0 < re c`, apart from the
pole at `s = 1`. The first integral converges there by the uniform Taylor remainder
`TauCeti.exists_norm_hurwitzKernelRemainder_le`, and both integrals are jointly holomorphic by
`TauCeti.analyticOnNhd_integral_of_dominated`. For `k ≥ 1` the quotient
`Γ(s)⁻¹ / (s + k - 1) = s (s + 1) ⋯ (s + k - 2) Γ(s + k)⁻¹` is entire, so the candidate poles
`s = 1 - k` cancel against the zeros of `Γ(s)⁻¹`, and at `s = -m` only the term `k = m + 1`
survives. The functions `H_M` and `H_{M + 1}` agree on `-M < re s`, which glues them to one
function on `0 < re c`.

## Main definitions

* `TauCeti.complexHurwitzZeta s c`: the continuation of the Hurwitz series to `s ≠ 1`,
  `0 < re c`. Its values elsewhere carry no meaning.

## Main results

* `TauCeti.integrableOn_cpow_mul_exp_neg_mul_div_one_sub_exp_neg`: the Gamma integral of the Hurwitz
  series converges absolutely on `1 < re s`, `0 < re c`.
* `TauCeti.complexHurwitzZeta_eq_complexHurwitzSeries`: it agrees with the Hurwitz series on
  `1 < re s`, `0 < re c`.
* `TauCeti.analyticOnNhd_complexHurwitzZeta`: it is jointly analytic in `(s, c)` on `s ≠ 1`,
  `0 < re c`; `TauCeti.complexHurwitzZeta_eq_of_analyticOnNhd` says that for fixed `c` it is the
  only function analytic on `s ≠ 1` that extends the series.
* `TauCeti.complexHurwitzZeta_add_natCast`, `TauCeti.complexHurwitzZeta_add_one`,
  `TauCeti.complexHurwitzZeta_ofReal`: the shift relations
  `ζ_H(s, c + k) = ζ_H(s, c) - ∑_{j < k} (j + c) ^ (-s)` and `ζ_H(s, c + 1) = ζ_H(s, c) - c ^ (-s)`,
  and agreement with Mathlib's `hurwitzZeta` for real `0 < c ≤ 1` off `s = 1`.
* `TauCeti.analyticOnNhd_complexHurwitzZeta_sub_inv_Gamma_div`: removing `Γ(s)⁻¹ / (s - 1)`
  leaves a function jointly analytic on `0 < re c` (for fixed `c`, an entire function of `s`:
  `TauCeti.analyticOnNhd_complexHurwitzZeta_sub_inv_Gamma_div_left`), so the only singularity is a
  simple pole at `s = 1`, and `TauCeti.tendsto_sub_one_mul_complexHurwitzZeta` gives its
  residue `1`.
* `TauCeti.complexHurwitzZeta_neg_natCast`, `TauCeti.complexHurwitzZeta_zero_left`: the values
  `ζ_H(-m, c) = -B_{m + 1}(c) / (m + 1)` and `ζ_H(0, c) = 1 / 2 - c`.
* `TauCeti.hasDerivAt_complexHurwitzZeta_zero_left`: at order zero the parameter derivative is `-1`.
* `TauCeti.complexHurwitzContinuation_exists`: the joint continuation and its regularization
  `(s - 1) ζ_H(s, c)` at the pole, packaged as a single statement.

## References

* [NIST DLMF, §25.11](https://dlmf.nist.gov/25.11), equations (25.11.13)–(25.11.14) for the
  values at the nonpositive integers and (25.11.25) for the Gamma integral.
* J. C. Lagarias and W.-C. W. Li, *The Lerch zeta function II. Analytic continuation*, Forum Math.
  24 (2012), 49–84, §9, for the continuation of the Hurwitz function in a complex parameter.
-/

public section

open Complex Set MeasureTheory Filter Topology Polynomial Metric
open scoped Nat

namespace TauCeti

/-! ### The two integrals -/

/-- The integrand `t ^ (s - 2) (F_c(t) - ∑_{k < N} b_k(c) tᵏ)` of the integral over `(0, 1]`, in
coordinates `p = (s, c)`. -/
private noncomputable def headIntegrand (N : ℕ) (p : ℂ × ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (p.1 - 2) * hurwitzKernelRemainder N p.2 t

/-- The integrand `t ^ (s - 1) e^{-ct} / (1 - e^{-t})` of the Gamma integral of the Hurwitz series,
in coordinates `p = (s, c)`. -/
private noncomputable def gammaIntegrand (p : ℂ × ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (p.1 - 1) * (exp (-(p.2 * t)) / (1 - exp (-t)))

/-- The integral of `headIntegrand N p` over `(0, 1]`; it converges for `1 - N < re s`. -/
private noncomputable def headIntegral (N : ℕ) (p : ℂ × ℂ) : ℂ :=
  ∫ t in Ioc (0 : ℝ) 1, headIntegrand N p t

/-- The integral of `gammaIntegrand p` over `(1, ∞)`; it converges for `0 < re c`. -/
private noncomputable def tailIntegral (p : ℂ × ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), gammaIntegrand p t

private theorem norm_ofReal_lt_two_pi {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ‖(t : ℂ)‖ < 2 * Real.pi := by
  rw [norm_real, Real.norm_of_nonneg ht.1.le]
  linarith [ht.2, Real.two_le_pi]

private theorem continuousOn_headIntegrand (N : ℕ) (p : ℂ × ℂ) :
    ContinuousOn (headIntegrand N p) (Ioc 0 1) := by
  intro t ht
  have hR : ContinuousAt (fun t : ℝ ↦ hurwitzKernelRemainder N p.2 t) t := by
    simp only [hurwitzKernelRemainder_def]
    exact ((analyticAt_hurwitzKernel_right p.2 (norm_ofReal_lt_two_pi ht)).continuousAt.comp
      continuous_ofReal.continuousAt).sub (by fun_prop)
  exact ((continuousAt_ofReal_cpow_const t _ (Or.inr ht.1.ne')).mul hR).continuousWithinAt

private theorem differentiable_headIntegrand (N : ℕ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    Differentiable ℂ fun p : ℂ × ℂ ↦ headIntegrand N p t := by
  intro p
  have hK : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ hurwitzKernel p.2 t) p :=
    (AnalyticAt.comp (g := fun q : ℂ × ℂ ↦ hurwitzKernel q.1 q.2)
      (f := fun q : ℂ × ℂ ↦ (q.2, (t : ℂ))) (x := p)
      (analyticAt_hurwitzKernel (norm_ofReal_lt_two_pi ht))
      (analyticAt_snd.prod analyticAt_const)).differentiableAt
  have hB (k : ℕ) : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ aeval p.2 (bernoulli k)) p :=
    (Polynomial.differentiable_aeval _).differentiableAt.comp p differentiableAt_snd
  simp only [headIntegrand, hurwitzKernelRemainder_def]
  exact ((differentiableAt_fst.sub_const 2).const_cpow (Or.inl (ofReal_ne_zero.2 ht.1.ne'))).mul
    (hK.sub (DifferentiableAt.fun_sum fun k _ ↦ by have := hB k; fun_prop))

/-- The integrand of the integral over `(0, 1]` is bounded by one integrable function, uniformly
for `σ ≤ re s` and `c` in a compact set, when `1 - N < σ`. -/
private theorem exists_norm_headIntegrand_le (N : ℕ) {K : Set ℂ} (hK : IsCompact K) {σ : ℝ}
    (hσ : 1 - N < σ) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioc 0 1) ∧ ∀ p : ℂ × ℂ, σ ≤ p.1.re → p.2 ∈ K →
      ∀ t ∈ Ioc (0 : ℝ) 1, ‖headIntegrand N p t‖ ≤ g t := by
  obtain ⟨C, hC⟩ := exists_norm_hurwitzKernelRemainder_le hK N (r := 1)
    (by linarith [Real.two_le_pi])
  refine ⟨fun t ↦ C * t ^ (σ + N - 2), ?_, fun p hs hc t ht ↦ ?_⟩
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul C
  have ht0 : 0 < t := ht.1
  have hR := hC p.2 hc t (by rw [norm_real, Real.norm_of_nonneg ht0.le]; exact ht.2)
  rw [norm_real, Real.norm_of_nonneg ht0.le] at hR
  have hC0 : 0 ≤ C := by nlinarith [(norm_nonneg _).trans hR, pow_pos ht0 N]
  rw [headIntegrand, norm_mul, norm_cpow_eq_rpow_re_of_pos ht0]
  calc t ^ (p.1 - 2).re * ‖hurwitzKernelRemainder N p.2 t‖
      ≤ t ^ (p.1 - 2).re * (C * t ^ N) := by gcongr
    _ = C * t ^ (p.1.re - 2 + N) := by
        rw [Real.rpow_add_natCast ht0.ne', sub_re, re_ofNat]
        ring
    _ ≤ C * t ^ (σ + N - 2) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht0 ht.2 (by linarith)) hC0

private theorem integrableOn_headIntegrand (N : ℕ) {p : ℂ × ℂ} (hp : 1 - N < p.1.re) :
    IntegrableOn (headIntegrand N p) (Ioc 0 1) := by
  obtain ⟨g, hg, hle⟩ := exists_norm_headIntegrand_le N (isCompact_singleton (x := p.2)) hp
  refine hg.mono' ((continuousOn_headIntegrand N p).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hle p le_rfl rfl t ht

/-- The integral over `(0, 1]` is jointly analytic in `(s, c)` on `1 - N < re s`. -/
private theorem analyticOnNhd_headIntegral (N : ℕ) :
    AnalyticOnNhd ℂ (headIntegral N) {p | 1 - N < p.1.re} := by
  refine analyticOnNhd_integral_of_dominated
    (isOpen_lt continuous_const (continuous_re.comp continuous_fst))
    (fun p _ ↦ (continuousOn_headIntegrand N p).aestronglyMeasurable measurableSet_Ioc)
    (fun p₀ hp₀ ↦ ?_) ?_
  · have hp₀' : 1 - (N : ℝ) < p₀.1.re := hp₀
    set ρ := (p₀.1.re - (1 - N)) / 2 with hρ
    obtain ⟨g, hg, hle⟩ := exists_norm_headIntegrand_le N (isCompact_closedBall p₀.2 ρ)
      (σ := p₀.1.re - ρ) (by linarith)
    refine ⟨closedBall p₀ ρ, closedBall_mem_nhds p₀ (by linarith), g, hg, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht p hp
    rw [mem_closedBall, Prod.dist_eq, max_le_iff] at hp
    have hs : |p.1.re - p₀.1.re| ≤ ρ := by
      simpa only [RCLike.re_to_complex] using
        RCLike.abs_re_sub_le_of_mem_closedBall (mem_closedBall.2 hp.1)
    exact hle p (by linarith [(abs_le.1 hs).1]) (mem_closedBall.2 hp.2) t ht
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (differentiable_headIntegrand N ht).differentiableOn

private theorem measurable_gammaIntegrand (p : ℂ × ℂ) : Measurable (gammaIntegrand p) := by
  unfold gammaIntegrand
  fun_prop

private theorem differentiable_gammaIntegrand {t : ℝ} (ht : 0 < t) :
    Differentiable ℂ fun p : ℂ × ℂ ↦ gammaIntegrand p t := by
  intro p
  simp only [gammaIntegrand]
  exact ((differentiableAt_fst.sub_const 1).const_cpow (Or.inl (ofReal_ne_zero.2 ht.ne'))).mul
    (by fun_prop)

/-- Near a point with `0 < re c`, the integrand of the integral over `(1, ∞)` is bounded by one
integrable function. -/
private theorem exists_norm_gammaIntegrand_le {p₀ : ℂ × ℂ} (hp₀ : 0 < p₀.2.re) :
    ∃ ρ > 0, ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 1) ∧
      ∀ p ∈ closedBall p₀ ρ, ∀ t ∈ Ioi (1 : ℝ), ‖gammaIntegrand p t‖ ≤ g t := by
  set a := |p₀.1.re|
  set b := p₀.2.re / 2 with hb'
  have ha0 : 0 ≤ a := abs_nonneg _
  have hb : 0 < b := by positivity
  have he : 0 < 1 - Real.exp (-1) := sub_pos.2 (Real.exp_lt_one_iff.2 (by norm_num))
  have hg : IntegrableOn (fun t : ℝ ↦ t ^ a * Real.exp (-(b * t))) (Ioi 1) := by
    have h := (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < a) one_pos hb).mono_set
      (Ioi_subset_Ioi zero_le_one)
    simpa only [Real.rpow_one, neg_mul] using h
  refine ⟨min 1 b, by positivity, fun t ↦ (1 - Real.exp (-1))⁻¹ * (t ^ a * Real.exp (-(b * t))),
    hg.const_mul _, fun p hp t ht ↦ ?_⟩
  rw [mem_closedBall, Prod.dist_eq, max_le_iff] at hp
  have hs : |p.1.re - p₀.1.re| ≤ min 1 b := by
    simpa only [RCLike.re_to_complex] using
      RCLike.abs_re_sub_le_of_mem_closedBall (mem_closedBall.2 hp.1)
  have hc : |p.2.re - p₀.2.re| ≤ min 1 b := by
    simpa only [RCLike.re_to_complex] using
      RCLike.abs_re_sub_le_of_mem_closedBall (mem_closedBall.2 hp.2)
  replace hs := abs_le.1 (hs.trans (min_le_left _ _))
  replace hc := abs_le.1 (hc.trans (min_le_right _ _))
  have ht1 : 1 < t := ht
  have ht0 : 0 < t := lt_trans one_pos ht1
  have hcb : b ≤ p.2.re := by linarith [hc.1, hb']
  have hden : (1 : ℂ) - exp (-(t : ℂ)) = ((1 - Real.exp (-t) : ℝ) : ℂ) := by
    rw [ofReal_sub, ofReal_one, ofReal_exp, ofReal_neg]
  have hden_le : 1 - Real.exp (-1) ≤ 1 - Real.exp (-t) := by
    linarith [Real.exp_le_exp.2 (by linarith : -t ≤ -1)]
  rw [gammaIntegrand, norm_mul, norm_div, hden, norm_real,
    Real.norm_of_nonneg (he.le.trans hden_le), norm_cpow_eq_rpow_re_of_pos ht0, norm_exp]
  have h1 : t ^ (p.1 - 1).re ≤ t ^ a :=
    Real.rpow_le_rpow_of_exponent_le ht1.le (by simp; linarith [le_abs_self p₀.1.re])
  have h2 : Real.exp (-(p.2 * t)).re ≤ Real.exp (-(b * t)) :=
    Real.exp_le_exp.2 (by simp; nlinarith [mul_le_mul_of_nonneg_right hcb ht0.le])
  calc t ^ (p.1 - 1).re * (Real.exp (-(p.2 * t)).re / (1 - Real.exp (-t)))
      ≤ t ^ a * (Real.exp (-(b * t)) / (1 - Real.exp (-1))) := by
        gcongr
        exact div_nonneg (Real.exp_pos _).le (he.le.trans hden_le)
    _ = (1 - Real.exp (-1))⁻¹ * (t ^ a * Real.exp (-(b * t))) := by ring

private theorem integrableOn_gammaIntegrand {p : ℂ × ℂ} (hp : 0 < p.2.re) :
    IntegrableOn (gammaIntegrand p) (Ioi 1) := by
  obtain ⟨ρ, hρ, g, hg, hle⟩ := exists_norm_gammaIntegrand_le hp
  refine hg.mono' (measurable_gammaIntegrand p).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hle p (mem_closedBall_self hρ.le) t ht

/-- The integral over `(1, ∞)` is jointly analytic in `(s, c)` on `0 < re c`. -/
private theorem analyticOnNhd_tailIntegral : AnalyticOnNhd ℂ tailIntegral {p | 0 < p.2.re} := by
  refine analyticOnNhd_integral_of_dominated
    (isOpen_lt continuous_const (continuous_re.comp continuous_snd))
    (fun p _ ↦ (measurable_gammaIntegrand p).aestronglyMeasurable) (fun p₀ hp₀ ↦ ?_) ?_
  · obtain ⟨ρ, hρ, g, hg, hle⟩ := exists_norm_gammaIntegrand_le hp₀
    refine ⟨closedBall p₀ ρ, closedBall_mem_nhds p₀ hρ, g, hg, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht p hp
    exact hle p hp t ht
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (differentiable_gammaIntegrand (lt_trans one_pos ht)).differentiableOn

/-- Subtracting one more Taylor term: `∫₀¹ t ^ (s - 2) b_N(c) t ^ N dt = b_N(c) / (s + N - 1)`. -/
private theorem headIntegral_succ (N : ℕ) {p : ℂ × ℂ} (hp : 1 - N < p.1.re) :
    headIntegral (N + 1) p =
      headIntegral N p - (-1) ^ N * aeval p.2 (bernoulli N) / N ! / (p.1 + N - 1) := by
  have heq (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : headIntegrand (N + 1) p t = headIntegrand N p t -
      (-1) ^ N * aeval p.2 (bernoulli N) / N ! * (t : ℂ) ^ (p.1 + N - 2) := by
    have hpow : (t : ℂ) ^ (p.1 - 2) * (t : ℂ) ^ N = (t : ℂ) ^ (p.1 + N - 2) := by
      rw [← cpow_natCast, ← cpow_add _ _ (ofReal_ne_zero.2 ht.1.ne')]
      ring_nf
    rw [headIntegrand, headIntegrand, hurwitzKernelRemainder_succ, ← hpow]
    ring
  have hr : -1 < (p.1 + N - 2).re := by simp; linarith
  have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (p.1 + N - 2)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_cpow' hr)
  have hne : p.1 + N - 2 + 1 ≠ 0 := fun h ↦ by
    have := congrArg re h
    simp at this
    linarith
  have hval : ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ (p.1 + N - 2) = 1 / (p.1 + N - 1) := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_cpow (Or.inl hr)]
    simp only [ofReal_one, one_cpow, ofReal_zero, zero_cpow hne, sub_zero]
    ring_nf
  rw [headIntegral, setIntegral_congr_fun measurableSet_Ioc heq,
    integral_sub (integrableOn_headIntegrand N hp) (hint.const_mul _), integral_const_mul, hval,
    headIntegral]
  ring

/-! ### The subtracted continuations and their gluing -/

/-- The continuation `H_N(s, c)` after subtracting the Taylor terms of degree `≤ N`, without its
polar term `Γ(s)⁻¹ / (s - 1)`. For `1 ≤ k` the factor `(ascPochhammer ℂ (k - 1)).eval s *
Γ(s + k)⁻¹` is the entire function `Γ(s)⁻¹ / (s + k - 1)`. -/
private noncomputable def regular (N : ℕ) (p : ℂ × ℂ) : ℂ :=
  (Gamma p.1)⁻¹ * (headIntegral (N + 1) p + tailIntegral p) +
    ∑ k ∈ Finset.range N, (-1) ^ (k + 1) * aeval p.2 (bernoulli (k + 1)) / (k + 1)! *
      ((ascPochhammer ℂ k).eval p.1 * (Gamma (p.1 + ((k + 1 : ℕ) : ℂ)))⁻¹)

private theorem regular_succ (N : ℕ) {p : ℂ × ℂ} (hp : -(N : ℝ) < p.1.re) :
    regular (N + 1) p = regular N p := by
  have hsN : p.1 + N ≠ 0 := fun h ↦ by
    have := congrArg re h
    simp at this
    linarith
  have hhead := headIntegral_succ (N + 1) (p := p) (by push_cast; linarith)
  rw [show p.1 + ((N + 1 : ℕ) : ℂ) - 1 = p.1 + N by push_cast; ring] at hhead
  have hΓ := inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add p.1 (N + 1)
  rw [ascPochhammer_succ_eval] at hΓ
  have key (B : ℂ) : (Gamma p.1)⁻¹ * (B / (p.1 + N)) =
      B * ((ascPochhammer ℂ N).eval p.1 * (Gamma (p.1 + ((N + 1 : ℕ) : ℂ)))⁻¹) := by
    rw [hΓ]
    field_simp
  rw [regular, regular, Finset.sum_range_succ, hhead]
  linear_combination -key ((-1) ^ (N + 1) * aeval p.2 (bernoulli (N + 1)) / (N + 1)!)

private theorem regular_eq_of_le {N N' : ℕ} (h : N ≤ N') {p : ℂ × ℂ} (hp : -(N : ℝ) < p.1.re) :
    regular N' p = regular N p := by
  induction N', h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [regular_succ n (by linarith), ih]

private theorem analyticOnNhd_regular (N : ℕ) :
    AnalyticOnNhd ℂ (regular N) {p | -(N : ℝ) < p.1.re ∧ 0 < p.2.re} := by
  intro p hp
  have hΓ (a : ℂ) : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ (Gamma (q.1 + a))⁻¹) p :=
    (differentiable_one_div_Gamma.analyticAt _).comp (analyticAt_fst.add analyticAt_const)
  have hΓ₀ : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ (Gamma q.1)⁻¹) p := by simpa using hΓ 0
  have hhead := analyticOnNhd_headIntegral (N + 1) p
    (by push_cast; linarith [hp.1] : 1 - ((N + 1 : ℕ) : ℝ) < p.1.re)
  have htail := analyticOnNhd_tailIntegral p hp.2
  have hterm (k : ℕ) : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ (-1) ^ (k + 1) *
      aeval q.2 (bernoulli (k + 1)) / (k + 1)! *
        ((ascPochhammer ℂ k).eval q.1 * (Gamma (q.1 + ((k + 1 : ℕ) : ℂ)))⁻¹)) p := by
    have hB : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ aeval q.2 (bernoulli (k + 1))) p :=
      ((Polynomial.differentiable_aeval _).analyticAt _).comp analyticAt_snd
    have hP : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ (ascPochhammer ℂ k).eval q.1) p :=
      ((Polynomial.differentiable _).analyticAt _).comp analyticAt_fst
    exact ((analyticAt_const.mul hB).div_const).mul (hP.mul (hΓ _))
  exact (hΓ₀.mul (hhead.add htail)).add (Finset.analyticAt_fun_sum _ fun k _ ↦ hterm k)

/-! ### The continuation -/

/-- The **Hurwitz zeta function with a complex parameter**: the analytic continuation of the
Hurwitz series `TauCeti.complexHurwitzSeries s c = ∑_{n ≥ 0} (n + c) ^ (-s)` from `1 < re s` to
`s ≠ 1`, jointly in `(s, c)` on `0 < re c`
(`TauCeti.complexHurwitzZeta_eq_complexHurwitzSeries`,
`TauCeti.analyticOnNhd_complexHurwitzZeta`). At `s = 1` it has a simple pole of residue `1`
(`TauCeti.tendsto_sub_one_mul_complexHurwitzZeta`), where the value of this function carries no
meaning, and neither do its values for `re c ≤ 0`. -/
noncomputable def complexHurwitzZeta (s c : ℂ) : ℂ :=
  regular (⌊-s.re⌋₊ + 1) (s, c) + (Gamma s)⁻¹ / (s - 1)

private theorem complexHurwitzZeta_eq_regular {N : ℕ} {s : ℂ} (hN : -(N : ℝ) < s.re) (c : ℂ) :
    complexHurwitzZeta s c = regular N (s, c) + (Gamma s)⁻¹ / (s - 1) := by
  have hM : -((⌊-s.re⌋₊ + 1 : ℕ) : ℝ) < s.re := by
    push_cast
    linarith [Nat.lt_floor_add_one (-s.re)]
  rw [complexHurwitzZeta, ← regular_eq_of_le (le_max_left (⌊-s.re⌋₊ + 1) N) hM,
    regular_eq_of_le (le_max_right (⌊-s.re⌋₊ + 1) N) hN]

private theorem gammaIntegrand_eq_headIntegrand_zero (p : ℂ × ℂ) {t : ℝ} (ht : 0 < t) :
    gammaIntegrand p t = headIntegrand 0 p t := by
  have hne : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  rw [gammaIntegrand, headIntegrand, hurwitzKernelRemainder_zero, hurwitzKernel_of_ne_zero _ hne,
    ← mul_assoc, show p.1 - 1 = p.1 - 2 + 1 by ring, cpow_add _ _ hne, cpow_one]

/-- On `1 < re s`, `0 < re c`, the integrand `t ^ (s - 1) e^{-ct} / (1 - e^{-t})` of the Gamma
integral of the Hurwitz series (`TauCeti.complexHurwitzSeries_eq_integral`) is integrable on
`(0, ∞)`. -/
theorem integrableOn_cpow_mul_exp_neg_mul_div_one_sub_exp_neg {s c : ℂ} (hs : 1 < s.re)
    (hc : 0 < c.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (exp (-(c * t)) / (1 - exp (-t)))) (Ioi 0) := by
  have h0 : IntegrableOn (gammaIntegrand (s, c)) (Ioc 0 1) :=
    (integrableOn_headIntegrand 0 (p := (s, c)) (by simpa using hs)).congr_fun
      (fun t ht ↦ (gammaIntegrand_eq_headIntegrand_zero _ ht.1).symm) measurableSet_Ioc
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h0.union (integrableOn_gammaIntegrand hc)

/-- On `1 < re s`, `0 < re c`, splitting the Gamma integral at `t = 1` and subtracting the
constant term `b₀(c) = 1` of the kernel gives `ζ_H(s, c) = H_0(s, c)`. -/
private theorem complexHurwitzSeries_eq_regular_zero {s c : ℂ} (hs : 1 < s.re) (hc : 0 < c.re) :
    complexHurwitzSeries s c = regular 0 (s, c) + (Gamma s)⁻¹ / (s - 1) := by
  have hs' : 1 - ((0 : ℕ) : ℝ) < (s, c).1.re := by simpa using hs
  have h0 : IntegrableOn (gammaIntegrand (s, c)) (Ioc 0 1) :=
    (integrableOn_cpow_mul_exp_neg_mul_div_one_sub_exp_neg hs hc).mono_set Ioc_subset_Ioi_self
  have hsplit : ∫ t in Ioi (0 : ℝ), gammaIntegrand (s, c) t =
      headIntegral 0 (s, c) + tailIntegral (s, c) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h0 (integrableOn_gammaIntegrand hc),
      headIntegral, tailIntegral,
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
        gammaIntegrand_eq_headIntegrand_zero _ ht.1]
  have hI : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (exp (-(c * t)) / (1 - exp (-t))) =
      headIntegral 0 (s, c) + tailIntegral (s, c) := by
    rw [← hsplit]
    simp only [gammaIntegrand]
  have hhead := headIntegral_succ 0 hs'
  simp only [pow_zero, Polynomial.bernoulli_zero, map_one, Nat.factorial_zero, Nat.cast_one,
    div_one, Nat.cast_zero, add_zero, one_mul] at hhead
  rw [complexHurwitzSeries_eq_integral hs hc, hI, regular, Finset.sum_range_zero, add_zero]
  linear_combination -(Gamma s)⁻¹ * hhead

/-- The continued Hurwitz zeta function agrees with the Hurwitz series on `1 < re s`,
`0 < re c`. -/
theorem complexHurwitzZeta_eq_complexHurwitzSeries {s c : ℂ} (hs : 1 < s.re) (hc : 0 < c.re) :
    complexHurwitzZeta s c = complexHurwitzSeries s c := by
  rw [complexHurwitzZeta_eq_regular (N := 0) (by simp; linarith) c,
    complexHurwitzSeries_eq_regular_zero hs hc]

/-- Removing the polar part `Γ(s)⁻¹ / (s - 1)` from the continued Hurwitz zeta function leaves a
function jointly analytic in `(s, c)` on `0 < re c`, including at `s = 1`. -/
theorem analyticOnNhd_complexHurwitzZeta_sub_inv_Gamma_div :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ complexHurwitzZeta p.1 p.2 - (Gamma p.1)⁻¹ / (p.1 - 1))
      {p | 0 < p.2.re} := by
  intro p hp
  set N := ⌊-p.1.re⌋₊ + 1
  have hN : -(N : ℝ) < p.1.re := by
    simp only [N]
    push_cast
    linarith [Nat.lt_floor_add_one (-p.1.re)]
  have hU : IsOpen {q : ℂ × ℂ | -(N : ℝ) < q.1.re ∧ 0 < q.2.re} :=
    (isOpen_lt continuous_const (continuous_re.comp continuous_fst)).inter
      (isOpen_lt continuous_const (continuous_re.comp continuous_snd))
  refine (analyticOnNhd_regular N p ⟨hN, hp⟩).congr ?_
  filter_upwards [hU.mem_nhds ⟨hN, hp⟩] with q hq
  simp [complexHurwitzZeta_eq_regular hq.1]

/-- The continued Hurwitz zeta function is jointly analytic in `(s, c)` on `s ≠ 1`,
`0 < re c`. -/
theorem analyticOnNhd_complexHurwitzZeta :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ complexHurwitzZeta p.1 p.2) {p | p.1 ≠ 1 ∧ 0 < p.2.re} := by
  intro p hp
  have hpole : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ (Gamma q.1)⁻¹ / (q.1 - 1)) p :=
    ((differentiable_one_div_Gamma.analyticAt _).comp analyticAt_fst).div
      (analyticAt_fst.sub analyticAt_const) (sub_ne_zero.2 hp.1)
  refine ((analyticOnNhd_complexHurwitzZeta_sub_inv_Gamma_div p hp.2).add hpole).congr
    (Eventually.of_forall fun q ↦ ?_)
  simp

/-- For `0 < re c`, the continued Hurwitz zeta function is analytic in `s` on `s ≠ 1`. -/
theorem analyticOnNhd_complexHurwitzZeta_left {c : ℂ} (hc : 0 < c.re) :
    AnalyticOnNhd ℂ (fun s ↦ complexHurwitzZeta s c) {1}ᶜ := fun s hs ↦
  AnalyticAt.comp (f := fun s : ℂ ↦ (s, c)) (x := s)
    (analyticOnNhd_complexHurwitzZeta (s, c) ⟨hs, hc⟩) (analyticAt_id.prod analyticAt_const)

/-- For `0 < re c`, removing the polar part `Γ(s)⁻¹ / (s - 1)` from the continued Hurwitz zeta
function leaves an entire function of `s`. -/
theorem analyticOnNhd_complexHurwitzZeta_sub_inv_Gamma_div_left {c : ℂ} (hc : 0 < c.re) :
    AnalyticOnNhd ℂ (fun s ↦ complexHurwitzZeta s c - (Gamma s)⁻¹ / (s - 1)) univ := fun s _ ↦
  AnalyticAt.comp (f := fun s : ℂ ↦ (s, c)) (x := s)
    (analyticOnNhd_complexHurwitzZeta_sub_inv_Gamma_div (s, c) hc)
    (analyticAt_id.prod analyticAt_const)

/-- **Uniqueness of the continuation.** For `0 < re c`, every function of `s` that is analytic on
`s ≠ 1` and agrees with the Hurwitz series on `1 < re s` agrees with `TauCeti.complexHurwitzZeta`
on `s ≠ 1`. -/
theorem complexHurwitzZeta_eq_of_analyticOnNhd {c : ℂ} (hc : 0 < c.re) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g {1}ᶜ) (hgs : ∀ s : ℂ, 1 < s.re → complexHurwitzSeries s c = g s)
    {s : ℂ} (hs : s ≠ 1) : complexHurwitzZeta s c = g s := by
  have hV : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  refine (analyticOnNhd_complexHurwitzZeta_left hc).eqOn_of_preconnected_of_eventuallyEq hg
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
    (by norm_num : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ)) (mem_of_superset hV fun s hs ↦ ?_) hs
  exact (complexHurwitzZeta_eq_complexHurwitzSeries hs hc).trans (hgs s hs)

/-- The shift relation `ζ_H(s, c + k) = ζ_H(s, c) - ∑_{j < k} exp (-s log (j + c))` of the
continued Hurwitz zeta function, for `0 < re c`. Both sides have the same polar part
`Γ(s)⁻¹ / (s - 1)`, so the relation holds also at `s = 1`, for the values the definition assigns
there. -/
theorem complexHurwitzZeta_add_natCast (s : ℂ) {c : ℂ} (hc : 0 < c.re) (k : ℕ) :
    complexHurwitzZeta s (c + k) =
      complexHurwitzZeta s c - ∑ j ∈ Finset.range k, exp (-s * log (j + c)) := by
  have hck : 0 < (c + k).re := by
    simp only [add_re, natCast_re]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  -- Compare the parts without the pole, which are entire in `s`.
  have hsum : AnalyticOnNhd ℂ (fun s : ℂ ↦ ∑ j ∈ Finset.range k, exp (-s * log (j + c))) univ :=
    fun _ _ ↦ Finset.analyticAt_fun_sum _ fun _ _ ↦ (analyticAt_id.neg.mul analyticAt_const).cexp
  have hV : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  have h := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_complexHurwitzZeta_sub_inv_Gamma_div_left hck)
    ((analyticOnNhd_complexHurwitzZeta_sub_inv_Gamma_div_left hc).sub hsum) isPreconnected_univ
    (mem_univ 2) (mem_of_superset hV fun w (hw : 1 < w.re) ↦ ?_) (mem_univ s)
  · simp only [Pi.sub_apply] at h
    linear_combination h
  · simp only [Pi.sub_apply, mem_ofPred_eq]
    rw [complexHurwitzZeta_eq_complexHurwitzSeries hw hck,
      complexHurwitzZeta_eq_complexHurwitzSeries hw hc, complexHurwitzSeries_add_natCast c hw]
    ring

/-- The shift relation `ζ_H(s, c + 1) = ζ_H(s, c) - exp (-s log c)` of the continued Hurwitz zeta
function, for `0 < re c`. Both sides have the same polar part `Γ(s)⁻¹ / (s - 1)`, so the relation
holds also at `s = 1`, for the values the definition assigns there. -/
theorem complexHurwitzZeta_add_one (s : ℂ) {c : ℂ} (hc : 0 < c.re) :
    complexHurwitzZeta s (c + 1) = complexHurwitzZeta s c - exp (-s * log c) := by
  simpa using complexHurwitzZeta_add_natCast s hc 1

/-- For real `0 < a ≤ 1` and `s ≠ 1`, the continued Hurwitz zeta function is Mathlib's
`HurwitzZeta.hurwitzZeta a s`, read at the representative `a` of its class in `ℝ / ℤ`. -/
theorem complexHurwitzZeta_ofReal {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) {s : ℂ} (hs : s ≠ 1) :
    complexHurwitzZeta s a = HurwitzZeta.hurwitzZeta a s := by
  refine complexHurwitzZeta_eq_of_analyticOnNhd (by simpa using ha) ?_
    (fun w hw ↦ complexHurwitzSeries_ofReal ha ha' hw) hs
  exact DifferentiableOn.analyticOnNhd (fun w hw ↦
    (HurwitzZeta.differentiableAt_hurwitzZeta _ hw).differentiableWithinAt) isOpen_compl_singleton

/-- The continued Hurwitz zeta function has a simple pole at `s = 1` with residue `1`. -/
theorem tendsto_sub_one_mul_complexHurwitzZeta {c : ℂ} (hc : 0 < c.re) :
    Tendsto (fun s ↦ (s - 1) * complexHurwitzZeta s c) (𝓝[≠] 1) (𝓝 1) := by
  have hG : ContinuousAt (fun s ↦ complexHurwitzZeta s c - (Gamma s)⁻¹ / (s - 1)) 1 :=
    (analyticOnNhd_complexHurwitzZeta_sub_inv_Gamma_div_left hc 1 (mem_univ 1)).continuousAt
  have hlim : Tendsto (fun s ↦ (s - 1) * (complexHurwitzZeta s c - (Gamma s)⁻¹ / (s - 1)) +
      (Gamma s)⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using ((tendsto_id.sub (tendsto_const_nhds (x := (1 : ℂ)))).mul hG.tendsto).add
      (differentiable_one_div_Gamma.continuous.tendsto 1)
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  field_simp [sub_ne_zero.2 hs]
  ring

/-- The **values of the Hurwitz zeta function at the nonpositive integers**:
`ζ_H(-m, c) = -B_{m + 1}(c) / (m + 1)`, where `B_k` is the Bernoulli polynomial with
`B₁(c) = c - 1 / 2`. -/
theorem complexHurwitzZeta_neg_natCast (m : ℕ) (c : ℂ) :
    complexHurwitzZeta (-m) c = -aeval c (bernoulli (m + 1)) / (m + 1) := by
  have hN : -((m + 1 : ℕ) : ℝ) < (-(m : ℂ)).re := by simp
  rw [complexHurwitzZeta_eq_regular hN]
  simp only [regular, Gamma_neg_nat_eq_zero, inv_zero, zero_mul, zero_div, zero_add, add_zero]
  rw [Finset.sum_eq_single m]
  · -- Only the term `k = m` survives: `(-m)(-m + 1) ⋯ (-1) Γ(1)⁻¹ = (-1) ^ m m!`.
    have hP : (ascPochhammer ℂ m).eval (-(m : ℂ)) = (-1) ^ m * m ! := by
      rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_self]
    have hneg : ((-1 : ℂ)) ^ (m + 1) * (-1) ^ m = -1 := by
      rw [← pow_add]
      exact Odd.neg_one_pow ⟨m, by ring⟩
    rw [hP, show -(m : ℂ) + ((m + 1 : ℕ) : ℂ) = 1 by push_cast; ring, Gamma_one, inv_one, mul_one,
      Nat.factorial_succ]
    push_cast
    field_simp
    linear_combination aeval c (bernoulli (m + 1)) * hneg
  · -- For `k < m` the factor vanishes, since `Γ(-m)⁻¹ = (-m)_{k + 1} Γ(-m + k + 1)⁻¹ = 0`.
    intro k _ hkm
    have hΓ := inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (-(m : ℂ)) (k + 1)
    rw [Gamma_neg_nat_eq_zero, inv_zero, ascPochhammer_succ_eval] at hΓ
    have hne : -(m : ℂ) + k ≠ 0 := fun h ↦ hkm (by exact_mod_cast (by linear_combination h :
      (k : ℂ) = m))
    have hzero : (ascPochhammer ℂ k).eval (-(m : ℂ)) *
        (Gamma (-(m : ℂ) + ((k + 1 : ℕ) : ℂ)))⁻¹ = 0 := by
      have h := hΓ.symm
      rw [mul_right_comm, mul_eq_zero] at h
      exact h.resolve_right hne
    rw [hzero, mul_zero]
  · simp

/-- The value `ζ_H(0, c) = 1 / 2 - c` of the continued Hurwitz zeta function. -/
theorem complexHurwitzZeta_zero_left (c : ℂ) : complexHurwitzZeta 0 c = 1 / 2 - c := by
  have h := complexHurwitzZeta_neg_natCast 0 c
  simp only [Nat.cast_zero, neg_zero, zero_add, Polynomial.bernoulli_one, map_sub, aeval_X,
    map_inv₀, aeval_C, map_ofNat, div_one] at h
  rw [h]
  ring

/-- At order zero the continued Hurwitz zeta function has parameter derivative `-1`. -/
theorem hasDerivAt_complexHurwitzZeta_zero_left (c : ℂ) :
    HasDerivAt (complexHurwitzZeta 0) (-1) c := by
  simpa only [zero_sub] using
    (((hasDerivAt_const c (1 / 2 : ℂ)).sub (hasDerivAt_id' c)).congr_of_eventuallyEq
      (Eventually.of_forall complexHurwitzZeta_zero_left))

/-- The **joint continuation of the Hurwitz zeta function with a complex parameter**: there are
functions `H` and `R` on `ℂ × ℂ`, with `H` holomorphic on `s ≠ 1`, `0 < re c` and `R`
holomorphic on `0 < re c`, such that `H` agrees with the Hurwitz series on `1 < re s`,
`R(s, c) = (s - 1) H(s, c)` off `s = 1` with `R(1, c) = 1`, and
`H(-m, c) = -B_{m + 1}(c) / (m + 1)`. Here `H` is `TauCeti.complexHurwitzZeta`. -/
theorem complexHurwitzContinuation_exists :
    ∃ H R : ℂ × ℂ → ℂ,
      DifferentiableOn ℂ H {p | p.1 ≠ 1 ∧ 0 < p.2.re} ∧
      DifferentiableOn ℂ R {p | 0 < p.2.re} ∧
      ∀ c : ℂ, 0 < c.re →
        (∀ s : ℂ, 1 < s.re → H (s, c) = complexHurwitzSeries s c) ∧
        R (1, c) = 1 ∧
        (∀ s : ℂ, s ≠ 1 → R (s, c) = (s - 1) * H (s, c)) ∧
        (∀ m : ℕ, H (-(m : ℂ), c) =
          -((Polynomial.bernoulli (m + 1)).map (algebraMap ℚ ℂ)).eval c / (m + 1)) := by
  refine ⟨fun p ↦ complexHurwitzZeta p.1 p.2,
    fun p ↦ (p.1 - 1) * (complexHurwitzZeta p.1 p.2 - (Gamma p.1)⁻¹ / (p.1 - 1)) +
      (Gamma p.1)⁻¹,
    analyticOnNhd_complexHurwitzZeta.differentiableOn, ?_, fun c hc ↦
      ⟨fun s hs ↦ complexHurwitzZeta_eq_complexHurwitzSeries hs hc, by simp, fun s hs ↦ ?_,
        fun m ↦ ?_⟩⟩
  · intro p hp
    exact (((analyticAt_fst.sub analyticAt_const).mul
      (analyticOnNhd_complexHurwitzZeta_sub_inv_Gamma_div p hp)).add
        ((differentiable_one_div_Gamma.analyticAt _).comp analyticAt_fst)).differentiableAt
          |>.differentiableWithinAt
  · field_simp [sub_ne_zero.2 hs]
    ring
  · rw [eval_map_algebraMap]
    exact complexHurwitzZeta_neg_natCast m c

end TauCeti

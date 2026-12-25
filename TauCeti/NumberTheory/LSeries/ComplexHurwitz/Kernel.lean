/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Analytic.ComplexPower
import TauCeti.Analysis.Complex.PowerSeries.TaylorRemainder
import TauCeti.Analysis.Complex.Taylor.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.DividedDifference

/-!
# The Hurwitz kernel and its Bernoulli Taylor expansion

For complex `c` the **Hurwitz kernel** is `F_c(t) = t e^{-ct} / (1 - e^{-t})`, with its removable
value `F_c(0) = 1`. On `t > 0` it is `t` times the factor `e^{-ct} / (1 - e^{-t})` of the
Gamma-integral representation `ζ_H(s, c) = Γ(s)⁻¹ ∫₀^∞ t ^ (s - 1) e^{-ct} / (1 - e^{-t}) dt` of
the Hurwitz series (`TauCeti.complexHurwitzSeries_eq_integral`), so the integrand is
`t ^ (s - 2) F_c(t)`. Subtracting the Taylor polynomial of `F_c` at `t = 0` from `F_c` inside this
integrand continues the Hurwitz function to the left of `re s = 1`, so the coefficients of this
Taylor polynomial and the size of the remainder are the inputs of the continuation.

The kernel is holomorphic in `(c, t)` on `‖t‖ < 2π`, entire in `c`, and its Taylor coefficients
at `t = 0` are `b_k(c) = (-1) ^ k B_k(c) / k!`, where `B_k` is the Bernoulli polynomial: indeed
`F_c(t) = t e^{(1 - c) t} / (e ^ t - 1)` is the exponential generating function
of `B_k(1 - c) = (-1) ^ k B_k(c)`. This is the analytic counterpart of Mathlib's formal identity
`Polynomial.bernoulli_generating_function`, from which it is derived. The remainder after the
terms of degree `< N` is `O(‖t‖ ^ N)` uniformly for `c` in a compact set, and its derivative in `c`
is `-t` times the remainder after the terms of degree `< N - 1`.

## Main definitions

* `TauCeti.hurwitzKernel c t`: the kernel `t e^{-ct} / (1 - e^{-t})`, filled in by `1` at `t = 0`.
* `TauCeti.hurwitzKernelRemainder N c t`: the kernel minus its Taylor polynomial of degree `< N`
  at `t = 0`.

## Main results

* `TauCeti.hurwitzKernel_of_ne_zero`, `TauCeti.hurwitzKernel_zero_right`: the values of the
  kernel.
* `TauCeti.analyticAt_hurwitzKernel`: joint holomorphy in `(c, t)` on `‖t‖ < 2π`.
* `TauCeti.iteratedDeriv_hurwitzKernel_zero`: `∂ₜⁿ F_c(0) = (-1) ^ n B_n(c)`.
* `TauCeti.hasFPowerSeriesOnBall_hurwitzKernel`, `TauCeti.hasSum_hurwitzKernel`: the expansion
  `F_c(t) = ∑ₖ (-1) ^ k B_k(c) / k! tᵏ` on `‖t‖ < 2π`.
* `TauCeti.exists_norm_hurwitzKernelRemainder_le`: on every closed disc `‖t‖ ≤ r` with `r < 2π`,
  the remainder after `N` terms is at most `C ‖t‖ ^ N` uniformly for `c` in a compact set.
* `TauCeti.analyticAt_hurwitzKernelRemainder_right`,
  `TauCeti.hasDerivAt_hurwitzKernelRemainder_left`,
  `TauCeti.differentiable_hurwitzKernelRemainder_left`: the remainder is holomorphic in `t` on
  `‖t‖ < 2π`, entire in `c`, and its derivative in `c` is `-t` times the remainder after `N - 1`
  terms.

## References

* [NIST DLMF, §24.2](https://dlmf.nist.gov/24.2), equation (24.2.3), for the generating function
  of the Bernoulli polynomials, and [§25.11](https://dlmf.nist.gov/25.11), equation (25.11.25),
  for the Gamma integral of the Hurwitz zeta function.
-/

public section

open Complex Polynomial Filter Topology
open scoped Nat NNReal

namespace TauCeti

/-- The **Hurwitz kernel** `F_c(t) = t e^{-ct} / (1 - e^{-t})`, written as `e^{-ct}` divided by
the divided difference `(1 - e^{-t}) / t = dslope exp 0 (-t)`, so that its removable value at
`t = 0` is `1`. Its Taylor coefficients at `0` are `(-1) ^ k B_k(c) / k!`
(`TauCeti.hasSum_hurwitzKernel`). -/
noncomputable def hurwitzKernel (c t : ℂ) : ℂ :=
  exp (-(c * t)) / dslope exp 0 (-t)

theorem hurwitzKernel_def (c t : ℂ) : hurwitzKernel c t = exp (-(c * t)) / dslope exp 0 (-t) :=
  (rfl)

/-- The removable value `F_c(0) = 1` of the Hurwitz kernel. -/
@[simp]
theorem hurwitzKernel_zero_right (c : ℂ) : hurwitzKernel c 0 = 1 := by
  simp [hurwitzKernel_def, dslope_same]

/-- Away from `t = 0` the Hurwitz kernel is `t e^{-ct} / (1 - e^{-t})`. -/
theorem hurwitzKernel_of_ne_zero (c : ℂ) {t : ℂ} (ht : t ≠ 0) :
    hurwitzKernel c t = t * (exp (-(c * t)) / (1 - exp (-t))) := by
  rw [hurwitzKernel_def, dslope_of_ne _ (neg_ne_zero.2 ht), slope_def_field, exp_zero, sub_zero,
    div_div_eq_mul_div, ← neg_sub, div_neg]
  ring

/-- The Hurwitz kernel is jointly holomorphic in `(c, t)` on `‖t‖ < 2π`. -/
theorem analyticAt_hurwitzKernel {p : ℂ × ℂ} (hp : ‖p.2‖ < 2 * Real.pi) :
    AnalyticAt ℂ (fun q : ℂ × ℂ ↦ hurwitzKernel q.1 q.2) p := by
  have hd : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ dslope exp 0 (-q.2)) p :=
    (analyticAt_cexp.dslope 0).comp (analyticAt_snd.neg)
  exact (analyticAt_fst.mul analyticAt_snd).neg.cexp.div hd
    (Complex.dslope_exp_zero_ne_zero (by simpa using hp))

/-- For fixed `c`, the Hurwitz kernel is holomorphic in `t` on `‖t‖ < 2π`. -/
theorem analyticAt_hurwitzKernel_right (c : ℂ) {t : ℂ} (ht : ‖t‖ < 2 * Real.pi) :
    AnalyticAt ℂ (hurwitzKernel c) t :=
  (analyticAt_hurwitzKernel (p := (c, t)) ht).comp₂ analyticAt_const analyticAt_id

/-- The derivative of the Hurwitz kernel in the parameter: `∂_c F_c(t) = -t F_c(t)`. -/
theorem hasDerivAt_hurwitzKernel_left (c t : ℂ) :
    HasDerivAt (fun c ↦ hurwitzKernel c t) (-t * hurwitzKernel c t) c := by
  have hfun : (fun c ↦ hurwitzKernel c t) = fun c ↦ exp (-(c * t)) / dslope exp 0 (-t) :=
    funext fun c ↦ hurwitzKernel_def c t
  rw [hfun]
  refine ((hasDerivAt_mul_const t).neg.cexp.div_const _).congr_deriv ?_
  simp only [hurwitzKernel_def, Pi.neg_apply]
  ring

/-- On the disc `‖t‖ < 2π` the Hurwitz kernel satisfies `F_c(t) (e ^ t - 1) = t e ^ {(1 - c) t}`:
it is the generating function `t e ^ {(1 - c) t} / (e ^ t - 1)` of the `B_k(1 - c)`. -/
theorem hurwitzKernel_mul_exp_sub_one (c : ℂ) {t : ℂ} (ht : ‖t‖ < 2 * Real.pi) :
    hurwitzKernel c t * (exp t - 1) = t * exp ((1 - c) * t) := by
  have hd := Complex.dslope_exp_zero_ne_zero (w := -t) (by simpa using ht)
  have hsd := sub_smul_dslope exp 0 (-t)
  simp only [sub_zero, smul_eq_mul, exp_zero] at hsd
  rw [hurwitzKernel_def, div_mul_eq_mul_div, div_eq_iff hd]
  have he : exp t * exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hc : exp ((1 - c) * t) = exp t * exp (-(c * t)) := by rw [← exp_add]; ring_nf
  rw [hc]
  linear_combination (exp t * exp (-(c * t))) * hsd + exp (-(c * t)) * he

/-- The `n`-th derivative of the Hurwitz kernel at `t = 0` is the value of the Bernoulli
polynomial at `1 - c`: `∂ₜⁿ F_c(0) = B_n(1 - c)`. -/
private theorem iteratedDeriv_hurwitzKernel_zero_eq_aeval_one_sub (c : ℂ) (n : ℕ) :
    iteratedDeriv n (hurwitzKernel c) 0 = aeval (1 - c) (bernoulli n) := by
  have hF : AnalyticAt ℂ (hurwitzKernel c) 0 :=
    analyticAt_hurwitzKernel_right c (by simp [Real.pi_pos])
  -- Near `0`, `F_c(t) (e ^ t - 1) = t e ^ {(1 - c) t}`.
  have hfun : hurwitzKernel c * (fun t ↦ exp (1 * t) - 1) =ᶠ[𝓝 0]
      (fun t ↦ t) * fun t ↦ exp ((1 - c) * t) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) Real.two_pi_pos] with t ht
    simpa using hurwitzKernel_mul_exp_sub_one c (mem_ball_zero_iff.1 ht)
  -- Hence its Taylor series times `exp - 1` is `X * rescale (1 - c) exp`, as for the Bernoulli
  -- generating function.
  have hseries : taylorSeries (hurwitzKernel c) 0 * (PowerSeries.exp ℂ - 1) =
      PowerSeries.X * PowerSeries.rescale (1 - c) (PowerSeries.exp ℂ) := by
    have h := taylorSeries_congr hfun
    rw [taylorSeries_mul hF (by fun_prop), taylorSeries_mul (by fun_prop) (by fun_prop),
      taylorSeries_id, taylorSeries_cexp_const_mul_zero] at h
    have hsub : taylorSeries (fun t : ℂ ↦ exp (1 * t) - 1) 0 = PowerSeries.exp ℂ - 1 :=
      (taylorSeries_sub (f := fun t ↦ exp (1 * t)) (g := fun _ ↦ 1) (by fun_prop)
        analyticAt_const).trans <| by
          rw [taylorSeries_cexp_const_mul_zero]; simp [taylorSeries_const]
    rwa [hsub] at h
  have hne : PowerSeries.exp ℂ - 1 ≠ 0 := fun h ↦ by
    simpa using congrArg (PowerSeries.coeff 1) h
  have hB := (mul_left_inj' hne).1 (hseries.trans (bernoulli_generating_function (1 - c)).symm)
  have hcoeff := congrArg (PowerSeries.coeff n) hB
  rw [hF.coeff_taylorSeries_eq_iteratedDeriv_div, PowerSeries.coeff_mk, map_smul,
    div_eq_iff (by exact_mod_cast n.factorial_ne_zero)] at hcoeff
  rw [hcoeff, Rat.smul_def]
  push_cast
  field_simp

/-- The derivatives of the Hurwitz kernel at `t = 0`: `∂ₜⁿ F_c(0) = (-1) ^ n B_n(c)`,
where `B_n` is the Bernoulli polynomial with `B₁(c) = c - 1 / 2`, so its Taylor coefficients
are `(-1) ^ n B_n(c) / n!`. -/
@[simp]
theorem iteratedDeriv_hurwitzKernel_zero (c : ℂ) (n : ℕ) :
    iteratedDeriv n (hurwitzKernel c) 0 = (-1) ^ n * aeval c (bernoulli n) := by
  have h : (1 : ℂ) - c = aeval c (1 - X : ℚ[X]) := by simp
  rw [iteratedDeriv_hurwitzKernel_zero_eq_aeval_one_sub, h, ← aeval_comp, bernoulli_comp_one_sub_X]
  simp

/-- The first derivative of the Hurwitz kernel at `t = 0`: `∂ₜ F_c(0) = 1 / 2 - c`. -/
theorem deriv_hurwitzKernel_zero (c : ℂ) : deriv (hurwitzKernel c) 0 = 1 / 2 - c := by
  rw [← iteratedDeriv_one, iteratedDeriv_hurwitzKernel_zero, Polynomial.bernoulli_one]
  simp

/-- The **Bernoulli expansion of the Hurwitz kernel**: on the disc `‖t‖ < 2π`, `F_c` has the
power series `∑ₖ (-1) ^ k B_k(c) / k! tᵏ` at `0`. -/
theorem hasFPowerSeriesOnBall_hurwitzKernel (c : ℂ) :
    HasFPowerSeriesOnBall (hurwitzKernel c)
      (FormalMultilinearSeries.ofScalars ℂ fun k ↦ (-1) ^ k * aeval c (bernoulli k) / k !) 0
      (ENNReal.ofReal (2 * Real.pi)) := by
  have hdiff :
      DifferentiableOn ℂ (hurwitzKernel c) (Metric.eball 0 (ENNReal.ofReal (2 * Real.pi))) := by
    rw [Metric.eball_ofReal]
    exact fun t ht ↦ (analyticAt_hurwitzKernel_right c (by simpa using ht)).differentiableAt
      |>.differentiableWithinAt
  convert hdiff.hasFPowerSeriesOnBall_ofScalars_eball (by simp [Real.pi_pos]) using 3 with k
  rw [iteratedDeriv_hurwitzKernel_zero]
  ring

/-- The **Bernoulli expansion of the Hurwitz kernel**:
`F_c(t) = ∑ₖ (-1) ^ k B_k(c) / k! tᵏ` for `‖t‖ < 2π`. -/
theorem hasSum_hurwitzKernel (c : ℂ) {t : ℂ} (ht : ‖t‖ < 2 * Real.pi) :
    HasSum (fun k ↦ (-1) ^ k * aeval c (bernoulli k) / k ! * t ^ k) (hurwitzKernel c t) := by
  have h := (hasFPowerSeriesOnBall_hurwitzKernel c).hasSum
    (y := t) (by rw [Metric.eball_ofReal]; simpa using ht)
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using h

/-- The remainder `F_c(t) - ∑_{k < N} (-1) ^ k B_k(c) / k! tᵏ` of the Hurwitz kernel after its
Taylor terms of degree `< N` at `t = 0`. It is `O(‖t‖ ^ N)` uniformly for `c` in compact sets
(`TauCeti.exists_norm_hurwitzKernelRemainder_le`). -/
noncomputable def hurwitzKernelRemainder (N : ℕ) (c t : ℂ) : ℂ :=
  hurwitzKernel c t - ∑ k ∈ Finset.range N, (-1) ^ k * aeval c (bernoulli k) / k ! * t ^ k

theorem hurwitzKernelRemainder_def (N : ℕ) (c t : ℂ) :
    hurwitzKernelRemainder N c t =
      hurwitzKernel c t - ∑ k ∈ Finset.range N, (-1) ^ k * aeval c (bernoulli k) / k ! * t ^ k :=
  (rfl)

/-- With no Taylor terms subtracted, the remainder is the Hurwitz kernel itself. -/
@[simp]
theorem hurwitzKernelRemainder_zero (c t : ℂ) : hurwitzKernelRemainder 0 c t = hurwitzKernel c t :=
  by simp [hurwitzKernelRemainder_def]

/-- Subtracting one more Taylor term from the remainder of the Hurwitz kernel. -/
theorem hurwitzKernelRemainder_succ (N : ℕ) (c t : ℂ) :
    hurwitzKernelRemainder (N + 1) c t =
      hurwitzKernelRemainder N c t - (-1) ^ N * aeval c (bernoulli N) / N ! * t ^ N := by
  rw [hurwitzKernelRemainder_def, hurwitzKernelRemainder_def, Finset.sum_range_succ,
    sub_add_eq_sub_sub]

/-- For fixed `c`, the remainder `t ↦ hurwitzKernelRemainder N c t` is holomorphic on
`‖t‖ < 2π`. -/
theorem analyticAt_hurwitzKernelRemainder_right (N : ℕ) (c : ℂ) {t : ℂ}
    (ht : ‖t‖ < 2 * Real.pi) :
    AnalyticAt ℂ (hurwitzKernelRemainder N c) t := by
  have hfun : hurwitzKernelRemainder N c = fun w ↦ hurwitzKernel c w -
      ∑ k ∈ Finset.range N, (-1) ^ k * aeval c (bernoulli k) / k ! * w ^ k :=
    funext fun w ↦ hurwitzKernelRemainder_def N c w
  rw [hfun]
  exact (analyticAt_hurwitzKernel_right c ht).sub
    (Finset.analyticAt_fun_sum _ fun k _ ↦ analyticAt_const.mul (analyticAt_id.pow k))

/-- **Uniform Taylor remainder of the Hurwitz kernel.** For every compact set `K` of parameters,
every `N` and every radius `r < 2π` there is `C` with
`‖F_c(t) - ∑_{k < N} (-1) ^ k B_k(c) / k! tᵏ‖ ≤ C ‖t‖ ^ N` for all `c ∈ K` and `‖t‖ ≤ r`. -/
theorem exists_norm_hurwitzKernelRemainder_le {K : Set ℂ} (hK : IsCompact K) (N : ℕ) {r : ℝ}
    (hr : r < 2 * Real.pi) :
    ∃ C, ∀ c ∈ K, ∀ t : ℂ, ‖t‖ ≤ r → ‖hurwitzKernelRemainder N c t‖ ≤ C * ‖t‖ ^ N := by
  -- Work on a slightly larger disc of radius `R` with `r < R < 2π`.
  obtain ⟨R, hRpos, hrR, hR2π⟩ : ∃ R : ℝ≥0, (0 : ℝ) < R ∧ r < R ∧ (R : ℝ) < 2 * Real.pi := by
    have h0 := le_max_right r 0
    refine ⟨((max r 0 + 2 * Real.pi) / 2).toNNReal, ?_⟩
    rw [Real.coe_toNNReal _ (by linarith [Real.two_pi_pos])]
    exact ⟨by linarith [Real.two_pi_pos], by linarith [le_max_left r 0, Real.two_pi_pos],
      by linarith [max_lt hr Real.two_pi_pos]⟩
  -- The kernel is bounded by `S` on `K × closedBall 0 R`.
  obtain ⟨S, hS⟩ := (hK.prod (isCompact_closedBall (0 : ℂ) R)).exists_bound_of_continuousOn
    (f := fun q : ℂ × ℂ ↦ hurwitzKernel q.1 q.2) fun q hq ↦
      (analyticAt_hurwitzKernel (lt_of_le_of_lt (by simpa using hq.2) hR2π)).continuousAt
        |>.continuousWithinAt
  refine ⟨(1 + N) * S / (R : ℝ) ^ N, fun c hc t ht ↦ ?_⟩
  have hps : HasFPowerSeriesOnBall (hurwitzKernel c)
      (FormalMultilinearSeries.ofScalars ℂ fun k ↦ (-1) ^ k * aeval c (bernoulli k) / k !) 0 R :=
    (hasFPowerSeriesOnBall_hurwitzKernel c).mono (ENNReal.coe_pos.2 (NNReal.coe_pos.1 hRpos))
      (by rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hR2π.le)
  have hbound := hps.norm_sub_partialSum_le (M := S)
    (fun y hy ↦ hS (c, y) ⟨hc, Metric.ball_subset_closedBall hy⟩) N (ht.trans_lt hrR)
  have hsum : (FormalMultilinearSeries.ofScalars ℂ
      fun k ↦ (-1) ^ k * aeval c (bernoulli k) / k !).partialSum N t =
      ∑ k ∈ Finset.range N, (-1) ^ k * aeval c (bernoulli k) / k ! * t ^ k := by
    simp [FormalMultilinearSeries.partialSum, mul_comm]
  rw [hsum, ← hurwitzKernelRemainder_def, div_pow] at hbound
  calc ‖hurwitzKernelRemainder N c t‖ ≤ (1 + N) * S * (‖t‖ ^ N / (R : ℝ) ^ N) := hbound
    _ = (1 + N) * S / (R : ℝ) ^ N * ‖t‖ ^ N := by ring

/-- The derivative in the parameter of the remainder of the Hurwitz kernel: removing one more
Taylor term, `∂_c (F_c(t) - ∑_{k ≤ N} b_k(c) tᵏ) = -t (F_c(t) - ∑_{k < N} b_k(c) tᵏ)`, because
`∂_c F_c(t) = -t F_c(t)` and `∂_c b_{k + 1}(c) = -b_k(c)`. -/
theorem hasDerivAt_hurwitzKernelRemainder_left (N : ℕ) (c t : ℂ) :
    HasDerivAt (fun c ↦ hurwitzKernelRemainder (N + 1) c t) (-t * hurwitzKernelRemainder N c t)
      c := by
  have hterm (k : ℕ) :
      HasDerivAt (fun c : ℂ ↦ (-1) ^ k * aeval c (Polynomial.bernoulli k) / k ! * t ^ k)
        ((-1) ^ k * aeval c (derivative (Polynomial.bernoulli k)) / k ! * t ^ k) c :=
    (((Polynomial.hasDerivAt_aeval _ c).const_mul _).div_const _).mul_const _
  have hsum := (hasDerivAt_hurwitzKernel_left c t).sub
    (HasDerivAt.fun_sum (u := Finset.range (N + 1)) fun k _ ↦ hterm k)
  have hfun : (fun c ↦ hurwitzKernelRemainder (N + 1) c t) = (fun c ↦ hurwitzKernel c t) -
      fun c ↦ ∑ k ∈ Finset.range (N + 1), (-1) ^ k * aeval c (bernoulli k) / k ! * t ^ k :=
    funext fun c ↦ hurwitzKernelRemainder_def (N + 1) c t
  rw [hfun]
  refine hsum.congr_deriv ?_
  -- Since `B_{k + 1}' = (k + 1) B_k`, the derivative of the term of degree `k + 1` is `-t` times
  -- the term of degree `k`, and the constant term `B_0 = 1` has derivative `0`.
  have hshift (k : ℕ) : (-1) ^ (k + 1) * aeval c (derivative (bernoulli (k + 1))) / (k + 1)! *
      t ^ (k + 1) = -t * ((-1) ^ k * aeval c (bernoulli k) / k ! * t ^ k) := by
    simp [derivative_bernoulli_add_one, Nat.factorial_succ]
    field_simp
    ring
  rw [hurwitzKernelRemainder_def, Finset.sum_range_succ', mul_sub, Finset.mul_sum]
  simp [hshift]

/-- For every `N` and `t`, the remainder `c ↦ hurwitzKernelRemainder N c t` is entire. -/
theorem differentiable_hurwitzKernelRemainder_left (N : ℕ) (t : ℂ) :
    Differentiable ℂ (fun c ↦ hurwitzKernelRemainder N c t) := by
  cases N with
  | zero =>
    simp only [hurwitzKernelRemainder_zero]
    exact fun c ↦ (hasDerivAt_hurwitzKernel_left c t).differentiableAt
  | succ N =>
    exact fun c ↦ (hasDerivAt_hurwitzKernelRemainder_left N c t).differentiableAt

end TauCeti

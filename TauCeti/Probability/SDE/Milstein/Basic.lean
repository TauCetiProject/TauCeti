/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.ODE.RungeKutta.ExplicitEuler
public import TauCeti.Probability.BrownianMotion.Filtered
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# The Milstein scheme

For the scalar stochastic differential equation `dX = f(X) dt + g(X) dB`, `X_0 = x₀`, the Milstein
scheme with step `h ≥ 0` is
`u_{n+1} = u_n + f(u_n) h + g(u_n) ΔB_n + g'(u_n) g(u_n) (ΔB_n² - h) / 2`, `u_0 = x₀`, with the
Brownian increments `ΔB_n = B((n + 1) h) - B(n h)`. For `g = 0` it is the explicit Euler method for
`u' = f(u)`, and for constant `g` the last term vanishes and it is the Euler–Maruyama scheme.

Since `ΔB_n² - h` has mean `0`, one step from a point `x₀` has the mean `x₀ + f(x₀) h` of the
drift step.

## Main definitions

* `TauCeti.milsteinScheme f g h B x₀ n`: the `n`-th iterate `u_n` of the Milstein scheme.

## Main results

* `TauCeti.milsteinScheme_zero_diffusion`, `TauCeti.milsteinScheme_const_succ`: the special cases
  `g = 0` (the explicit Euler method `TauCeti.explicitEuler` as a one-step method) and `g`
  constant.
* `MeasureTheory.Adapted.measurable_milsteinScheme`: `u_n` is known at time `n h`.
* `ProbabilityTheory.IsPreBrownianReal.integral_milsteinScheme_one`: one step from `x₀` has mean
  `x₀ + f(x₀) h`, for a pre-Brownian motion `B`.

## References

* G. J. Lord, C. E. Powell, T. Shardlow, *An Introduction to Computational Stochastic PDEs*,
  Cambridge University Press, 2014, Definition 8.24, p. 333, and p. 334.
* P. E. Kloeden, E. Platen, *Numerical Solution of Stochastic Differential Equations*,
  Springer, 1992, §10.3, (3.1), p. 345.
* B. Braams, `lean-NASC` (<https://github.com/bjbraams/lean-NASC>), file
  `NASC/StochasticEquations/TimeStepping.lean`: its strong error bound for the Milstein scheme
  (`NASC.exists_milstein_strong_error_bound`) states the recursion of the scheme, without a proof.
  The definition here follows that recursion; the results and proofs of this file are new.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti

variable {Ω : Type*}

/-! ### The scheme -/

/-- The scalar **Milstein scheme** with step `h` for `dX = f(X) dt + g(X) dB`, `X 0 = x₀`:
`u (n+1) = u n + f(u n) h + g(u n) ΔBₙ + g'(u n) g(u n) (ΔBₙ² - h) / 2`, where
`ΔBₙ = B((n + 1) h) - B(n h)`. -/
def milsteinScheme (f g : ℝ → ℝ) (h : ℝ≥0) (B : ℝ≥0 → Ω → ℝ) (x₀ : ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ ↦ x₀
  | n + 1 => fun ω ↦
      let u := milsteinScheme f g h B x₀ n ω
      let dB := B ((n + 1 : ℕ) * h) ω - B (n * h) ω
      u + f u * h + g u * dB + deriv g u * g u / 2 * (dB ^ 2 - h)

variable (f g : ℝ → ℝ) (h : ℝ≥0) (B : ℝ≥0 → Ω → ℝ) (x₀ : ℝ)

/-- The Milstein scheme starts at `x₀`. -/
@[simp]
theorem milsteinScheme_zero (ω : Ω) : milsteinScheme f g h B x₀ 0 ω = x₀ := (rfl)

/-- One step of the Milstein scheme. -/
theorem milsteinScheme_succ (n : ℕ) (ω : Ω) : milsteinScheme f g h B x₀ (n + 1) ω =
    milsteinScheme f g h B x₀ n ω + f (milsteinScheme f g h B x₀ n ω) * h +
      g (milsteinScheme f g h B x₀ n ω) * (B ((n + 1 : ℕ) * h) ω - B (n * h) ω) +
      deriv g (milsteinScheme f g h B x₀ n ω) * g (milsteinScheme f g h B x₀ n ω) / 2 *
        ((B ((n + 1 : ℕ) * h) ω - B (n * h) ω) ^ 2 - h) :=
  (rfl)

/-- The first Milstein step in terms of the driving increment over the initial interval. -/
theorem milsteinScheme_one (ω : Ω) : milsteinScheme f g h B x₀ 1 ω =
    x₀ + f x₀ * h + g x₀ * (B h ω - B 0 ω) +
      deriv g x₀ * g x₀ / 2 * ((B h ω - B 0 ω) ^ 2 - h) := by
  rw [milsteinScheme_succ, milsteinScheme_zero]
  simp

/-- Without noise the Milstein scheme is the explicit Euler method for `u' = f(u)` with constant
step `h`, as a one-step method (`TauCeti.oneStepSeq` of `TauCeti.explicitEuler`). -/
theorem milsteinScheme_zero_diffusion (n : ℕ) (ω : Ω) :
    milsteinScheme f (fun _ ↦ 0) h B x₀ n ω =
      oneStepSeq (explicitEuler.increment fun _ u ↦ f u) 0 (fun _ ↦ (h : ℝ)) x₀ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [milsteinScheme_succ, ih, oneStepSeq_succ, explicitEuler_increment, smul_eq_mul]
    simp [mul_comm]

/-- For additive noise, `g = c`, the correction term vanishes and the Milstein scheme is the
Euler–Maruyama scheme. -/
theorem milsteinScheme_const_succ (c : ℝ) (n : ℕ) (ω : Ω) :
    milsteinScheme f (fun _ ↦ c) h B x₀ (n + 1) ω =
      milsteinScheme f (fun _ ↦ c) h B x₀ n ω + f (milsteinScheme f (fun _ ↦ c) h B x₀ n ω) * h +
        c * (B ((n + 1 : ℕ) * h) ω - B (n * h) ω) := by
  simp [milsteinScheme_succ]

/-! ### Measurability and the mean of one step -/

variable {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ} {P : Measure Ω} {f g h B x₀}

/-- For measurable coefficients and an adapted process `B`, the iterate `u_n` of the Milstein scheme
is known at time `n h`. -/
theorem _root_.MeasureTheory.Adapted.measurable_milsteinScheme (hB : Adapted F B)
    (hf : Measurable f) (hg : Measurable g) (n : ℕ) :
    Measurable[F (n * h)] (milsteinScheme f g h B x₀ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hst : (n : ℝ≥0) * h ≤ (n + 1 : ℕ) * h := by gcongr; exact n.le_succ
    have hu := ih.mono (F.mono hst) le_rfl
    have hΔ := (hB ((n + 1 : ℕ) * h)).sub ((hB (n * h)).mono (F.mono hst) le_rfl)
    exact ((hu.add ((hf.comp hu).mul_const _)).add ((hg.comp hu).mul hΔ)).add
      (((((measurable_deriv g).comp hu).mul (hg.comp hu)).div_const 2).mul
        ((hΔ.pow_const 2).sub_const _))

/-- **One Milstein step has the mean of the drift step**: from `x₀` its mean is `x₀ + f(x₀) h`,
since the increment `ΔB` over the step has mean `0` and mean square `h`. -/
theorem _root_.ProbabilityTheory.IsPreBrownianReal.integral_milsteinScheme_one
    (hB : IsPreBrownianReal B P) (f g : ℝ → ℝ) (h : ℝ≥0) (x₀ : ℝ) :
    ∫ ω, milsteinScheme f g h B x₀ 1 ω ∂P = x₀ + f x₀ * h := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hi (k : ℕ) : Integrable (fun ω ↦ (B h ω - B 0 ω) ^ k) P := hB.integrable_pow_sub _ _ k
  have hi1 : Integrable (fun ω ↦ B h ω - B 0 ω) P := by simpa using hi 1
  have m1 : ∫ ω, (B h ω - B 0 ω) ∂P = 0 := by
    simpa using (hB.hasLaw_sub_of_le (zero_le (a := h))).integral_eq
  have m2 : ∫ ω, (B h ω - B 0 ω) ^ 2 ∂P = h := by
    rw [hB.integral_sq_sub_of_le (zero_le (a := h)), NNReal.coe_zero, sub_zero]
  simp only [milsteinScheme_one]
  -- The step is `a + b ΔB + c ΔB²` with deterministic `a`, `b`, `c`.
  rw [integral_congr_ae (.of_forall fun ω ↦ show _ = (x₀ + f x₀ * h - deriv g x₀ * g x₀ / 2 * h) +
      g x₀ * (B h ω - B 0 ω) + deriv g x₀ * g x₀ / 2 * (B h ω - B 0 ω) ^ 2 by ring),
    integral_add (by fun_prop) (by fun_prop), integral_add (by fun_prop) (by fun_prop),
    integral_const_mul, integral_const_mul, m1, m2]
  simp

end TauCeti

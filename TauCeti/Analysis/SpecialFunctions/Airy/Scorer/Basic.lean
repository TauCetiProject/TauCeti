/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Basic
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Airy.Equation
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Values
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.Exp.PowerDecay

/-!
# The Scorer functions `Hi` and `Gi`

The Scorer function `Hi` is defined by the Laplace-type integral (DLMF 9.12.20)

$$\operatorname{Hi}(z) = \frac{1}{\pi} \int_0^\infty \exp\!\left(-\frac{t^3}{3} + z t\right) dt,$$

which converges absolutely for every complex `z`, and `Gi = Bi − Hi` (DLMF 9.12.11).

The integrand is the power-decay kernel of `TauCeti.MeasureTheory.Integral.Exp.PowerDecay` with
`p = 3`, `b = 1/3` and `q = 0`. Differentiating under the integral sign shows that `Hi` is
entire, with the iterated derivatives given by the moments `π⁻¹ ∫₀^∞ tⁿ exp(−t³/3 + z t) dt`; at
the origin these are Gamma values, `Hi⁽ⁿ⁾(0) = 3^{(n−2)/3} Γ((n+1)/3) / π`. Since
`(t² − z) exp(−t³/3 + z t) = −∂ₜ exp(−t³/3 + z t)`, the second moment equals `z` times the zeroth
moment plus `1`, which is the inhomogeneous Airy equation `Hi'' = z Hi + 1/π` (DLMF 9.12.1). For a
cube root of unity `ν`, the rotation `f ↦ (z ↦ ν f(ν z))` preserves every equation
`w'' = z w + c` (`TauCeti.airy_inhomogeneous_ode_rotation`); with `ν = e^{∓2πi/3}` this gives the
`Hi` part of DLMF 9.12.3. Since `Bi'' = z Bi`, `Gi = Bi − Hi` solves `Gi'' = z Gi − 1/π`
(DLMF 9.12.3), and every entire solution of `w'' = z w + 1/π` differs from `Hi` by a solution of
Airy's equation, a combination of `Ai` and `Bi` (DLMF 9.12.2). On the real line `Hi` is real.

## Main results

* `TauCeti.scorerHi`, `TauCeti.scorerGi` — the Scorer functions; `Real.scorerHi`,
  `Real.scorerGi` their real restrictions, `Real.scorerHi_eq_integral` — the real integral
  formula for `Real.scorerHi`, and `Real.scorerHi_ofReal` — `Hi(x)` is the cast of
  `Real.scorerHi x`.
* `Nat.integrableOn_pow_mul_cexp_neg_cube_div_three_add_mul` — integrability of the moment
  integrands on `(0, ∞)`, and
  `Complex.integrableOn_cexp_neg_cube_div_three_add_mul_mul_cos` — integrability of
  `exp(−t³/3 + a t) cos(b t + c)` on `(0, ∞)`.
* `Nat.iterate_deriv_scorerHi` — the iterated derivatives of `Hi` as moment integrals.
* `TauCeti.differentiable_scorerHi`, `TauCeti.differentiable_scorerGi` — `Hi` and `Gi` are
  entire; `Real.hasDerivAt_scorerHi` — `Real.scorerHi′(x) = π⁻¹ ∫₀^∞ t exp(−t³/3 + x t) dt`,
  and `Real.hasDerivAt_scorerGi` — `Real.scorerGi′(x) = Re Gi′(x)`; and
  `Real.differentiable_scorerHi`, `Real.differentiable_scorerGi` — the real restrictions are
  differentiable.
* `TauCeti.scorerHi_ode` — `Hi'' = z Hi + 1/π` (DLMF 9.12.1).
* `Complex.scorerGi_ode` — `Gi'' = z Gi − 1/π` (DLMF 9.12.3), and
  `TauCeti.scorerHi_rotation_ode` — `z ↦ ν Hi(ν z)` solves `w'' = z w + 1/π` when `ν³ = 1`
  (DLMF 9.12.3).
* DLMF 9.12.2, every entire solution `w` of `w'' = z w + 1/π` is `Hi + c₁ Ai + c₂ Bi`, is the
  application
  `TauCeti.differentiable_scorerHi.exists_eq_add_airy_combination hw TauCeti.scorerHi_ode hode` of
  `Differentiable.exists_eq_add_airy_combination` in
  `TauCeti.Analysis.SpecialFunctions.Airy.Equation`. This file imports that module privately, so
  a caller must also import `TauCeti.Analysis.SpecialFunctions.Airy.Equation` to use it.
* `Nat.iterate_deriv_scorerHi_zero` — `Hi⁽ⁿ⁾(0) = 3^{(n−2)/3} Γ((n+1)/3) / π`, and
  `TauCeti.scorerHi_zero` — `Hi(0) = 3^{−2/3} Γ(1/3) / π`;
  `TauCeti.deriv_scorerHi_zero` — `Hi′(0) = 3^{−1/3} Γ(2/3) / π`.
* `TauCeti.deriv_scorerGi` — `Gi′ = Bi′ − Hi′`; `TauCeti.scorerGi_zero` and
  `TauCeti.deriv_scorerGi_zero` — the Gamma values of `Gi` and `Gi′` at the origin
  (DLMF 9.12.6–9.12.7), with the corresponding ratios to `Hi`, `Bi` and their derivatives.
* `TauCeti.scorerHi_zero_eq_two_div_three_mul_airyBi_zero`,
  `TauCeti.deriv_scorerHi_zero_eq_two_div_three_mul_deriv_airyBi_zero` — `Hi(0) = ⅔ Bi(0)` and
  `Hi′(0) = ⅔ Bi′(0)` (DLMF 9.12.6–9.12.7), from `Γ(⅓) Γ(⅔) = 2π/√3`.
* `TauCeti.scorerGi_eq_scorerHi_rotations` —
  `Gi(z) = ½ e^{πi/3} Hi(z e^{−2πi/3}) + ½ e^{−πi/3} Hi(z e^{2πi/3})` (DLMF 9.12.12), and
  `TauCeti.deriv_scorerGi_eq_deriv_scorerHi_rotations` — its derivative.
* `TauCeti.scorerGi_eq_scorerHi_mul_exp_two_pi_mul_I_div_three_add_I_mul_airyAi`,
  `TauCeti.scorerGi_eq_scorerHi_mul_exp_neg_two_pi_mul_I_div_three_sub_I_mul_airyAi` —
  `Gi(z) = e^{∓πi/3} Hi(z e^{±2πi/3}) ± i Ai(z)` (DLMF 9.12.13).
* `TauCeti.scorerHi_eq_scorerHi_mul_exp_two_pi_mul_I_div_three_add_airyAi_rotation`,
  `TauCeti.scorerHi_eq_scorerHi_mul_exp_neg_two_pi_mul_I_div_three_add_airyAi_rotation` —
  `Hi(z) = e^{±2πi/3} Hi(z e^{±2πi/3}) + 2 e^{∓πi/6} Ai(z e^{∓2πi/3})` (DLMF 9.12.14).
* `Complex.integrableOn_cexp_neg_cube_div_three_sub_mul_cos`,
  `TauCeti.scorerGi_eq_integral_cexp_mul_cos` — the absolutely convergent integral
  `Gi(z) = −π⁻¹ ∫₀^∞ exp(−t³/3 − z t/2) cos(√3 z t/2 + 2π/3) dt` (DLMF 9.12.21), obtained by
  applying the connection formula DLMF 9.12.12 to the defining integral of `Hi`, which combines
  the two exponentials `exp(z e^{∓2πi/3} t)` into a cosine.

The connection formulas are proved through the uniqueness theorem for Airy's equation: a
combination of rotations `z ↦ ν Hi(ν z)` whose coefficients sum to `0` solves Airy's equation, and
it is identified with `Ai` or `Bi` by its value and derivative at the origin
(`TauCeti.eq_of_airy_ode`), which are the Gamma values above.

The norm, integrability and differentiation lemmas for the moment integrals, the decay of the
kernel at infinity and the Gamma values at the origin are shared with the integral of `Ai² + Bi²`
in `TauCeti.Analysis.SpecialFunctions.Airy.Product.Integral` through
`TauCeti.MeasureTheory.Integral.Exp.PowerDecay`, whose proofs were extracted from that file. The
argument for the equation `Hi'' = z Hi + 1/π` is proved here; it is adapted from the proof of the
product differential equation `TauCeti.airyAi_sq_add_airyBi_sq_differential_equation` in
`TauCeti.Analysis.SpecialFunctions.Airy.Product.Integral`. The rotation argument is adapted from
the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Airy/Scorer/Representations.lean`, whose `Hi` is defined by its Maclaurin series rather
than by the integral used here; that file also states the connection formulas DLMF
9.12.12–9.12.14, which are proved here from the integral definition of `Hi` and the uniqueness
theorem for Airy's equation instead. The equation for `Gi` and the general solution (DLMF 9.12.2)
are adapted from `scorerGi_ode` and `scorer_general_solution` in lean-DLMF's file
`DLMF/Airy/Basic/Scorer.lean`. The values of `Gi` and `Gi′` at the origin are adapted
from `scorer_zero` and `scorerDeriv_zero` in that same file. The statement of DLMF 9.12.21
follows `scorerGi_exp_cos_integral` in lean-DLMF's `DLMF/Airy/Scorer/Representations.lean`; it is
derived here from the connection formula 9.12.12 instead of the differential equation used there.

## References

* NIST Digital Library of Mathematical Functions, §9.12, <https://dlmf.nist.gov/9.12>.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

/-- The Scorer function `Hi(z) = π⁻¹ ∫₀^∞ exp(−t³/3 + z t) dt` (DLMF 9.12.20). -/
def scorerHi (z : ℂ) : ℂ :=
  (π : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 3 / 3 + z * t)

/-- The defining integral of `Hi`. -/
theorem _root_.Complex.scorerHi_def (z : ℂ) :
    scorerHi z = (π : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 3 / 3 + z * t) := (rfl)

/-- The Scorer function `Gi = Bi − Hi` (DLMF 9.12.11). -/
def scorerGi (z : ℂ) : ℂ := airyBi z - scorerHi z

/-- The defining expression of `Gi`. -/
theorem _root_.Complex.scorerGi_def (z : ℂ) : scorerGi z = airyBi z - scorerHi z := (rfl)

/-- The real restriction of `Hi`. -/
def _root_.Real.scorerHi (x : ℝ) : ℝ := (TauCeti.scorerHi x).re

/-- The defining expression of the real restriction of `Hi`. -/
theorem _root_.Real.scorerHi_def (x : ℝ) : Real.scorerHi x = (TauCeti.scorerHi x).re := (rfl)

/-- The real restriction of `Gi`. -/
def _root_.Real.scorerGi (x : ℝ) : ℝ := (TauCeti.scorerGi x).re

/-- The defining expression of the real restriction of `Gi`. -/
theorem _root_.Real.scorerGi_def (x : ℝ) : Real.scorerGi x = (TauCeti.scorerGi x).re := (rfl)

/-- For real `x`, the moment integral `∫₀^∞ tⁿ exp(−t³/3 + x t) dt` is the cast of the
corresponding real integral. -/
private theorem integral_pow_mul_cexp_ofReal (n : ℕ) (x : ℝ) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n * cexp (-(t : ℂ) ^ 3 / 3 + x * t) =
      ((∫ t in Ioi (0 : ℝ), t ^ n * Real.exp (-t ^ 3 / 3 + x * t) : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  push_cast
  ring_nf

/-- `Hi(x)` for real `x` is the cast of the real integral `π⁻¹ ∫₀^∞ exp(−t³/3 + x t) dt`. -/
private theorem scorerHi_ofReal_eq_integral (x : ℝ) :
    scorerHi x = ((π⁻¹ * ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 3 / 3 + x * t) : ℝ) : ℂ) := by
  simpa only [pow_zero, one_mul, ofReal_mul, ofReal_inv, ← Complex.scorerHi_def] using
    congrArg ((π : ℂ)⁻¹ * ·) (integral_pow_mul_cexp_ofReal 0 x)

/-- The real restriction of `Hi` is the real integral
`Real.scorerHi x = π⁻¹ ∫₀^∞ exp(−t³/3 + x t) dt`. -/
theorem _root_.Real.scorerHi_eq_integral (x : ℝ) :
    Real.scorerHi x = π⁻¹ * ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 3 / 3 + x * t) := by
  rw [Real.scorerHi_def, scorerHi_ofReal_eq_integral, ofReal_re]

/-- On the real line `Hi` is real: `Hi(x)` is the cast of its real restriction. -/
@[simp]
theorem _root_.Real.scorerHi_ofReal (x : ℝ) : TauCeti.scorerHi x = Real.scorerHi x := by
  rw [scorerHi_ofReal_eq_integral, Real.scorerHi_eq_integral]

/-! ### Moment integrals -/

/-- The moment integrand of `Hi` is the power-decay kernel with `p = 3`, `q = n` and
`b = 1/3`. -/
private theorem pow_mul_cexp_neg_cube_div_three_add_mul_eq (n : ℕ) (z : ℂ) (t : ℝ) :
    (t : ℂ) ^ n * cexp (-(t : ℂ) ^ 3 / 3 + z * t) =
      (t : ℂ) ^ ((n : ℝ) : ℂ) * cexp (z * t - ((1 / 3 * t ^ (3 : ℝ) : ℝ) : ℂ)) := by
  rw [ofReal_natCast, cpow_natCast, Real.rpow_ofNat]
  push_cast
  ring_nf

/-- For every natural number `n` and complex `z`, the moment integrand
`t ↦ tⁿ exp(−t³/3 + z t)` is Bochner integrable on `(0, ∞)`. -/
theorem _root_.Nat.integrableOn_pow_mul_cexp_neg_cube_div_three_add_mul (n : ℕ) (z : ℂ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ n * cexp (-(t : ℂ) ^ 3 / 3 + z * t)) (Ioi 0) := by
  simpa only [pow_mul_cexp_neg_cube_div_three_add_mul_eq] using
    integrableOn_cpow_mul_cexp_mul_sub_mul_rpow (p := 3) (q := n) (b := 1 / 3) (by norm_num)
      (by linarith [n.cast_nonneg (α := ℝ)]) (by norm_num) z

/-- The integrand `t ↦ exp(−t³/3 + z t)` of `Hi` is Bochner integrable on `(0, ∞)`. -/
theorem _root_.Complex.integrableOn_cexp_neg_cube_div_three_add_mul (z : ℂ) :
    IntegrableOn (fun t : ℝ => cexp (-(t : ℂ) ^ 3 / 3 + z * t)) (Ioi 0) := by
  simpa only [pow_zero, one_mul] using
    Nat.integrableOn_pow_mul_cexp_neg_cube_div_three_add_mul 0 z

/-- `t ↦ exp(−t³/3 + a t) cos(b t + c)` is integrable on `(0, ∞)` for all complex `a`, `b`, `c`:
writing the cosine as a sum of two exponentials reduces it to the integrand of `Hi`. -/
theorem _root_.Complex.integrableOn_cexp_neg_cube_div_three_add_mul_mul_cos (a b c : ℂ) :
    IntegrableOn (fun t : ℝ => cexp (-(t : ℂ) ^ 3 / 3 + a * t) * cos (b * t + c)) (Ioi 0) := by
  refine IntegrableOn.congr_fun
    (((integrableOn_cexp_neg_cube_div_three_add_mul (a + b * I)).const_mul (cexp (c * I) / 2)).add
      ((integrableOn_cexp_neg_cube_div_three_add_mul (a - b * I)).const_mul (cexp (-c * I) / 2)))
    (fun t _ => ?_) measurableSet_Ioi
  rw [Pi.add_apply, cos, mul_div_assoc', mul_add, add_div, ← exp_add, ← exp_add,
    mul_comm (cexp (c * I) / 2), mul_comm (cexp (-c * I) / 2), mul_div_assoc', mul_div_assoc',
    ← exp_add, ← exp_add]
  ring_nf

/-- `t ↦ exp(−t³/3 + a t)` is integrable on `(0, ∞)`. -/
theorem _root_.Real.integrableOn_exp_neg_cube_div_three_add_mul (a : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t ^ 3 / 3 + a * t)) (Ioi 0) := by
  refine IntegrableOn.congr_fun (Complex.integrableOn_cexp_neg_cube_div_three_add_mul a).norm
    (fun t _ => ?_) measurableSet_Ioi
  rw [norm_exp]
  congr 1
  simp [pow_succ]

/-- The derivative of `w ↦ ∫₀^∞ tⁿ exp(−t³/3 + w t) dt` is obtained by multiplying the integrand
by `t`. -/
theorem _root_.Nat.hasDerivAt_integral_pow_mul_cexp_neg_cube_div_three_add_mul (n : ℕ) (z : ℂ) :
    HasDerivAt
      (fun w : ℂ => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n * cexp (-(t : ℂ) ^ 3 / 3 + w * t))
      (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (n + 1) * cexp (-(t : ℂ) ^ 3 / 3 + z * t)) z := by
  have h := hasDerivAt_integral_cpow_mul_cexp_mul_sub_mul_rpow (p := 3) (q := n) (b := 1 / 3)
    (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)]) (by norm_num) z
  -- The exponent `n + 1` of the derivative kernel is the real number `n + 1`.
  have hcast : ((n : ℝ) : ℂ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  simpa only [hcast, pow_mul_cexp_neg_cube_div_three_add_mul_eq] using h

/-! ### Derivatives of `Hi` -/

/-- Every iterated derivative of `Hi` is a moment integral:
`Hi⁽ⁿ⁾(z) = π⁻¹ ∫₀^∞ tⁿ exp(−t³/3 + z t) dt`. -/
theorem _root_.Nat.iterate_deriv_scorerHi (n : ℕ) (z : ℂ) :
    deriv^[n] scorerHi z =
      (π : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n * cexp (-(t : ℂ) ^ 3 / 3 + z * t) := by
  -- The moment integrals form a tower of successive derivatives starting at `Hi`.
  have htower := iteratedDeriv_eq_of_derivative_tower
    (F := fun k w => (π : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ k * cexp (-(t : ℂ) ^ 3 / 3 + w * t))
    (fun k w => (Nat.hasDerivAt_integral_pow_mul_cexp_neg_cube_div_three_add_mul k w).const_mul
      ((π : ℂ)⁻¹)) n
  simp only [pow_zero, one_mul, ← Complex.scorerHi_def, iteratedDeriv_eq_iterate] at htower
  rw [htower]

/-- The derivative of `Hi` is `Hi′(z) = π⁻¹ ∫₀^∞ t exp(−t³/3 + z t) dt`. -/
theorem _root_.Complex.hasDerivAt_scorerHi (z : ℂ) :
    HasDerivAt scorerHi
      ((π : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), (t : ℂ) * cexp (-(t : ℂ) ^ 3 / 3 + z * t)) z := by
  simpa only [pow_zero, one_mul, zero_add, pow_one, ← Complex.scorerHi_def] using
    (Nat.hasDerivAt_integral_pow_mul_cexp_neg_cube_div_three_add_mul 0 z).const_mul ((π : ℂ)⁻¹)

/-- The Scorer function `Hi` is entire. -/
@[fun_prop]
theorem differentiable_scorerHi : Differentiable ℂ scorerHi :=
  fun z => (Complex.hasDerivAt_scorerHi z).differentiableAt

/-- `Gi` is entire. -/
@[fun_prop]
theorem differentiable_scorerGi : Differentiable ℂ scorerGi := by
  rw [funext Complex.scorerGi_def]
  fun_prop

/-- The derivative of `Gi = Bi − Hi` is `Gi′(z) = Bi′(z) − Hi′(z)`. -/
theorem deriv_scorerGi (z : ℂ) : deriv scorerGi z = deriv airyBi z - deriv scorerHi z := by
  rw [funext Complex.scorerGi_def]
  exact deriv_fun_sub (differentiable_airyBi z) (differentiable_scorerHi z)

/-- The derivative of the real restriction of `Hi` is
`Real.scorerHi′(x) = π⁻¹ ∫₀^∞ t exp(−t³/3 + x t) dt`. -/
theorem _root_.Real.hasDerivAt_scorerHi (x : ℝ) :
    HasDerivAt Real.scorerHi (π⁻¹ * ∫ t in Ioi (0 : ℝ), t * Real.exp (-t ^ 3 / 3 + x * t)) x := by
  have hval : (π : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), (t : ℂ) * cexp (-(t : ℂ) ^ 3 / 3 + x * t) =
      ((π⁻¹ * ∫ t in Ioi (0 : ℝ), t * Real.exp (-t ^ 3 / 3 + x * t) : ℝ) : ℂ) := by
    simpa only [pow_one, ofReal_mul, ofReal_inv] using
      congrArg ((π : ℂ)⁻¹ * ·) (integral_pow_mul_cexp_ofReal 1 x)
  rw [funext Real.scorerHi_def]
  simpa only [hval, ofReal_re] using (Complex.hasDerivAt_scorerHi x).real_of_complex

/-- The real restriction of `Hi` is differentiable. -/
@[fun_prop]
theorem _root_.Real.differentiable_scorerHi : Differentiable ℝ Real.scorerHi := fun x =>
  (Real.hasDerivAt_scorerHi x).differentiableAt

/-- The derivative of the real restriction `Real.scorerGi` at `x` is the real part of `Gi′(x)`. -/
theorem _root_.Real.hasDerivAt_scorerGi (x : ℝ) :
    HasDerivAt Real.scorerGi (deriv scorerGi (x : ℂ)).re x := by
  rw [funext Real.scorerGi_def]
  exact (differentiable_scorerGi (x : ℂ)).hasDerivAt.real_of_complex

/-- The real restriction of `Gi` is differentiable. -/
@[fun_prop]
theorem _root_.Real.differentiable_scorerGi : Differentiable ℝ Real.scorerGi := fun x =>
  (Real.hasDerivAt_scorerGi x).differentiableAt

/-- The kernel identity `∫₀^∞ (t² exp(−t³/3 + z t) − z exp(−t³/3 + z t)) dt = 1`, from
`(t² − z) exp(−t³/3 + z t) = −∂ₜ exp(−t³/3 + z t)`. -/
private theorem integral_sq_mul_cexp_sub_mul_cexp_neg_cube_div_three_add_mul (z : ℂ) :
    ∫ t in Ioi (0 : ℝ),
        ((t : ℂ) ^ 2 * cexp (-(t : ℂ) ^ 3 / 3 + z * t) - z * cexp (-(t : ℂ) ^ 3 / 3 + z * t)) =
      1 := by
  let g : ℝ → ℂ := fun t => -cexp (-(t : ℂ) ^ 3 / 3 + z * t)
  have hcont : Continuous g := by fun_prop
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g
      ((t : ℂ) ^ 2 * cexp (-(t : ℂ) ^ 3 / 3 + z * t) - z * cexp (-(t : ℂ) ^ 3 / 3 + z * t)) t := by
    intro t _
    have harg : HasDerivAt (fun s : ℝ => -(s : ℂ) ^ 3 / 3 + z * s) (-(t : ℂ) ^ 2 + z) t := by
      refine ((((hasDerivAt_pow 3 (t : ℂ)).neg.div_const 3).add
        ((hasDerivAt_id (t : ℂ)).const_mul z)).comp_ofReal).congr_deriv ?_
      push_cast
      ring
    exact harg.cexp.neg.congr_deriv (by ring)
  have hint := (Nat.integrableOn_pow_mul_cexp_neg_cube_div_three_add_mul 2 z).sub
    ((Complex.integrableOn_cexp_neg_cube_div_three_add_mul z).const_mul z)
  -- `g` is the negated kernel of `TauCeti.MeasureTheory.Integral.Exp.PowerDecay` with `q = 0`.
  have htend : Tendsto g atTop (𝓝 0) := by
    have h := (tendsto_cpow_mul_cexp_mul_sub_mul_rpow_atTop (q := 0) (p := 3) (b := 1 / 3)
      (by norm_num) (by norm_num) z).neg
    rw [neg_zero] at h
    refine h.congr fun t => ?_
    have hk := pow_mul_cexp_neg_cube_div_three_add_mul_eq 0 z t
    rw [pow_zero, one_mul, CharP.cast_eq_zero] at hk
    rw [← hk]
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt hderiv hint htend
  simpa [g] using hibp

/-- `Hi` solves the inhomogeneous Airy equation `Hi'' = z Hi + 1/π` (DLMF 9.12.1). -/
theorem scorerHi_ode (z : ℂ) : deriv^[2] scorerHi z = z * scorerHi z + (π : ℂ)⁻¹ := by
  have hk := integral_sq_mul_cexp_sub_mul_cexp_neg_cube_div_three_add_mul z
  rw [integral_sub (Nat.integrableOn_pow_mul_cexp_neg_cube_div_three_add_mul 2 z)
    ((Complex.integrableOn_cexp_neg_cube_div_three_add_mul z).const_mul z),
    integral_const_mul] at hk
  rw [Nat.iterate_deriv_scorerHi, Complex.scorerHi_def]
  linear_combination (π : ℂ)⁻¹ * hk

/-- For a cube root of unity `ν`, the rotated function `z ↦ ν Hi(ν z)` solves the inhomogeneous
Airy equation `w'' = z w + 1/π`; with `ν = e^{∓2πi/3}` this is DLMF 9.12.3 for `Hi`. -/
theorem scorerHi_rotation_ode {ν : ℂ} (hν : ν ^ 3 = 1) (z : ℂ) :
    deriv^[2] (fun w => ν * scorerHi (ν * w)) z = z * (ν * scorerHi (ν * z)) + (π : ℂ)⁻¹ :=
  airy_inhomogeneous_ode_rotation scorerHi_ode hν z

/-- `Gi` solves the inhomogeneous Airy equation `Gi'' = z Gi − 1/π` (DLMF 9.12.3). -/
theorem _root_.Complex.scorerGi_ode (z : ℂ) :
    deriv^[2] scorerGi z = z * scorerGi z - (π : ℂ)⁻¹ := by
  rw [funext Complex.scorerGi_def, ← iteratedDeriv_eq_iterate,
    iteratedDeriv_fun_sub differentiable_airyBi.contDiff.contDiffAt
    differentiable_scorerHi.contDiff.contDiffAt, iteratedDeriv_eq_iterate,
    iteratedDeriv_eq_iterate, airyBi_ode, scorerHi_ode]
  ring

/-! ### Values at the origin -/

/-- The iterated derivatives of `Hi` at the origin:
`Hi⁽ⁿ⁾(0) = 3^{(n − 2)/3} Γ((n + 1)/3) / π`. -/
theorem _root_.Nat.iterate_deriv_scorerHi_zero (n : ℕ) :
    deriv^[n] scorerHi 0 = (3 : ℂ) ^ (((n : ℂ) - 2) / 3) * Gamma (((n : ℂ) + 1) / 3) / π := by
  -- `(1/3)^(-(n + 1)/3) * (1/3) = 3^((n - 2)/3)`, as real numbers.
  have h3 : (1 / 3 : ℝ) ^ (-((n : ℝ) + 1) / 3) * (1 / 3) = (3 : ℝ) ^ (((n : ℝ) - 2) / 3) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
      ← Real.rpow_neg_one 3, ← Real.rpow_add (by norm_num)]
    ring_nf
  simp_rw [Nat.iterate_deriv_scorerHi, pow_mul_cexp_neg_cube_div_three_add_mul_eq, zero_mul,
    zero_sub]
  rw [integral_cpow_mul_cexp_neg_mul_rpow (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])
    (by norm_num), h3, ofReal_mul, ofReal_cpow (by norm_num), ← Gamma_ofReal]
  push_cast
  ring

/-- The value `Hi(0) = 3^{−2/3} Γ(1/3) / π`. -/
@[simp]
theorem scorerHi_zero : scorerHi 0 = (3 : ℂ) ^ (-2 / 3 : ℂ) * Gamma (1 / 3) / π := by
  simpa using Nat.iterate_deriv_scorerHi_zero 0

/-- The derivative of `Hi` at the origin: `Hi′(0) = 3^{−1/3} Γ(2/3)/π`. -/
@[simp]
theorem deriv_scorerHi_zero : deriv scorerHi 0 = (3 : ℂ) ^ (-1 / 3 : ℂ) * Gamma (2 / 3) / π := by
  rw [← Function.iterate_one deriv, Nat.iterate_deriv_scorerHi_zero]
  norm_num

/-- The Gamma-value identity behind `Hi(0) = ⅔ Bi(0)` and `Hi′(0) = ⅔ Bi′(0)`: for
`q = p − 1/2`, `3^q Γ(⅓) Γ(⅔) · 3 = 2π 3^p`, from `Γ(⅓) Γ(⅔) 3^{1/2} = 2π`. -/
private theorem three_cpow_mul_Gamma_one_third_mul_Gamma_two_thirds {p q : ℂ}
    (hq : q = p - 1 / 2) :
    (3 : ℂ) ^ q * Gamma (1 / 3) * Gamma (2 / 3) * 3 = 2 * π * (3 : ℂ) ^ p := by
  -- `3^q · 3 = 3^{q + 1} = 3^{p + 1/2} = 3^p · 3^{1/2}`.
  have e : (3 : ℂ) ^ q * 3 = (3 : ℂ) ^ p * (3 : ℂ) ^ (1 / 2 : ℂ) := by
    rw [← cpow_add _ _ (by norm_num),
      show (3 : ℂ) ^ q * 3 = (3 : ℂ) ^ q * (3 : ℂ) ^ (1 : ℂ) by rw [cpow_one],
      ← cpow_add _ _ (by norm_num), hq]
    congr 1
    ring
  linear_combination Gamma (1 / 3) * Gamma (2 / 3) * e +
    (3 : ℂ) ^ p * Gamma_one_third_mul_Gamma_two_thirds_mul_cpow_half

/-- `Hi(0) = ⅔ Bi(0)` (DLMF 9.12.6). -/
theorem scorerHi_zero_eq_two_div_three_mul_airyBi_zero : scorerHi 0 = 2 / 3 * airyBi 0 := by
  have h2 : Gamma (2 / 3 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have key :=
    three_cpow_mul_Gamma_one_third_mul_Gamma_two_thirds (p := -1 / 6) (q := -2 / 3) (by norm_num)
  rw [scorerHi_zero, airyBi_zero]
  generalize (3 : ℂ) ^ (-2 / 3 : ℂ) = a at key ⊢
  generalize (3 : ℂ) ^ (-1 / 6 : ℂ) = b at key ⊢
  field_simp
  linear_combination key

/-- `Hi′(0) = ⅔ Bi′(0)` (DLMF 9.12.7). -/
theorem deriv_scorerHi_zero_eq_two_div_three_mul_deriv_airyBi_zero :
    deriv scorerHi 0 = 2 / 3 * deriv airyBi 0 := by
  have h1 : Gamma (1 / 3 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have key :=
    three_cpow_mul_Gamma_one_third_mul_Gamma_two_thirds (p := 1 / 6) (q := -1 / 3) (by norm_num)
  rw [deriv_scorerHi_zero, deriv_airyBi_zero]
  generalize (3 : ℂ) ^ (-1 / 3 : ℂ) = a at key ⊢
  generalize (3 : ℂ) ^ (1 / 6 : ℂ) = b at key ⊢
  field_simp
  linear_combination key

/-- `Gi(0) = Hi(0)/2` (DLMF 9.12.6). -/
theorem scorerGi_zero_eq_scorerHi_zero_div_two : scorerGi 0 = scorerHi 0 / 2 := by
  rw [Complex.scorerGi_def, scorerHi_zero_eq_two_div_three_mul_airyBi_zero]
  ring

/-- `Gi(0) = Bi(0)/3` (DLMF 9.12.6). -/
theorem scorerGi_zero_eq_airyBi_zero_div_three : scorerGi 0 = airyBi 0 / 3 := by
  rw [Complex.scorerGi_def, scorerHi_zero_eq_two_div_three_mul_airyBi_zero]
  ring

/-- `Gi(0) = 1/(3^{7/6} Γ(2/3))` (DLMF 9.12.6). -/
@[simp]
theorem scorerGi_zero : scorerGi 0 = ((3 : ℂ) ^ (7 / 6 : ℂ) * Gamma (2 / 3))⁻¹ := by
  have e : (3 : ℂ) ^ (-1 / 6 : ℂ) / 3 = ((3 : ℂ) ^ (7 / 6 : ℂ))⁻¹ := by
    rw [← cpow_neg, div_eq_mul_inv, ← cpow_neg_one, ← cpow_add _ _ three_ne_zero]
    norm_num
  rw [scorerGi_zero_eq_airyBi_zero_div_three, airyBi_zero, mul_inv, ← e]
  ring

/-- `Gi′(0) = Hi′(0)/2` (DLMF 9.12.7). -/
theorem deriv_scorerGi_zero_eq_deriv_scorerHi_zero_div_two :
    deriv scorerGi 0 = deriv scorerHi 0 / 2 := by
  rw [deriv_scorerGi, deriv_scorerHi_zero_eq_two_div_three_mul_deriv_airyBi_zero]
  ring

/-- `Gi′(0) = Bi′(0)/3` (DLMF 9.12.7). -/
theorem deriv_scorerGi_zero_eq_deriv_airyBi_zero_div_three :
    deriv scorerGi 0 = deriv airyBi 0 / 3 := by
  rw [deriv_scorerGi, deriv_scorerHi_zero_eq_two_div_three_mul_deriv_airyBi_zero]
  ring

/-- `Gi′(0) = 1/(3^{5/6} Γ(1/3))` (DLMF 9.12.7). -/
@[simp]
theorem deriv_scorerGi_zero : deriv scorerGi 0 = ((3 : ℂ) ^ (5 / 6 : ℂ) * Gamma (1 / 3))⁻¹ := by
  have e : (3 : ℂ) ^ (1 / 6 : ℂ) / 3 = ((3 : ℂ) ^ (5 / 6 : ℂ))⁻¹ := by
    rw [← cpow_neg, div_eq_mul_inv, ← cpow_neg_one, ← cpow_add _ _ three_ne_zero]
    norm_num
  rw [deriv_scorerGi_zero_eq_deriv_airyBi_zero_div_three, deriv_airyBi_zero, mul_inv, ← e]
  ring

/-! ### Combinations of rotations of `Hi` -/

/-- The derivative of the rotation `w ↦ ν Hi(ν w)`. -/
private theorem hasDerivAt_mul_scorerHi_mul (ν z : ℂ) :
    HasDerivAt (fun w => ν * scorerHi (ν * w)) (ν ^ 2 * deriv scorerHi (ν * z)) z := by
  have h := ((differentiable_scorerHi (ν * z)).hasDerivAt.comp z
    ((hasDerivAt_id z).const_mul ν)).const_mul ν
  exact h.congr_deriv (by ring)

/-- A combination `∑ aᵢ νᵢ Hi(νᵢ z)` of rotations of `Hi` by cube roots of unity whose
coefficients sum to `0` solves Airy's equation. -/
private theorem scorerHi_rotations_ode {a₁ a₂ a₃ ν₁ ν₂ ν₃ : ℂ} (h₁ : ν₁ ^ 3 = 1)
    (h₂ : ν₂ ^ 3 = 1) (h₃ : ν₃ ^ 3 = 1) (ha : a₁ + a₂ + a₃ = 0) (z : ℂ) :
    deriv^[2] (fun w => a₁ * (ν₁ * scorerHi (ν₁ * w)) + a₂ * (ν₂ * scorerHi (ν₂ * w)) +
        a₃ * (ν₃ * scorerHi (ν₃ * w))) z =
      z * (a₁ * (ν₁ * scorerHi (ν₁ * z)) + a₂ * (ν₂ * scorerHi (ν₂ * z)) +
        a₃ * (ν₃ * scorerHi (ν₃ * z))) := by
  have hc : ∀ g : ℂ → ℂ, Differentiable ℂ g → ContDiffAt ℂ 2 g z :=
    fun g hg => hg.contDiff.contDiffAt
  rw [← iteratedDeriv_eq_iterate, iteratedDeriv_fun_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
    iteratedDeriv_fun_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
    iteratedDeriv_const_mul_field a₁, iteratedDeriv_const_mul_field a₂,
    iteratedDeriv_const_mul_field a₃,
    iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    scorerHi_rotation_ode h₁, scorerHi_rotation_ode h₂, scorerHi_rotation_ode h₃]
  linear_combination (π : ℂ)⁻¹ * ha

/-- An entire solution `w` of Airy's equation is the combination `∑ aᵢ νᵢ Hi(νᵢ z)` of rotations
of `Hi` by cube roots of unity, with coefficients summing to `0`, as soon as the two agree in
value and derivative at the origin. -/
private theorem eq_scorerHi_rotations {w : ℂ → ℂ} (hw : Differentiable ℂ w)
    (hode : ∀ z, deriv^[2] w z = z * w z) {a₁ a₂ a₃ ν₁ ν₂ ν₃ : ℂ} (h₁ : ν₁ ^ 3 = 1)
    (h₂ : ν₂ ^ 3 = 1) (h₃ : ν₃ ^ 3 = 1) (ha : a₁ + a₂ + a₃ = 0)
    (h0 : w 0 = (a₁ * ν₁ + a₂ * ν₂ + a₃ * ν₃) * scorerHi 0)
    (h1 : deriv w 0 = (a₁ * ν₁ ^ 2 + a₂ * ν₂ ^ 2 + a₃ * ν₃ ^ 2) * deriv scorerHi 0) (z : ℂ) :
    w z = a₁ * (ν₁ * scorerHi (ν₁ * z)) + a₂ * (ν₂ * scorerHi (ν₂ * z)) +
      a₃ * (ν₃ * scorerHi (ν₃ * z)) := by
  have hd := (((hasDerivAt_mul_scorerHi_mul ν₁ 0).const_mul a₁).fun_add
    ((hasDerivAt_mul_scorerHi_mul ν₂ 0).const_mul a₂)).fun_add
    ((hasDerivAt_mul_scorerHi_mul ν₃ 0).const_mul a₃)
  refine congrFun (eq_of_airy_ode hw (by fun_prop) hode
    (scorerHi_rotations_ode h₁ h₂ h₃ ha) (w := 0) ?_ ?_) z
  · rw [h0]
    simp only [mul_zero]
    ring
  · rw [h1, hd.deriv]
    simp only [mul_zero]
    ring

/-- `Ai(z) = (i/2) (e^{−πi/3} Hi(z e^{2πi/3}) − e^{πi/3} Hi(z e^{−2πi/3}))`, the difference of
the two cases of DLMF 9.12.13. -/
private theorem airyAi_eq_scorerHi_rotations (z : ℂ) :
    airyAi z = I / 2 * (cexp (-(π * I / 3)) * scorerHi (z * cexp (2 * π * I / 3)) -
      cexp (π * I / 3) * scorerHi (z * cexp (-(2 * π * I / 3)))) := by
  have h3 := sq_ofReal_sqrt_three
  have h := eq_scorerHi_rotations differentiable_airyAi airyAi_ode (a₁ := 0) (ν₁ := 1)
    (a₂ := -I / 2) (ν₂ := cexp (2 * π * I / 3)) (a₃ := I / 2) (ν₃ := cexp (-(2 * π * I / 3)))
    (one_pow 3) exp_two_pi_mul_I_div_three_pow_three exp_neg_two_pi_mul_I_div_three_pow_three
    (by ring) ?_ ?_ z
  · rw [h, ← neg_exp_two_pi_mul_I_div_three, ← neg_exp_neg_two_pi_mul_I_div_three,
      mul_comm z (cexp (2 * π * I / 3)), mul_comm z (cexp (-(2 * π * I / 3)))]
    ring
  · rw [scorerHi_zero_eq_two_div_three_mul_airyBi_zero, airyBi_zero_eq_cpow_mul_airyAi_zero,
      ofNat_cpow_one_half, exp_two_pi_mul_I_div_three, exp_neg_two_pi_mul_I_div_three]
    grind [I_sq]
  · rw [deriv_scorerHi_zero_eq_two_div_three_mul_deriv_airyBi_zero,
      deriv_airyBi_zero_eq_neg_cpow_mul_deriv_airyAi_zero, ofNat_cpow_one_half,
      exp_two_pi_mul_I_div_three, exp_neg_two_pi_mul_I_div_three]
    grind [I_sq]

/-- `Bi(z) = Hi(z) + ½ e^{−πi/3} Hi(z e^{2πi/3}) + ½ e^{πi/3} Hi(z e^{−2πi/3})`, which is
DLMF 9.12.12 through `Gi = Bi − Hi`. -/
private theorem airyBi_eq_scorerHi_add_rotations (z : ℂ) :
    airyBi z = scorerHi z + 1 / 2 * cexp (-(π * I / 3)) * scorerHi (z * cexp (2 * π * I / 3)) +
      1 / 2 * cexp (π * I / 3) * scorerHi (z * cexp (-(2 * π * I / 3))) := by
  have h3 := sq_ofReal_sqrt_three
  have h := eq_scorerHi_rotations differentiable_airyBi airyBi_ode (a₁ := 1) (ν₁ := 1)
    (a₂ := -1 / 2) (ν₂ := cexp (2 * π * I / 3)) (a₃ := -1 / 2)
    (ν₃ := cexp (-(2 * π * I / 3))) (one_pow 3) exp_two_pi_mul_I_div_three_pow_three
    exp_neg_two_pi_mul_I_div_three_pow_three (by ring) ?_ ?_ z
  · rw [h, ← neg_exp_two_pi_mul_I_div_three, ← neg_exp_neg_two_pi_mul_I_div_three,
      mul_comm z (cexp (2 * π * I / 3)), mul_comm z (cexp (-(2 * π * I / 3)))]
    simp only [one_mul]
    ring
  · rw [scorerHi_zero_eq_two_div_three_mul_airyBi_zero, exp_two_pi_mul_I_div_three,
      exp_neg_two_pi_mul_I_div_three]
    ring
  · rw [deriv_scorerHi_zero_eq_two_div_three_mul_deriv_airyBi_zero, exp_two_pi_mul_I_div_three,
      exp_neg_two_pi_mul_I_div_three]
    grind [I_sq]

/-! ### Connection formulas -/

/-- **Connection formula** `Gi(z) = ½ e^{πi/3} Hi(z e^{−2πi/3}) + ½ e^{−πi/3} Hi(z e^{2πi/3})`
(DLMF 9.12.12). -/
theorem scorerGi_eq_scorerHi_rotations (z : ℂ) :
    scorerGi z = 1 / 2 * cexp (π * I / 3) * scorerHi (z * cexp (-(2 * π * I / 3))) +
      1 / 2 * cexp (-(π * I / 3)) * scorerHi (z * cexp (2 * π * I / 3)) := by
  rw [Complex.scorerGi_def, airyBi_eq_scorerHi_add_rotations]
  ring

/-- **The derivative of the connection formula** DLMF 9.12.12:
`Gi′(z) = ½ e^{πi/3} e^{−2πi/3} Hi′(z e^{−2πi/3}) + ½ e^{−πi/3} e^{2πi/3} Hi′(z e^{2πi/3})`. -/
theorem deriv_scorerGi_eq_deriv_scorerHi_rotations (z : ℂ) :
    deriv scorerGi z =
      1 / 2 * cexp (π * I / 3) * cexp (-(2 * π * I / 3)) *
          deriv scorerHi (z * cexp (-(2 * π * I / 3))) +
        1 / 2 * cexp (-(π * I / 3)) * cexp (2 * π * I / 3) *
          deriv scorerHi (z * cexp (2 * π * I / 3)) := by
  have hrot (c : ℂ) : HasDerivAt (fun w => scorerHi (w * c)) (deriv scorerHi (z * c) * c) z :=
    (differentiable_scorerHi (z * c)).hasDerivAt.comp (h₂ := scorerHi) z (hasDerivAt_mul_const c)
  rw [funext scorerGi_eq_scorerHi_rotations]
  exact (((hrot _).const_mul _).add ((hrot _).const_mul _)).deriv.trans (by ring)

/-- **Connection formula** `Gi(z) = e^{−πi/3} Hi(z e^{2πi/3}) + i Ai(z)` (DLMF 9.12.13,
`ε = 1`). -/
theorem scorerGi_eq_scorerHi_mul_exp_two_pi_mul_I_div_three_add_I_mul_airyAi (z : ℂ) :
    scorerGi z = cexp (-(π * I / 3)) * scorerHi (z * cexp (2 * π * I / 3)) + I * airyAi z := by
  rw [scorerGi_eq_scorerHi_rotations, airyAi_eq_scorerHi_rotations]
  grind [I_sq]

/-- **Connection formula** `Gi(z) = e^{πi/3} Hi(z e^{−2πi/3}) − i Ai(z)` (DLMF 9.12.13,
`ε = −1`). -/
theorem scorerGi_eq_scorerHi_mul_exp_neg_two_pi_mul_I_div_three_sub_I_mul_airyAi (z : ℂ) :
    scorerGi z = cexp (π * I / 3) * scorerHi (z * cexp (-(2 * π * I / 3))) - I * airyAi z := by
  rw [scorerGi_eq_scorerHi_rotations, airyAi_eq_scorerHi_rotations]
  grind [I_sq]

/-- **Connection formula** `Hi(z) = e^{2πi/3} Hi(z e^{2πi/3}) + 2 e^{−πi/6} Ai(z e^{−2πi/3})`
(DLMF 9.12.14, `ε = 1`). -/
theorem scorerHi_eq_scorerHi_mul_exp_two_pi_mul_I_div_three_add_airyAi_rotation (z : ℂ) :
    scorerHi z = cexp (2 * π * I / 3) * scorerHi (z * cexp (2 * π * I / 3)) +
      2 * cexp (-(π * I / 6)) * airyAi (z * cexp (-(2 * π * I / 3))) := by
  have h3 := sq_ofReal_sqrt_three
  -- Rotating `z e^{−2πi/3}` once more by `e^{±2πi/3}` gives `z` and `z e^{2πi/3}`.
  have h₁ : z * cexp (-(2 * π * I / 3)) * cexp (2 * π * I / 3) = z := by
    rw [mul_assoc, mul_comm (cexp (-(2 * π * I / 3))),
      exp_two_pi_mul_I_div_three_mul_exp_neg_two_pi_mul_I_div_three, mul_one]
  have h₂ :
      z * cexp (-(2 * π * I / 3)) * cexp (-(2 * π * I / 3)) = z * cexp (2 * π * I / 3) := by
    rw [mul_assoc, ← sq, exp_neg_two_pi_mul_I_div_three_sq]
  rw [airyAi_eq_scorerHi_rotations, h₁, h₂]
  generalize scorerHi z = A
  generalize scorerHi (z * cexp (2 * π * I / 3)) = B
  rw [exp_two_pi_mul_I_div_three, exp_neg_pi_mul_I_div_six, exp_neg_pi_mul_I_div_three,
    exp_pi_mul_I_div_three]
  grind [I_sq]

/-- **Connection formula** `Hi(z) = e^{−2πi/3} Hi(z e^{−2πi/3}) + 2 e^{πi/6} Ai(z e^{2πi/3})`
(DLMF 9.12.14, `ε = −1`). -/
theorem scorerHi_eq_scorerHi_mul_exp_neg_two_pi_mul_I_div_three_add_airyAi_rotation (z : ℂ) :
    scorerHi z = cexp (-(2 * π * I / 3)) * scorerHi (z * cexp (-(2 * π * I / 3))) +
      2 * cexp (π * I / 6) * airyAi (z * cexp (2 * π * I / 3)) := by
  have h3 := sq_ofReal_sqrt_three
  -- Rotating `z e^{2πi/3}` once more by `e^{±2πi/3}` gives `z e^{−2πi/3}` and `z`.
  have h₁ : z * cexp (2 * π * I / 3) * cexp (2 * π * I / 3) = z * cexp (-(2 * π * I / 3)) := by
    rw [mul_assoc, ← sq, exp_two_pi_mul_I_div_three_sq]
  have h₂ : z * cexp (2 * π * I / 3) * cexp (-(2 * π * I / 3)) = z := by
    rw [mul_assoc, exp_two_pi_mul_I_div_three_mul_exp_neg_two_pi_mul_I_div_three, mul_one]
  rw [airyAi_eq_scorerHi_rotations, h₁, h₂]
  generalize scorerHi z = A
  generalize scorerHi (z * cexp (-(2 * π * I / 3))) = B
  rw [exp_neg_two_pi_mul_I_div_three, exp_pi_mul_I_div_six, exp_neg_pi_mul_I_div_three,
    exp_pi_mul_I_div_three]
  grind [I_sq]

/-! ### An absolutely convergent integral for `Gi` -/

/-- The negative of the integrand of DLMF 9.12.21 is the combination of the integrands of `Hi` at
the two rotations of DLMF 9.12.12:
`−exp(−t³/3 − z t/2) cos(√3 z t/2 + 2π/3)
  = ½ e^{πi/3} exp(−t³/3 + z e^{−2πi/3} t) + ½ e^{−πi/3} exp(−t³/3 + z e^{2πi/3} t)`. -/
private theorem neg_cexp_mul_cos_eq (z : ℂ) (t : ℝ) :
    -(cexp (-(t : ℂ) ^ 3 / 3 - z * t / 2) * cos (√3 * z * t / 2 + 2 * π / 3)) =
      1 / 2 * cexp (π * I / 3) * cexp (-(t : ℂ) ^ 3 / 3 + z * cexp (-(2 * π * I / 3)) * t) +
        1 / 2 * cexp (-(π * I / 3)) * cexp (-(t : ℂ) ^ 3 / 3 + z * cexp (2 * π * I / 3) * t) := by
  rw [mul_right_comm z _ (t : ℂ), mul_right_comm z _ (t : ℂ),
    half_exp_mul_exp_add_add_half_exp_mul_exp_add, mul_assoc _ z]

/-- The integrand `t ↦ exp(−t³/3 − z t/2) cos(√3 z t/2 + 2π/3)` of DLMF 9.12.21 is integrable on
`(0, ∞)` for every complex `z`. -/
theorem _root_.Complex.integrableOn_cexp_neg_cube_div_three_sub_mul_cos (z : ℂ) :
    IntegrableOn (fun t : ℝ => cexp (-(t : ℂ) ^ 3 / 3 - z * t / 2) *
      cos (√3 * z * t / 2 + 2 * π / 3)) (Ioi 0) := by
  refine (integrableOn_cexp_neg_cube_div_three_add_mul_mul_cos (-z / 2) (√3 * z / 2)
    (2 * π / 3)).congr_fun (fun t _ => ?_) measurableSet_Ioi
  ring_nf

/-- **An absolutely convergent integral for `Gi`** (DLMF 9.12.21):
`Gi(z) = −π⁻¹ ∫₀^∞ exp(−t³/3 − z t/2) cos(√3 z t/2 + 2π/3) dt` for every complex `z`. -/
theorem scorerGi_eq_integral_cexp_mul_cos (z : ℂ) :
    scorerGi z = -(π : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ),
      cexp (-(t : ℂ) ^ 3 / 3 - z * t / 2) * cos (√3 * z * t / 2 + 2 * π / 3) := by
  -- Substitute the integrand pointwise, then split the integral by linearity.
  have h : ∫ t in Ioi (0 : ℝ),
      -(cexp (-(t : ℂ) ^ 3 / 3 - z * t / 2) * cos (√3 * z * t / 2 + 2 * π / 3)) =
      1 / 2 * cexp (π * I / 3) *
          (∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 3 / 3 + z * cexp (-(2 * π * I / 3)) * t)) +
        1 / 2 * cexp (-(π * I / 3)) *
          ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 3 / 3 + z * cexp (2 * π * I / 3) * t) :=
    calc _ = ∫ t in Ioi (0 : ℝ),
          (1 / 2 * cexp (π * I / 3) * cexp (-(t : ℂ) ^ 3 / 3 + z * cexp (-(2 * π * I / 3)) * t) +
            1 / 2 * cexp (-(π * I / 3)) * cexp (-(t : ℂ) ^ 3 / 3 + z * cexp (2 * π * I / 3) * t)) :=
          setIntegral_congr_fun measurableSet_Ioi fun t _ => neg_cexp_mul_cos_eq z t
      _ = _ := by
          rw [integral_add ((integrableOn_cexp_neg_cube_div_three_add_mul _).const_mul _)
            ((integrableOn_cexp_neg_cube_div_three_add_mul _).const_mul _), integral_const_mul,
            integral_const_mul]
  rw [scorerGi_eq_scorerHi_rotations, Complex.scorerHi_def, Complex.scorerHi_def, neg_mul,
    ← mul_neg, ← integral_neg, h]
  ring

end TauCeti

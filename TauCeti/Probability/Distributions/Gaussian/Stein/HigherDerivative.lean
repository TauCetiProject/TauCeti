/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Probability.Distributions.Gaussian.Stein.Solution
import TauCeti.Analysis.Calculus.Taylor.Lagrange
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Higher derivatives of the Stein solution

Let `γ = gaussianReal 0 1` and `φ = gaussianPDFReal 0 1`, and let `f_h` be the
solution `TauCeti.Probability.steinSolution h` of the Stein equation
`f′(w) - w f(w) = h(w) - ∫ h dγ`. This file proves Daly's bound on the higher derivatives of
`f_h` for smooth test functions: if `h, h′, …, h^(k)` are differentiable and `h^(k+1)` takes
values in `[a, b]`, then `f_h^(k+2)(w)` lies in `[h^(k+1)(w) - b, h^(k+1)(w) - a]`, so
`|f_h^(k+2)| ≤ b - a`. These are the bounds on the Stein solution that Taylor expansions of
higher order in Stein's method use.

Differentiating the Stein equation gives `f_h^(n+2) = w f_h^(n+1) + (n + 1) f_h^(n) + h^(n+1)`,
a three-term recursion. Fix `x`. The truncated moments `p_n(x) = ∫_{t > x} (t - x)ⁿ dγ` and
`q_n(x) = ∫_{t ≤ x} (x - t)ⁿ dγ` satisfy, by Gaussian integration by parts,
`q_{n+2} = x q_{n+1} + (n + 1) q_n` and `p_{n+2} = -x p_{n+1} + (n + 1) p_n`, so `q_n` and
`(-1)ⁿ p_n` solve the homogeneous form of the recursion, with Casoratian
`q_n p_{n+1} + q_{n+1} p_n = n! φ(x)`. Let `R_m` and `L_m` be the integrals over `t > x` and
`t ≤ x` of the remainder `h(t) - ∑_{i ≤ m} h^(i)(x) (t - x)ⁱ / i!` of the Taylor expansion of
`h` about `x`. Then `φ(x) f_h^(m)(x) = -R_m q_m + (-1)ᵐ L_m p_m` and the same with `m + 1` in
place of the moment index, by induction on `m` from the two-sided representations of `f_h` and
`f_h′`. At `m = k` the recursion gives

  `φ(x) (f_h^(k+2)(x) - h^(k+1)(x)) = -(R_k q_{k+2} + (-1)^(k+1) L_k p_{k+2})`,

and the Lagrange form of the Taylor remainder places `R_k` and `(-1)^(k+1) L_k` between `a` and
`b` times `p_{k+1} / (k+1)!` and `q_{k+1} / (k+1)!`. The Casoratian makes the two weights sum to
`φ(x)`. As in Daly's proof (his Lemmas 2.1 and 2.2), `f_h^(k+2)(x) - h^(k+1)(x)` is thus minus an
average of values of `h^(k+1)` against nonnegative weights of total mass one; here the weights
enter through the Taylor remainders.

## Main results

* `TauCeti.Probability.hasDerivAt_iteratedDeriv_succ_steinSolution`: if `h, …, h^(n)` are
  differentiable, then `f_h^(n+1)` has derivative
  `w f_h^(n+1)(w) + (n + 1) f_h^(n)(w) + h^(n+1)(w)`.
* `TauCeti.Probability.iteratedDeriv_steinSolution_mem_Icc`: if moreover `h^(k+1)` takes values in
  `[a, b]`, then `h^(k+1)(w) - b ≤ f_h^(k+2)(w) ≤ h^(k+1)(w) - a`.
* `TauCeti.Probability.abs_iteratedDeriv_steinSolution_le`: under the same hypotheses,
  `|f_h^(k+2)(w)| ≤ b - a`.

## References

* F. Daly, *Upper bounds for Stein-type operators*, Electronic Journal of Probability 13 (2008),
  566–587, Theorem 1.1 and Lemmas 2.1 and 2.2.
* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293, Lemma 2.5.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Polynomial
open scoped Nat

namespace TauCeti.Probability

/-! ### Truncated moments of the standard normal law -/

/-- The upper truncated moment `p_n(x) = ∫_{t > x} (t - x)ⁿ dγ`. -/
private noncomputable def upperMoment (n : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Ioi x, (t - x) ^ n ∂gaussianReal 0 1

/-- The lower truncated moment `q_n(x) = ∫_{t ≤ x} (x - t)ⁿ dγ`. -/
private noncomputable def lowerMoment (n : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Iic x, (x - t) ^ n ∂gaussianReal 0 1

private theorem integrable_sub_pow_mul_pow (x : ℝ) (n m : ℕ) :
    Integrable (fun t : ℝ => (t - x) ^ n * t ^ m) (gaussianReal 0 1) := by
  have h := memLp_one_iff_integrable.1
    (TauCeti.memLp_eval_gaussianReal 0 1 ((X - C x) ^ n * X ^ m) ENNReal.one_ne_top)
  simp_rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h
  exact h

private theorem integrable_sub_pow_mul_pow' (x : ℝ) (n m : ℕ) :
    Integrable (fun t : ℝ => (x - t) ^ n * t ^ m) (gaussianReal 0 1) := by
  have h := memLp_one_iff_integrable.1
    (TauCeti.memLp_eval_gaussianReal 0 1 ((C x - X) ^ n * X ^ m) ENNReal.one_ne_top)
  simp_rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h
  exact h

/-- A polynomial times the standard Gaussian density is Lebesgue integrable. -/
private theorem integrable_gaussianPDFReal_mul {g : ℝ → ℝ} (hg : Integrable g (gaussianReal 0 1)) :
    Integrable fun t => gaussianPDFReal 0 1 t * g t := by
  simpa [smul_eq_mul] using
    (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero).1 hg

/-- A set integral against `γ` as a set integral against the density. -/
private theorem setIntegral_gaussianReal_eq {s : Set ℝ} (hs : MeasurableSet s) (g : ℝ → ℝ) :
    ∫ t in s, g t ∂gaussianReal 0 1 = ∫ t in s, gaussianPDFReal 0 1 t * g t := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    setIntegral_withDensity_eq_setIntegral_toReal_smul
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top) g hs]
  simp only [toReal_gaussianPDF, smul_eq_mul]

/-- Gaussian integration by parts on `(x, ∞)`:
`∫_{t > x} (t - x)ⁿ t dγ = n ∫_{t > x} (t - x)ⁿ⁻¹ dγ + 0ⁿ φ(x)`. -/
private theorem setIntegral_Ioi_sub_pow_mul_id (x : ℝ) (n : ℕ) :
    ∫ t in Ioi x, (t - x) ^ n * t ∂gaussianReal 0 1 =
      n * upperMoment (n - 1) x + 0 ^ n * gaussianPDFReal 0 1 x := by
  have hA := integrable_gaussianPDFReal_mul (integrable_sub_pow_mul_pow x n 1)
  have hB := integrable_gaussianPDFReal_mul (integrable_sub_pow_mul_pow x (n - 1) 0)
  -- `t ↦ -(t - x)ⁿ φ(t)` is an antiderivative of `(t - x)ⁿ t φ(t) - n (t - x)ⁿ⁻¹ φ(t)`.
  have hderiv (t : ℝ) : HasDerivAt (fun t => -((t - x) ^ n * gaussianPDFReal 0 1 t))
      (gaussianPDFReal 0 1 t * ((t - x) ^ n * t ^ 1) -
        n * (gaussianPDFReal 0 1 t * ((t - x) ^ (n - 1) * t ^ 0))) t := by
    have hp : HasDerivAt (fun t => (t - x) ^ n) (n * (t - x) ^ (n - 1)) t := by
      simpa using ((hasDerivAt_id' t).sub_const x).fun_pow n
    convert (hp.mul (hasDerivAt_gaussianPDFReal 0 1 t)).neg using 1
    simp only [NNReal.coe_one, div_one, sub_zero, pow_one, pow_zero, mul_one]
    ring
  have hFint : Integrable fun t => -((t - x) ^ n * gaussianPDFReal 0 1 t) := by
    refine (integrable_gaussianPDFReal_mul (integrable_sub_pow_mul_pow x n 0)).neg.congr
      (ae_of_all _ fun t => ?_)
    simp only [Pi.neg_apply, pow_zero, mul_one]
    ring
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto (hderiv x).continuousAt.continuousWithinAt
    (fun t _ => hderiv t) (hA.sub (hB.const_mul _)).integrableOn
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := x) (fun t _ => hderiv t)
      (hA.sub (hB.const_mul _)).integrableOn hFint.integrableOn)
  rw [integral_sub hA.integrableOn (hB.const_mul _).integrableOn, integral_const_mul] at hI
  simp only [sub_self, pow_one, pow_zero, mul_one, zero_sub, neg_neg] at hI
  rw [upperMoment, setIntegral_gaussianReal_eq measurableSet_Ioi,
    setIntegral_gaussianReal_eq measurableSet_Ioi]
  linarith

/-- Gaussian integration by parts on `(-∞, x]`:
`∫_{t ≤ x} (x - t)ⁿ t dγ = -n ∫_{t ≤ x} (x - t)ⁿ⁻¹ dγ - 0ⁿ φ(x)`. -/
private theorem setIntegral_Iic_sub_pow_mul_id (x : ℝ) (n : ℕ) :
    ∫ t in Iic x, (x - t) ^ n * t ∂gaussianReal 0 1 =
      -(n * lowerMoment (n - 1) x + 0 ^ n * gaussianPDFReal 0 1 x) := by
  have hA := integrable_gaussianPDFReal_mul (integrable_sub_pow_mul_pow' x n 1)
  have hB := integrable_gaussianPDFReal_mul (integrable_sub_pow_mul_pow' x (n - 1) 0)
  -- `t ↦ (x - t)ⁿ φ(t)` is an antiderivative of `-(x - t)ⁿ t φ(t) - n (x - t)ⁿ⁻¹ φ(t)`.
  have hderiv (t : ℝ) : HasDerivAt (fun t => (x - t) ^ n * gaussianPDFReal 0 1 t)
      (-(gaussianPDFReal 0 1 t * ((x - t) ^ n * t ^ 1)) -
        n * (gaussianPDFReal 0 1 t * ((x - t) ^ (n - 1) * t ^ 0))) t := by
    have hp : HasDerivAt (fun t => (x - t) ^ n) (-(n * (x - t) ^ (n - 1))) t := by
      simpa using ((hasDerivAt_id' t).const_sub x).fun_pow n
    convert hp.mul (hasDerivAt_gaussianPDFReal 0 1 t) using 1
    simp only [NNReal.coe_one, div_one, sub_zero, pow_one, pow_zero, mul_one]
    ring
  have hGint : Integrable fun t => (x - t) ^ n * gaussianPDFReal 0 1 t := by
    refine (integrable_gaussianPDFReal_mul (integrable_sub_pow_mul_pow' x n 0)).congr
      (ae_of_all _ fun t => ?_)
    simp only [pow_zero, mul_one]
    ring
  have hI := integral_Iic_of_hasDerivAt_of_tendsto' (a := x) (fun t _ => hderiv t)
    (hA.neg.sub (hB.const_mul _)).integrableOn
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := x) (fun t _ => hderiv t)
      (hA.neg.sub (hB.const_mul _)).integrableOn hGint.integrableOn)
  have hA' : Integrable fun t => -(gaussianPDFReal 0 1 t * ((x - t) ^ n * t ^ 1)) := hA.neg
  rw [integral_sub hA'.integrableOn (hB.const_mul _).integrableOn, integral_neg,
    integral_const_mul] at hI
  simp only [sub_self, pow_one, pow_zero, mul_one, sub_zero] at hI
  rw [lowerMoment, setIntegral_gaussianReal_eq measurableSet_Iic,
    setIntegral_gaussianReal_eq measurableSet_Iic]
  linarith

private theorem upperMoment_zero (x : ℝ) : upperMoment 0 x = 1 - cdf (gaussianReal 0 1) x := by
  simp [upperMoment, Measure.measureReal_Ioi_eq_one_sub_cdf]

private theorem lowerMoment_zero (x : ℝ) : lowerMoment 0 x = cdf (gaussianReal 0 1) x := by
  simp [lowerMoment, cdf_eq_real]

private theorem upperMoment_one (x : ℝ) :
    upperMoment 1 x = gaussianPDFReal 0 1 x - x * (1 - cdf (gaussianReal 0 1) x) := by
  have h := setIntegral_Ioi_sub_pow_mul_id x 0
  simp only [pow_zero, one_mul, CharP.cast_eq_zero, zero_mul, zero_add] at h
  have hi : Integrable (fun t : ℝ => t) (gaussianReal 0 1) := by
    simpa using integrable_sub_pow_mul_pow x 0 1
  simp only [upperMoment, pow_one]
  rw [integral_sub hi.integrableOn (integrable_const x).integrableOn, h,
    setIntegral_const, smul_eq_mul, Measure.measureReal_Ioi_eq_one_sub_cdf]
  ring

private theorem lowerMoment_one (x : ℝ) :
    lowerMoment 1 x = x * cdf (gaussianReal 0 1) x + gaussianPDFReal 0 1 x := by
  have h := setIntegral_Iic_sub_pow_mul_id x 0
  simp only [pow_zero, one_mul, CharP.cast_eq_zero, zero_mul, zero_add] at h
  have hi : Integrable (fun t : ℝ => t) (gaussianReal 0 1) := by
    simpa using integrable_sub_pow_mul_pow x 0 1
  simp only [lowerMoment, pow_one]
  rw [integral_sub (integrable_const x).integrableOn hi.integrableOn, h,
    setIntegral_const, smul_eq_mul, ← cdf_eq_real]
  ring

/-- The upper truncated moments satisfy `p_{n+2} = -x p_{n+1} + (n + 1) p_n`. -/
private theorem upperMoment_add_two (n : ℕ) (x : ℝ) :
    upperMoment (n + 2) x = -x * upperMoment (n + 1) x + (n + 1) * upperMoment n x := by
  have h := setIntegral_Ioi_sub_pow_mul_id x (n + 1)
  simp only [add_tsub_cancel_right, ne_eq, Nat.add_one_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, add_zero, Nat.cast_add, Nat.cast_one] at h
  have hsplit : ∫ t in Ioi x, (t - x) ^ (n + 2) ∂gaussianReal 0 1 =
      ∫ t in Ioi x, ((t - x) ^ (n + 1) * t - x * (t - x) ^ (n + 1)) ∂gaussianReal 0 1 :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
  have h₁ : Integrable (fun t : ℝ => (t - x) ^ (n + 1) * t) (gaussianReal 0 1) := by
    simpa using integrable_sub_pow_mul_pow x (n + 1) 1
  have h₀ : Integrable (fun t : ℝ => x * (t - x) ^ (n + 1)) (gaussianReal 0 1) := by
    simpa using (integrable_sub_pow_mul_pow x (n + 1) 0).const_mul x
  have e : ∫ t in Ioi x, (t - x) ^ (n + 1) ∂gaussianReal 0 1 = upperMoment (n + 1) x := rfl
  rw [upperMoment, hsplit, integral_sub h₁.integrableOn h₀.integrableOn, integral_const_mul, h, e]
  ring

/-- The lower truncated moments satisfy `q_{n+2} = x q_{n+1} + (n + 1) q_n`. -/
private theorem lowerMoment_add_two (n : ℕ) (x : ℝ) :
    lowerMoment (n + 2) x = x * lowerMoment (n + 1) x + (n + 1) * lowerMoment n x := by
  have h := setIntegral_Iic_sub_pow_mul_id x (n + 1)
  simp only [add_tsub_cancel_right, ne_eq, Nat.add_one_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, add_zero, Nat.cast_add, Nat.cast_one] at h
  have hsplit : ∫ t in Iic x, (x - t) ^ (n + 2) ∂gaussianReal 0 1 =
      ∫ t in Iic x, (x * (x - t) ^ (n + 1) - (x - t) ^ (n + 1) * t) ∂gaussianReal 0 1 :=
    setIntegral_congr_fun measurableSet_Iic fun t _ => by ring
  have h₁ : Integrable (fun t : ℝ => (x - t) ^ (n + 1) * t) (gaussianReal 0 1) := by
    simpa using integrable_sub_pow_mul_pow' x (n + 1) 1
  have h₀ : Integrable (fun t : ℝ => x * (x - t) ^ (n + 1)) (gaussianReal 0 1) := by
    simpa using (integrable_sub_pow_mul_pow' x (n + 1) 0).const_mul x
  have e : ∫ t in Iic x, (x - t) ^ (n + 1) ∂gaussianReal 0 1 = lowerMoment (n + 1) x := rfl
  rw [lowerMoment, hsplit, integral_sub h₀.integrableOn h₁.integrableOn, integral_const_mul, h, e]
  ring

/-- The Casoratian of the two solutions `q_n` and `(-1)ⁿ p_n` of the recursion:
`q_n p_{n+1} + q_{n+1} p_n = n! φ(x)`. -/
private theorem lowerMoment_mul_upperMoment_add (n : ℕ) (x : ℝ) :
    lowerMoment n x * upperMoment (n + 1) x + lowerMoment (n + 1) x * upperMoment n x =
      n ! * gaussianPDFReal 0 1 x := by
  induction n with
  | zero =>
    rw [upperMoment_zero, lowerMoment_zero, upperMoment_one, lowerMoment_one]
    simp only [Nat.factorial_zero, Nat.cast_one]
    ring
  | succ n ih =>
    rw [upperMoment_add_two, lowerMoment_add_two, Nat.factorial_succ, Nat.cast_mul, mul_assoc,
      ← ih]
    push_cast
    ring

private theorem upperMoment_nonneg (n : ℕ) (x : ℝ) : 0 ≤ upperMoment n x :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht => pow_nonneg (sub_nonneg.2 (le_of_lt ht)) n

private theorem lowerMoment_nonneg (n : ℕ) (x : ℝ) : 0 ≤ lowerMoment n x :=
  setIntegral_nonneg measurableSet_Iic fun _ ht => pow_nonneg (sub_nonneg.2 ht) n

private theorem setIntegral_Iic_sub_pow (n : ℕ) (x : ℝ) :
    ∫ t in Iic x, (t - x) ^ n ∂gaussianReal 0 1 = (-1) ^ n * lowerMoment n x := by
  rw [lowerMoment, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Iic fun t _ => ?_
  rw [← neg_sub x t, neg_pow]

/-! ### Taylor remainders of the test function -/

/-- The remainder `h(t) - ∑_{i ≤ m} h^(i)(x) (t - x)ⁱ / i!` of the Taylor expansion of `h` of
order `m` about `x`. -/
private noncomputable def taylorRemainder (h : ℝ → ℝ) (m : ℕ) (x t : ℝ) : ℝ :=
  h t - taylorWithinEval h m univ x t

private theorem taylorRemainder_zero (h : ℝ → ℝ) (x t : ℝ) :
    taylorRemainder h 0 x t = h t - h x := by
  rw [taylorRemainder, taylor_within_zero_eval]

private theorem taylorRemainder_succ (h : ℝ → ℝ) (m : ℕ) (x t : ℝ) :
    taylorRemainder h (m + 1) x t =
      taylorRemainder h m x t - iteratedDeriv (m + 1) h x * (t - x) ^ (m + 1) / (m + 1)! := by
  rw [taylorRemainder, taylorRemainder, taylorWithinEval_succ, iteratedDerivWithin_univ,
    smul_eq_mul, Nat.factorial_succ]
  push_cast
  ring

/-- The Taylor polynomial is integrable against the standard normal law. -/
private theorem integrable_taylorWithinEval (h : ℝ → ℝ) (m : ℕ) (x : ℝ) :
    Integrable (fun t => taylorWithinEval h m univ x t) (gaussianReal 0 1) := by
  simp_rw [taylor_within_apply, smul_eq_mul]
  refine integrable_finsetSum _ fun i _ => ?_
  refine ((integrable_sub_pow_mul_pow x i 0).const_mul
    ((i ! : ℝ)⁻¹ * iteratedDerivWithin i h univ x)).congr (ae_of_all _ fun t => ?_)
  simp only [pow_zero, mul_one]
  ring

private theorem integrable_taylorRemainder {h : ℝ → ℝ} (hh : Integrable h (gaussianReal 0 1))
    (m : ℕ) (x : ℝ) : Integrable (taylorRemainder h m x) (gaussianReal 0 1) := by
  exact hh.sub (integrable_taylorWithinEval h m x)

/-- **The Lagrange form of the remainder.** If `h, …, h^(k)` are differentiable and `h^(k+1)`
takes values in `[a, b]`, then the Taylor remainder of order `k` at `t` is
`c (t - x)^(k+1) / (k+1)!` for some `c ∈ [a, b]`. -/
private theorem exists_taylorRemainder_eq {h : ℝ → ℝ} {k : ℕ} {a b : ℝ}
    (hd : ∀ j ≤ k, Differentiable ℝ (iteratedDeriv j h))
    (hab : ∀ x, iteratedDeriv (k + 1) h x ∈ Icc a b) (x t : ℝ) :
    ∃ c ∈ Icc a b, taylorRemainder h k x t = c * (t - x) ^ (k + 1) / (k + 1)! := by
  rcases eq_or_ne x t with rfl | hne
  · refine ⟨a, ⟨le_rfl, (hab x).1.trans (hab x).2⟩, ?_⟩
    rw [taylorRemainder, taylorWithinEval_self]
    simp
  · obtain ⟨x', -, hx'⟩ := TauCeti.exists_sub_taylorWithinEval_univ_eq_iteratedDeriv_mul hd hne
    exact ⟨_, hab x', hx'⟩

/-- A test function whose `(k + 1)`-st derivative is bounded has polynomial growth, so it is
integrable against the standard normal law. -/
private theorem integrable_of_iteratedDeriv_mem_Icc {h : ℝ → ℝ} {k : ℕ} {a b : ℝ}
    (hd : ∀ j ≤ k, Differentiable ℝ (iteratedDeriv j h))
    (hab : ∀ x, iteratedDeriv (k + 1) h x ∈ Icc a b) : Integrable h (gaussianReal 0 1) := by
  have hc : Continuous h := by simpa using (hd 0 (Nat.zero_le k)).continuous
  have hR : Integrable (taylorRemainder h k 0) (gaussianReal 0 1) := by
    refine (((integrable_sub_pow_mul_pow 0 (k + 1) 0).norm.const_mul (|a| + |b|)).div_const
      ((k + 1)! : ℝ)).mono' (hc.aestronglyMeasurable.sub
      (integrable_taylorWithinEval h k 0).aestronglyMeasurable)
      (ae_of_all _ fun t => ?_)
    obtain ⟨c, hcab, hct⟩ := exists_taylorRemainder_eq hd hab 0 t
    have hca : |c| ≤ |a| + |b| := abs_le.2
      ⟨by linarith [neg_abs_le a, abs_nonneg b, hcab.1], by linarith [le_abs_self b, abs_nonneg a,
        hcab.2]⟩
    rw [Real.norm_eq_abs, hct, abs_div, abs_mul, Nat.abs_cast]
    simp only [pow_zero, mul_one, Real.norm_eq_abs]
    gcongr
  exact (hR.add (integrable_taylorWithinEval h k 0)).congr
    (ae_of_all _ fun t => by simp [taylorRemainder])

/-! ### The recursion for the iterated derivatives of the Stein solution -/

private theorem hasDerivAt_iteratedDeriv_succ_steinSolution_aux {h : ℝ → ℝ}
    (hh : Integrable h (gaussianReal 0 1)) (n : ℕ)
    (hd : ∀ j ≤ n, Differentiable ℝ (iteratedDeriv j h)) :
    Differentiable ℝ (iteratedDeriv n (steinSolution h)) ∧ ∀ w,
      HasDerivAt (iteratedDeriv (n + 1) (steinSolution h))
        (w * iteratedDeriv (n + 1) (steinSolution h) w +
          (n + 1) * iteratedDeriv n (steinSolution h) w + iteratedDeriv (n + 1) h w) w := by
  induction n with
  | zero =>
    have hdh : Differentiable ℝ h := by simpa using hd 0 le_rfl
    have hf w := hasDerivAt_steinSolution hh (hdh w).continuousAt
    have hderiv : iteratedDeriv 1 (steinSolution h) =
        fun w => w * steinSolution h w + h w - ∫ x, h x ∂gaussianReal 0 1 := by
      ext w
      rw [iteratedDeriv_one, (hf w).deriv]
    refine ⟨by rw [iteratedDeriv_zero]; exact fun w => (hf w).differentiableAt, fun w => ?_⟩
    refine ((((hasDerivAt_id' w).mul (hf w)).add (hdh w).hasDerivAt).sub_const
      (∫ x, h x ∂gaussianReal 0 1) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => by simp [hderiv])).congr_deriv ?_
    rw [hderiv, iteratedDeriv_zero, iteratedDeriv_one, Nat.cast_zero]
    ring
  | succ n ih =>
    obtain ⟨hdiff, ih⟩ := ih fun j hj => hd j (hj.trans n.le_succ)
    refine ⟨fun w => (ih w).differentiableAt, fun w => ?_⟩
    have hderiv : iteratedDeriv (n + 1 + 1) (steinSolution h) = fun w =>
        w * iteratedDeriv (n + 1) (steinSolution h) w +
          (n + 1) * iteratedDeriv n (steinSolution h) w + iteratedDeriv (n + 1) h w := by
      ext w
      rw [iteratedDeriv_succ, (ih w).deriv]
    have hF : HasDerivAt (iteratedDeriv (n + 1) (steinSolution h))
        (iteratedDeriv (n + 1 + 1) (steinSolution h) w) w := by
      rw [hderiv]
      exact ih w
    have hn : HasDerivAt (iteratedDeriv n (steinSolution h))
        (iteratedDeriv (n + 1) (steinSolution h) w) w := by
      rw [iteratedDeriv_succ]
      exact (hdiff w).hasDerivAt
    have hH : HasDerivAt (iteratedDeriv (n + 1) h) (iteratedDeriv (n + 1 + 1) h w) w := by
      rw [iteratedDeriv_succ (n := n + 1)]
      exact (hd (n + 1) le_rfl w).hasDerivAt
    refine ((((hasDerivAt_id' w).mul hF).add (hn.const_mul ((n : ℝ) + 1))).add hH
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [hderiv])).congr_deriv
      ?_
    push_cast
    ring

/-- **The differentiated Stein equation.** If `h` is integrable against the standard normal law
and `h, h′, …, h^(n)` are differentiable, then `f_h^(n+1)` is differentiable with
`f_h^(n+2)(w) = w f_h^(n+1)(w) + (n + 1) f_h^(n)(w) + h^(n+1)(w)`. -/
theorem hasDerivAt_iteratedDeriv_succ_steinSolution {h : ℝ → ℝ}
    (hh : Integrable h (gaussianReal 0 1)) {n : ℕ}
    (hd : ∀ j ≤ n, Differentiable ℝ (iteratedDeriv j h)) (w : ℝ) :
    HasDerivAt (iteratedDeriv (n + 1) (steinSolution h))
      (w * iteratedDeriv (n + 1) (steinSolution h) w +
        (n + 1) * iteratedDeriv n (steinSolution h) w + iteratedDeriv (n + 1) h w) w :=
  (hasDerivAt_iteratedDeriv_succ_steinSolution_aux hh n hd).2 w

private theorem iteratedDeriv_add_two_steinSolution {h : ℝ → ℝ}
    (hh : Integrable h (gaussianReal 0 1)) {n : ℕ}
    (hd : ∀ j ≤ n, Differentiable ℝ (iteratedDeriv j h)) (w : ℝ) :
    iteratedDeriv (n + 2) (steinSolution h) w =
      w * iteratedDeriv (n + 1) (steinSolution h) w +
        (n + 1) * iteratedDeriv n (steinSolution h) w + iteratedDeriv (n + 1) h w := by
  rw [iteratedDeriv_succ]
  exact (hasDerivAt_iteratedDeriv_succ_steinSolution hh hd w).deriv

/-! ### The representation through truncated moments -/

private theorem setIntegral_Ioi_taylorRemainder_succ {h : ℝ → ℝ}
    (hh : Integrable h (gaussianReal 0 1)) (m : ℕ) (x : ℝ) :
    ∫ t in Ioi x, taylorRemainder h (m + 1) x t ∂gaussianReal 0 1 =
      (∫ t in Ioi x, taylorRemainder h m x t ∂gaussianReal 0 1) -
        iteratedDeriv (m + 1) h x * upperMoment (m + 1) x / (m + 1)! := by
  have hi : Integrable (fun t => iteratedDeriv (m + 1) h x * (t - x) ^ (m + 1) / (m + 1)!)
      (gaussianReal 0 1) := by
    simpa using ((integrable_sub_pow_mul_pow x (m + 1) 0).const_mul
      (iteratedDeriv (m + 1) h x)).div_const ((m + 1)! : ℝ)
  simp_rw [taylorRemainder_succ]
  rw [integral_sub (integrable_taylorRemainder hh m x).integrableOn hi.integrableOn,
    integral_div, integral_const_mul, upperMoment]

private theorem setIntegral_Iic_taylorRemainder_succ {h : ℝ → ℝ}
    (hh : Integrable h (gaussianReal 0 1)) (m : ℕ) (x : ℝ) :
    ∫ t in Iic x, taylorRemainder h (m + 1) x t ∂gaussianReal 0 1 =
      (∫ t in Iic x, taylorRemainder h m x t ∂gaussianReal 0 1) -
        iteratedDeriv (m + 1) h x * ((-1) ^ (m + 1) * lowerMoment (m + 1) x) / (m + 1)! := by
  have hi : Integrable (fun t => iteratedDeriv (m + 1) h x * (t - x) ^ (m + 1) / (m + 1)!)
      (gaussianReal 0 1) := by
    simpa using ((integrable_sub_pow_mul_pow x (m + 1) 0).const_mul
      (iteratedDeriv (m + 1) h x)).div_const ((m + 1)! : ℝ)
  simp_rw [taylorRemainder_succ]
  rw [integral_sub (integrable_taylorRemainder hh m x).integrableOn hi.integrableOn,
    integral_div, integral_const_mul, setIntegral_Iic_sub_pow]

/-- With `R_m` and `L_m` the integrals of the Taylor remainder of order `m` over `t > x` and
`t ≤ x`, `φ(x) f_h^(m)(x) = -R_m q_m + (-1)ᵐ L_m p_m`, and the same with `m + 1` in place of the
moment index. -/
private theorem iteratedDeriv_steinSolution_mul_gaussianPDFReal {h : ℝ → ℝ} {k : ℕ}
    (hh : Integrable h (gaussianReal 0 1)) (hd : ∀ j ≤ k, Differentiable ℝ (iteratedDeriv j h))
    (x : ℝ) {m : ℕ} (hm : m ≤ k) :
    iteratedDeriv m (steinSolution h) x * gaussianPDFReal 0 1 x =
        -(∫ t in Ioi x, taylorRemainder h m x t ∂gaussianReal 0 1) * lowerMoment m x +
          (-1) ^ m * (∫ t in Iic x, taylorRemainder h m x t ∂gaussianReal 0 1) *
            upperMoment m x ∧
      iteratedDeriv (m + 1) (steinSolution h) x * gaussianPDFReal 0 1 x =
        -(∫ t in Ioi x, taylorRemainder h m x t ∂gaussianReal 0 1) * lowerMoment (m + 1) x +
          (-1) ^ (m + 1) * (∫ t in Iic x, taylorRemainder h m x t ∂gaussianReal 0 1) *
            upperMoment (m + 1) x := by
  have hφ := (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
  induction m with
  | zero =>
    -- The two-sided representations of `f_h` and `f_h′` from the Stein solution file.
    have hR : ∫ t in Ioi x, taylorRemainder h 0 x t ∂gaussianReal 0 1 =
        -∫ t in Ioi x, h x - h t ∂gaussianReal 0 1 := by
      rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
        rw [taylorRemainder_zero, neg_sub]
    have hL : ∫ t in Iic x, taylorRemainder h 0 x t ∂gaussianReal 0 1 =
        -∫ t in Iic x, h x - h t ∂gaussianReal 0 1 := by
      rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_Iic fun t _ => by
        rw [taylorRemainder_zero, neg_sub]
    have hc : ContinuousAt h x := by simpa using (hd 0 (Nat.zero_le k) x).continuousAt
    rw [hR, hL, iteratedDeriv_zero, zero_add, iteratedDeriv_one, deriv_steinSolution hh hc,
      mul_steinSolution_add_sub_integral_eq_integral_sub hh, steinSolution_eq_integral_sub hh,
      upperMoment_zero, lowerMoment_zero, upperMoment_one, lowerMoment_one]
    constructor <;> field_simp <;> ring
  | succ m ih =>
    obtain ⟨E1, E2⟩ := ih (Nat.le_of_succ_le hm)
    have E3 := iteratedDeriv_add_two_steinSolution hh (n := m)
      (fun j hj => hd j (hj.trans (Nat.le_of_succ_le hm))) x
    have hQ := lowerMoment_add_two m x
    have hP := upperMoment_add_two m x
    have hM : ((m + 1)! : ℝ) ≠ 0 := by positivity
    have hC : (lowerMoment (m + 1) x * upperMoment (m + 2) x +
        lowerMoment (m + 2) x * upperMoment (m + 1) x) / (m + 1)! = gaussianPDFReal 0 1 x := by
      rw [lowerMoment_mul_upperMoment_add]
      field_simp
    have hε : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
    rw [setIntegral_Ioi_taylorRemainder_succ hh, setIntegral_Iic_taylorRemainder_succ hh]
    set R := ∫ t in Ioi x, taylorRemainder h m x t ∂gaussianReal 0 1
    set L := ∫ t in Iic x, taylorRemainder h m x t ∂gaussianReal 0 1
    set s := iteratedDeriv (m + 1) h x
    constructor
    · linear_combination E2 + s * lowerMoment (m + 1) x * upperMoment (m + 1) x / (m + 1)! * hε
    · rw [show m + 1 + 1 = m + 2 by ring]
      linear_combination gaussianPDFReal 0 1 x * E3 + x * E2 + (m + 1) * E1 + R * hQ -
        (-1) ^ m * L * hP - s * lowerMoment (m + 1) x * upperMoment (m + 2) x / (m + 1)! * hε -
        s * hC

/-- On `t > x` the Taylor remainder of order `k` lies between `a` and `b` times
`(t - x)^(k+1) / (k+1)!`, so its integral lies between `a` and `b` times `p_{k+1} / (k+1)!`. -/
private theorem setIntegral_Ioi_taylorRemainder_mem_Icc {h : ℝ → ℝ} {k : ℕ} {a b : ℝ}
    (hh : Integrable h (gaussianReal 0 1)) (hd : ∀ j ≤ k, Differentiable ℝ (iteratedDeriv j h))
    (hab : ∀ x, iteratedDeriv (k + 1) h x ∈ Icc a b) (x : ℝ) :
    ∫ t in Ioi x, taylorRemainder h k x t ∂gaussianReal 0 1 ∈
      Icc (a * upperMoment (k + 1) x / (k + 1)!) (b * upperMoment (k + 1) x / (k + 1)!) := by
  have hp (c : ℝ) : c * upperMoment (k + 1) x / (k + 1)! =
      ∫ t in Ioi x, c * (t - x) ^ (k + 1) / (k + 1)! ∂gaussianReal 0 1 := by
    rw [integral_div, integral_const_mul, upperMoment]
  have hi (c : ℝ) : IntegrableOn (fun t => c * (t - x) ^ (k + 1) / (k + 1)!) (Ioi x)
      (gaussianReal 0 1) := by
    simpa using (((integrable_sub_pow_mul_pow x (k + 1) 0).const_mul c).div_const
      ((k + 1)! : ℝ)).integrableOn
  rw [hp, hp]
  constructor
  · refine setIntegral_mono_on (hi a) (integrable_taylorRemainder hh k x).integrableOn
      measurableSet_Ioi fun t ht => ?_
    obtain ⟨c, hc, hct⟩ := exists_taylorRemainder_eq hd hab x t
    rw [hct]
    gcongr
    · exact pow_nonneg (sub_nonneg.2 (le_of_lt ht)) _
    · exact hc.1
  · refine setIntegral_mono_on (integrable_taylorRemainder hh k x).integrableOn (hi b)
      measurableSet_Ioi fun t ht => ?_
    obtain ⟨c, hc, hct⟩ := exists_taylorRemainder_eq hd hab x t
    rw [hct]
    gcongr
    · exact pow_nonneg (sub_nonneg.2 (le_of_lt ht)) _
    · exact hc.2

/-- On `t ≤ x` the Taylor remainder of order `k` times `(-1)^(k+1)` lies between `a` and `b`
times `(x - t)^(k+1) / (k+1)!`, so the corresponding integral lies between `a` and `b` times
`q_{k+1} / (k+1)!`. -/
private theorem neg_one_pow_mul_setIntegral_Iic_taylorRemainder_mem_Icc {h : ℝ → ℝ} {k : ℕ}
    {a b : ℝ} (hh : Integrable h (gaussianReal 0 1))
    (hd : ∀ j ≤ k, Differentiable ℝ (iteratedDeriv j h))
    (hab : ∀ x, iteratedDeriv (k + 1) h x ∈ Icc a b) (x : ℝ) :
    (-1) ^ (k + 1) * ∫ t in Iic x, taylorRemainder h k x t ∂gaussianReal 0 1 ∈
      Icc (a * lowerMoment (k + 1) x / (k + 1)!) (b * lowerMoment (k + 1) x / (k + 1)!) := by
  have hq (c : ℝ) : c * lowerMoment (k + 1) x / (k + 1)! =
      ∫ t in Iic x, c * (x - t) ^ (k + 1) / (k + 1)! ∂gaussianReal 0 1 := by
    rw [integral_div, integral_const_mul, lowerMoment]
  have hi (c : ℝ) : IntegrableOn (fun t => c * (x - t) ^ (k + 1) / (k + 1)!) (Iic x)
      (gaussianReal 0 1) := by
    simpa using (((integrable_sub_pow_mul_pow' x (k + 1) 0).const_mul c).div_const
      ((k + 1)! : ℝ)).integrableOn
  have hr : IntegrableOn (fun t => (-1) ^ (k + 1) * taylorRemainder h k x t) (Iic x)
      (gaussianReal 0 1) := ((integrable_taylorRemainder hh k x).const_mul _).integrableOn
  -- Since `(t - x)^(k+1) = (-1)^(k+1) (x - t)^(k+1)`, the sign `(-1)^(k+1)` makes the remainder
  -- `c (x - t)^(k+1) / (k+1)!`.
  have hrem (t : ℝ) : ∃ c ∈ Icc a b,
      (-1) ^ (k + 1) * taylorRemainder h k x t = c * (x - t) ^ (k + 1) / (k + 1)! := by
    obtain ⟨c, hc, hct⟩ := exists_taylorRemainder_eq hd hab x t
    refine ⟨c, hc, ?_⟩
    have h1 : ((-1 : ℝ) ^ (k + 1)) * (-1) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
    have h2 : (t - x) ^ (k + 1) = (-1) ^ (k + 1) * (x - t) ^ (k + 1) := by
      rw [← neg_pow, neg_sub]
    rw [hct]
    linear_combination (-1) ^ (k + 1) * c / (k + 1)! * h2 + c * (x - t) ^ (k + 1) / (k + 1)! * h1
  rw [← integral_const_mul, hq, hq]
  constructor
  · refine setIntegral_mono_on (hi a) hr measurableSet_Iic fun t ht => ?_
    obtain ⟨c, hc, hct⟩ := hrem t
    rw [hct]
    gcongr
    · exact pow_nonneg (sub_nonneg.2 ht) _
    · exact hc.1
  · refine setIntegral_mono_on hr (hi b) measurableSet_Iic fun t ht => ?_
    obtain ⟨c, hc, hct⟩ := hrem t
    rw [hct]
    gcongr
    · exact pow_nonneg (sub_nonneg.2 ht) _
    · exact hc.2

/-! ### Daly's bound -/

/-- **The higher derivatives of the Stein solution.** If `h, h′, …, h^(k)` are differentiable and
`h^(k+1)` takes values in `[a, b]`, then
`h^(k+1)(w) - b ≤ f_h^(k+2)(w) ≤ h^(k+1)(w) - a` for every `w`. See Daly, Theorem 1.1. -/
theorem iteratedDeriv_steinSolution_mem_Icc {h : ℝ → ℝ} {k : ℕ} {a b : ℝ}
    (hd : ∀ j ≤ k, Differentiable ℝ (iteratedDeriv j h))
    (hab : ∀ x, iteratedDeriv (k + 1) h x ∈ Icc a b) (w : ℝ) :
    iteratedDeriv (k + 2) (steinSolution h) w ∈
      Icc (iteratedDeriv (k + 1) h w - b) (iteratedDeriv (k + 1) h w - a) := by
  have hh := integrable_of_iteratedDeriv_mem_Icc hd hab
  have hφ := gaussianPDFReal_pos 0 1 w one_ne_zero
  obtain ⟨E1, E2⟩ := iteratedDeriv_steinSolution_mul_gaussianPDFReal hh hd w le_rfl
  have E3 := iteratedDeriv_add_two_steinSolution hh hd w
  have hR := setIntegral_Ioi_taylorRemainder_mem_Icc hh hd hab w
  have hL := neg_one_pow_mul_setIntegral_Iic_taylorRemainder_mem_Icc hh hd hab w
  have hC := lowerMoment_mul_upperMoment_add (k + 1) w
  have hQ := lowerMoment_add_two k w
  have hP := upperMoment_add_two k w
  have hq := lowerMoment_nonneg (k + 2) w
  have hp := upperMoment_nonneg (k + 2) w
  set R := ∫ t in Ioi w, taylorRemainder h k w t ∂gaussianReal 0 1
  set L := ∫ t in Iic w, taylorRemainder h k w t ∂gaussianReal 0 1
  set s := iteratedDeriv (k + 1) h w
  -- `φ(w) (f_h^(k+2)(w) - h^(k+1)(w)) = -(R_k q_{k+2} + (-1)^(k+1) L_k p_{k+2})`.
  have hmain : (iteratedDeriv (k + 2) (steinSolution h) w - s) * gaussianPDFReal 0 1 w =
      -(R * lowerMoment (k + 2) w + (-1) ^ (k + 1) * L * upperMoment (k + 2) w) := by
    linear_combination gaussianPDFReal 0 1 w * E3 + w * E2 + (k + 1) * E1 + R * hQ -
      (-1) ^ k * L * hP
  -- The two weights `p_{k+1} q_{k+2} / (k+1)!` and `q_{k+1} p_{k+2} / (k+1)!` sum to `φ(w)`.
  have hsum (c : ℝ) : c * upperMoment (k + 1) w / (k + 1)! * lowerMoment (k + 2) w +
      c * lowerMoment (k + 1) w / (k + 1)! * upperMoment (k + 2) w = c * gaussianPDFReal 0 1 w := by
    field_simp
    linear_combination c * hC
  have hlo := add_le_add (mul_le_mul_of_nonneg_right hR.1 hq) (mul_le_mul_of_nonneg_right hL.1 hp)
  have hhi := add_le_add (mul_le_mul_of_nonneg_right hR.2 hq) (mul_le_mul_of_nonneg_right hL.2 hp)
  rw [hsum] at hlo hhi
  constructor
  · refine le_of_mul_le_mul_right ?_ hφ
    linarith
  · refine le_of_mul_le_mul_right ?_ hφ
    linarith

/-- **Daly's bound on the higher derivatives of the Stein solution.** If `h, h′, …, h^(k)` are
differentiable and `h^(k+1)` takes values in `[a, b]`, then `|f_h^(k+2)(w)| ≤ b - a` for every
`w`; in particular `|f_h^(k+2)| ≤ 2 sup |h^(k+1)|`. See Daly, Theorem 1.1, and, for `k = 0`,
Ross, Lemma 2.5. -/
theorem abs_iteratedDeriv_steinSolution_le {h : ℝ → ℝ} {k : ℕ} {a b : ℝ}
    (hd : ∀ j ≤ k, Differentiable ℝ (iteratedDeriv j h))
    (hab : ∀ x, iteratedDeriv (k + 1) h x ∈ Icc a b) (w : ℝ) :
    |iteratedDeriv (k + 2) (steinSolution h) w| ≤ b - a := by
  have h₁ := iteratedDeriv_steinSolution_mem_Icc hd hab w
  have h₂ := hab w
  exact abs_le.2 ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩

end TauCeti.Probability

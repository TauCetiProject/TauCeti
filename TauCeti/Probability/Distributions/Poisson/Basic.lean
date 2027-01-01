/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.MGFAnalytic
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
import TauCeti.Analysis.SpecialFunctions.Exp.FallingFactorial
import TauCeti.MeasureTheory.Function.L1Space.Integrable
public import TauCeti.Probability.GeneratingFunction
public import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Moments and generating functions of the Poisson distribution

This file develops the probability-generating function of the native Poisson law and the elementary
analytic API of the real-valued Poisson law. For a rate
`r : ℝ≥0`, the cast law `Po(ℝ, r)` has all exponential moments, moment-generating function
`exp (r * (exp t - 1))`, which extends to the complex moment-generating function
`z ↦ exp (r * (exp z - 1))` at every complex `z`, cumulant-generating function `r * (exp t - 1)`,
and both mean and variance equal to `r`.

The zero-rate law is recorded explicitly as the point mass at zero.

The series calculations for the probability-generating function and the complex
moment-generating function follow the calculation of
`ProbabilityTheory.charFun_map_cast_poissonMeasure` in Mathlib; the moment-generating function is
its value at `exp t`. The same series, together with the factorial-moment series
`∑ k, exp (-r) r ^ k / k! * k.descFactorial n = r ^ n`, is also stated as a `HasSum`, the form in
which Poisson mixtures consume it. The moment formulas are then obtained by differentiating the
moment-generating function. The results in `ProbabilityTheory.HasLaw` transfer the native
probability-generating function and the cast law's moment and transform theory to random variables.

Mathlib's `ProbabilityTheory.IndepFun.hasLaw_add_poissonMeasure`, that sums of independent Poisson
variables are Poisson, is extended to the increments of sums of independent natural-valued
processes in `ProbabilityTheory.IndepFun.hasLaw_add_sub_add_poissonMeasure`.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat

namespace TauCeti.Probability

/-- A Poisson law of rate zero is concentrated at zero. -/
@[simp]
theorem poissonMeasure_zero : poissonMeasure 0 = Measure.dirac 0 := by
  apply Measure.ext_of_singleton
  intro n
  cases n <;> simp [poissonMeasure_singleton]

/-- The mass `(r ^ n / n!) / exp r` of a point under the Poisson law of rate `r`, computed in
`ℝ≥0∞`. -/
theorem poissonMeasure_singleton_eq_div (r : ℝ≥0) (n : ℕ) :
    Po(r) {n} = (r : ℝ≥0∞) ^ n / n ! / ENNReal.ofReal (exp r) := by
  rw [poissonMeasure_singleton, exp_neg, mul_div_assoc, mul_comm, ← div_eq_mul_inv,
    ENNReal.ofReal_div_of_pos (exp_pos _), ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_pow r.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]

/-- A Poisson law of rate `r` has mass `exp (-r)` at zero. -/
theorem poissonMeasure_real_singleton_zero (r : ℝ≥0) : Po(r).real {0} = exp (-(r : ℝ)) := by
  simp [poissonMeasure_real_singleton]

/-- A point mass of size `max (1 - r) 0` at zero is dominated by the Poisson law of rate `r`. -/
theorem smul_dirac_zero_le_poissonMeasure (r : ℝ≥0) :
    ENNReal.ofReal (1 - (r : ℝ)) • Measure.dirac 0 ≤ poissonMeasure r := by
  calc
    _ ≤ (Po(r) {0}) • Measure.dirac 0 := by
      have hmass : ENNReal.ofReal (1 - (r : ℝ)) ≤ Po(r) {0} := by
        rw [← ofReal_measureReal, poissonMeasure_real_singleton_zero]
        exact ENNReal.ofReal_le_ofReal (Real.one_sub_le_exp_neg _)
      exact IsOrderedSMul.smul_le_smul_right _ _ hmass _
    _ = (poissonMeasure r).restrict {0} := by
      rw [Measure.restrict_singleton]
    _ ≤ _ := Measure.restrict_le_self

/-- A Poisson law puts all its mass at zero exactly at rate zero. -/
theorem poissonMeasure_singleton_zero_eq_one_iff {r : ℝ≥0} : Po(r) {0} = 1 ↔ r = 0 := by
  rw [poissonMeasure_singleton, ENNReal.ofReal_eq_one]
  simp

/-- A Poisson singleton has nonzero mass exactly when the rate is positive or the count is zero. -/
theorem poissonMeasure_singleton_ne_zero_iff (r : ℝ≥0) (n : ℕ) :
    poissonMeasure r {n} ≠ 0 ↔ r ≠ 0 ∨ n = 0 := by
  by_cases hr : r = 0
  · subst r
    cases n <;> simp [poissonMeasure_zero]
  · rw [poissonMeasure_singleton, ENNReal.ofReal_ne_zero_iff]
    constructor
    · exact fun _ ↦ Or.inl hr
    · intro _
      positivity

/-- A Poisson law is a point mass at `n` exactly when the rate is zero and `n = 0`. -/
theorem poissonMeasure_singleton_eq_one_iff {r : ℝ≥0} {n : ℕ} :
    Po(r) {n} = 1 ↔ r = 0 ∧ n = 0 := by
  refine ⟨fun h => ?_, fun ⟨hr, hn⟩ => hn ▸ poissonMeasure_singleton_zero_eq_one_iff.2 hr⟩
  obtain rfl : n = 0 := by
    by_contra hn
    have h0 : Po(r) {0} = 0 := measure_mono_null (Set.singleton_subset_iff.2 (Ne.symm hn))
      ((prob_compl_eq_zero_iff (measurableSet_singleton n)).2 h)
    exact (poissonMeasure_singleton_ne_zero_iff r 0).2 (Or.inr rfl) h0
  exact ⟨poissonMeasure_singleton_zero_eq_one_iff.1 h, rfl⟩

/-- A Poisson law is never the point mass at a nonzero count: it charges `0`. -/
theorem poissonMeasure_singleton_ne_one (r : ℝ≥0) {n : ℕ} (hn : n ≠ 0) : Po(r) {n} ≠ 1 :=
  fun h => hn (poissonMeasure_singleton_eq_one_iff.1 h).2

/-- The probability-generating series of a Poisson law: weighted by the Poisson masses, the powers
`z ^ k` sum to `exp ((z - 1) * r)`. -/
theorem hasSum_pow_poissonMeasure (r : ℝ≥0) (z : ℝ) :
    HasSum (fun k : ℕ ↦ Real.exp (-r) * (r : ℝ) ^ k / k ! * z ^ k)
      (Real.exp ((z - 1) * r)) := by
  convert (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * z)).mul_left (Real.exp (-r)) using 1
  · funext k
    rw [mul_pow]
    ring
  · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    ring_nf

end TauCeti.Probability

namespace ENNReal

/-- **The Poisson series.** For `r c : ℝ≥0`, `∑ₙ e^{-r} (c r)ⁿ / n! = e^{(c - 1) r}`; at `c = 1`
the Poisson weights `e^{-r} rⁿ / n!` sum to `1`. -/
theorem tsum_coe_expNeg_mul_pow_div_factorial (r c : ℝ≥0) :
    ∑' n : ℕ, (expNeg r : ℝ≥0∞) * ((c : ℝ≥0∞) * r) ^ n / n.factorial =
      ENNReal.ofReal (Real.exp ((c - 1) * r)) := by
  have hR : HasSum (fun n : ℕ => Real.exp (-r) * (((c : ℝ) * r) ^ n / n.factorial))
      (Real.exp ((c - 1) * r)) := by
    convert TauCeti.Probability.hasSum_pow_poissonMeasure r (c : ℝ) using 1
    funext n
    rw [mul_pow]
    ring
  have hN : HasSum (fun n : ℕ => expNeg r * ((c * r) ^ n / n.factorial))
      (Real.toNNReal (Real.exp ((c - 1) * r))) := by
    rw [← NNReal.hasSum_coe, Real.coe_toNNReal _ (Real.exp_pos _).le]
    convert hR using 2 with n
    rw [expNeg_coe]
    push_cast [Real.coe_toNNReal _ (Real.exp_pos _).le]
    norm_cast
  rw [ENNReal.ofReal, ← hN.tsum_eq, ENNReal.coe_tsum hN.summable]
  congr 1 with n
  rw [ENNReal.coe_mul, ENNReal.coe_div (by positivity)]
  push_cast
  simp only [div_eq_mul_inv, mul_assoc]

end ENNReal

namespace MeasureTheory.Measure

open Set ENNReal in
/-- For a finite measure `Λ` and `f ≥ 0`, the Poisson series
`∑ₙ e^{-Λ(S)} / n! (∫ e^{-f} dΛ)ⁿ` is `e^{-∫ (1 - e^{-f}) dΛ}`. -/
theorem tsum_expNeg_mul_lintegral_expNeg_pow {S : Type*} [MeasurableSpace S]
    (Λ : Measure S) [IsFiniteMeasure Λ]
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∑' n : ℕ, (ENNReal.expNeg (Λ univ) : ℝ≥0∞) / n.factorial *
        (∫⁻ s, (ENNReal.expNeg (f s) : ℝ≥0∞) ∂Λ) ^ n =
      ENNReal.expNeg (∫⁻ s, 1 - (ENNReal.expNeg (f s) : ℝ≥0∞) ∂Λ) := by
  have hle (s : S) : (ENNReal.expNeg (f s) : ℝ≥0∞) ≤ 1 := by
    exact_mod_cast ENNReal.expNeg_le_one (f s)
  -- The total mass splits as `∫ (1 - e^{-f}) dΛ + ∫ e^{-f} dΛ`.
  have hsplit : ∫⁻ s, 1 - (ENNReal.expNeg (f s) : ℝ≥0∞) ∂Λ +
      ∫⁻ s, (ENNReal.expNeg (f s) : ℝ≥0∞) ∂Λ = Λ univ := by
    rw [← lintegral_add_right _ (by fun_prop), ← lintegral_one]
    exact lintegral_congr fun s ↦ tsub_add_cancel_of_le (hle s)
  have hb : ∫⁻ s, (ENNReal.expNeg (f s) : ℝ≥0∞) ∂Λ ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top Λ univ) (hsplit ▸ le_add_self)
  rw [← hsplit]
  lift ∫⁻ s, (ENNReal.expNeg (f s) : ℝ≥0∞) ∂Λ to NNReal using hb with b
  have hone : ∑' n : ℕ, (ENNReal.expNeg b : ℝ≥0∞) * (b : ℝ≥0∞) ^ n / n.factorial = 1 := by
    simpa using ENNReal.tsum_coe_expNeg_mul_pow_div_factorial b 1
  rw [ENNReal.expNeg_add, ENNReal.coe_mul]
  calc _ = ∑' n : ℕ, (ENNReal.expNeg (∫⁻ s, 1 - (ENNReal.expNeg (f s) : ℝ≥0∞) ∂Λ) : ℝ≥0∞) *
        ((ENNReal.expNeg b : ℝ≥0∞) * (b : ℝ≥0∞) ^ n / n.factorial) :=
      tsum_congr fun n ↦ by simp only [div_eq_mul_inv]; ring
    _ = _ := by rw [ENNReal.tsum_mul_left, hone, mul_one]

end MeasureTheory.Measure

namespace TauCeti.Probability

/-- The factorial moments of a Poisson law as a weighted series: weighted by the Poisson masses,
the falling factorials `k.descFactorial n` sum to `r ^ n`. -/
theorem hasSum_descFactorial_poissonMeasure (r : ℝ≥0) (n : ℕ) :
    HasSum (fun k : ℕ ↦ Real.exp (-r) * (r : ℝ) ^ k / k ! * (k.descFactorial n : ℝ))
      ((r : ℝ) ^ n) := by
  convert ((Real.hasSum_descFactorial_mul_pow_div_factorial (r : ℝ) n).mul_left
    (Real.exp (-r))) using 1
  · funext k
    simp only [div_eq_mul_inv]
    ring
  · rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- The first moment of a Poisson law about `c`: `∑ j, (j - c) Po(r){j} = r - c`. -/
theorem hasSum_sub_mul_poissonMeasure_real (r : ℝ≥0) (c : ℝ) :
    HasSum (fun j : ℕ ↦ ((j : ℝ) - c) * Po(r).real {j}) (r - c) := by
  have h₀ := hasSum_one_poissonMeasure r
  have h₁ := hasSum_descFactorial_poissonMeasure r 1
  convert h₁.sub (h₀.mul_left c) using 1
  · funext j
    rw [poissonMeasure_real_singleton, Nat.descFactorial_one]
    ring
  · ring

/-- The second moment of a Poisson law about `c`: `∑ j, (j - c)² Po(r){j} = r + (r - c)²`. -/
theorem hasSum_sub_sq_mul_poissonMeasure_real (r : ℝ≥0) (c : ℝ) :
    HasSum (fun j : ℕ ↦ ((j : ℝ) - c) ^ 2 * Po(r).real {j}) (r + (r - c) ^ 2) := by
  have h₀ := hasSum_one_poissonMeasure r
  have h₁ := hasSum_descFactorial_poissonMeasure r 1
  have h₂ := hasSum_descFactorial_poissonMeasure r 2
  convert (h₂.add (h₁.mul_left (1 - 2 * c))).add (h₀.mul_left (c ^ 2)) using 1
  · funext j
    rw [poissonMeasure_real_singleton, Nat.descFactorial_one, Nat.cast_descFactorial_two]
    ring
  · ring

/-- The lower integral of a nonnegative observable against a Poisson law is the weighted sum of its
values, whenever that sum converges. -/
theorem lintegral_ofReal_poissonMeasure {f : ℕ → ℝ} (hf : 0 ≤ f) (r : ℝ≥0) {a : ℝ}
    (ha : HasSum (fun k ↦ exp (-(r : ℝ)) * (r : ℝ) ^ k / k ! * f k) a) :
    ∫⁻ k, ENNReal.ofReal (f k) ∂poissonMeasure r = ENNReal.ofReal a := by
  rw [lintegral_countable', ← ha.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (by positivity) (hf k)) ha.summable]
  refine tsum_congr fun k ↦ ?_
  rw [poissonMeasure_singleton, mul_comm, ENNReal.ofReal_mul (by positivity)]

/-- The probability-generating function of a Poisson distribution. -/
@[simp]
theorem pgf_poissonMeasure (r : ℝ≥0) (t : ℝ) :
    pgf id (poissonMeasure r) t = Real.exp ((r : ℝ) * (t - 1)) := by
  rw [pgf_def, integral_poissonMeasure]
  simp only [smul_eq_mul, id_eq]
  rw [(hasSum_pow_poissonMeasure r t).tsum_eq, mul_comm]

/-- The moment-generating function of a real-valued Poisson law of rate `r` is
`t ↦ exp (r * (exp t - 1))`. -/
@[simp]
theorem mgf_id_map_cast_poissonMeasure (r : ℝ≥0) :
    mgf (fun x : ℝ ↦ x) Po(ℝ, r) = fun t ↦ exp ((r : ℝ) * (exp t - 1)) := by
  ext t
  exact (mgf_id_map_natCast _ t).trans (pgf_poissonMeasure r _)

/-- The complex moment-generating function of a real-valued Poisson law of rate `r` is
`z ↦ exp (r * (exp z - 1))`. -/
@[simp]
theorem complexMGF_id_map_cast_poissonMeasure (r : ℝ≥0) :
    complexMGF (fun x : ℝ ↦ x) Po(ℝ, r) =
      fun z ↦ Complex.exp ((r : ℝ) * (Complex.exp z - 1)) := by
  ext z
  rw [complexMGF, integral_map .of_discrete (by fun_prop), integral_poissonMeasure r]
  calc ∑' n : ℕ, (exp (-r) * r ^ n / n ! : ℝ) • Complex.exp (z * (n : ℝ))
  _ = ∑' n : ℕ, (exp (-r) : ℂ) * (((r : ℝ) * Complex.exp z) ^ n / n !) := by
      congr with n
      rw [Complex.real_smul, mul_pow, ← Complex.exp_natCast_mul]
      push_cast
      ring_nf
  _ = (exp (-r) : ℂ) * Complex.exp ((r : ℝ) * Complex.exp z) := by
      rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * Complex.exp z)).tsum_eq,
        Complex.exp_eq_exp_ℂ]
  _ = Complex.exp ((r : ℝ) * (Complex.exp z - 1)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      push_cast
      ring_nf

/-- Every exponential moment of a real-valued Poisson law is integrable. -/
theorem integrable_exp_mul_id_map_cast_poissonMeasure (r : ℝ≥0) (t : ℝ) :
    Integrable (fun x : ℝ ↦ exp (t * x)) Po(ℝ, r) := by
  rw [← mgf_pos_iff, mgf_id_map_cast_poissonMeasure]
  exact exp_pos _

/-- The exponential-integrability domain of a real-valued Poisson law is all of `ℝ`. -/
@[simp]
theorem integrableExpSet_id_map_cast_poissonMeasure (r : ℝ≥0) :
    integrableExpSet (fun x : ℝ ↦ x) Po(ℝ, r) = Set.univ := by
  ext t
  simpa [integrableExpSet] using integrable_exp_mul_id_map_cast_poissonMeasure r t

/-- A real-valued Poisson law has finite moments of every order. -/
theorem memLp_id_map_cast_poissonMeasure (r p : ℝ≥0) : MemLp id p Po(ℝ, r) := by
  have h : integrableExpSet id Po(ℝ, r) = Set.univ := integrableExpSet_id_map_cast_poissonMeasure r
  exact memLp_of_mem_interior_integrableExpSet (by simp [h]) p

/-- The cumulant-generating function of a real-valued Poisson law of rate `r` is
`t ↦ r * (exp t - 1)`. -/
@[simp]
theorem cgf_id_map_cast_poissonMeasure (r : ℝ≥0) :
    cgf (fun x : ℝ ↦ x) Po(ℝ, r) = fun t ↦ (r : ℝ) * (exp t - 1) := by
  ext t
  rw [cgf, mgf_id_map_cast_poissonMeasure, log_exp]

/-- The mean of a real-valued Poisson law is its rate. -/
@[simp]
theorem integral_id_map_cast_poissonMeasure (r : ℝ≥0) :
    ∫ x, x ∂Po(ℝ, r) = r := by
  have hzero : 0 ∈ interior (integrableExpSet (fun x : ℝ ↦ x) Po(ℝ, r)) := by simp
  rw [← deriv_mgf_zero hzero, mgf_id_map_cast_poissonMeasure,
    _root_.deriv_exp (by fun_prop)]
  rw [deriv_fun_mul (by fun_prop) (by fun_prop), deriv_fun_sub (by fun_prop) (by fun_prop)]
  simp

/-- The second raw moment of a real-valued Poisson law is `r ^ 2 + r`. -/
@[simp]
theorem integral_sq_map_cast_poissonMeasure (r : ℝ≥0) :
    ∫ x, x ^ 2 ∂Po(ℝ, r) = (r : ℝ) ^ 2 + r := by
  calc
    ∫ x, x ^ 2 ∂Po(ℝ, r) = iteratedDeriv 2 (mgf (fun x : ℝ ↦ x) Po(ℝ, r)) 0 := by
      simpa only [Pi.pow_apply] using (iteratedDeriv_mgf_zero (by simp) 2).symm
    _ = (r : ℝ) ^ 2 + r := by
      rw [mgf_id_map_cast_poissonMeasure, iteratedDeriv_succ, iteratedDeriv_one]
      have hfirst (t : ℝ) :
          HasDerivAt (fun t : ℝ ↦ exp ((r : ℝ) * (exp t - 1)))
            ((r : ℝ) * exp t * exp ((r : ℝ) * (exp t - 1))) t := by
        have hinner : HasDerivAt (fun t : ℝ ↦ (r : ℝ) * (exp t - 1))
            ((r : ℝ) * exp t) t := by
          simpa using ((Real.hasDerivAt_exp t).sub_const 1).const_mul (r : ℝ)
        convert hinner.exp using 1
        ring
      have hsecond (t : ℝ) :
          HasDerivAt ((fun t : ℝ ↦ (r : ℝ) * exp t) *
              fun t : ℝ ↦ exp ((r : ℝ) * (exp t - 1)))
            ((r : ℝ) * exp t * exp ((r : ℝ) * (exp t - 1)) +
              (r : ℝ) * exp t * ((r : ℝ) * exp t * exp ((r : ℝ) * (exp t - 1)))) t :=
        ((Real.hasDerivAt_exp t).const_mul (r : ℝ)).mul (hfirst t)
      have hderiv : deriv (fun t : ℝ ↦ exp ((r : ℝ) * (exp t - 1))) =
          (fun t : ℝ ↦ (r : ℝ) * exp t) *
            fun t : ℝ ↦ exp ((r : ℝ) * (exp t - 1)) := by
        funext t
        simpa only [Pi.mul_apply] using (hfirst t).deriv
      rw [hderiv, (hsecond 0).deriv]
      simp only [exp_zero, sub_self, mul_zero, mul_one]
      ring

/-- The variance of a real-valued Poisson law is its rate. -/
@[simp]
theorem variance_id_map_cast_poissonMeasure (r : ℝ≥0) :
    variance id Po(ℝ, r) = r := by
  rw [variance_eq_sub (memLp_id_map_cast_poissonMeasure r 2)]
  simp only [Pi.pow_apply, id_eq]
  rw [integral_sq_map_cast_poissonMeasure,
    integral_id_map_cast_poissonMeasure]
  ring

/-- Every real power of the native Poisson count is integrable. For negative exponents this uses
Lean's totalized `Real.rpow`, which assigns zero to a zero base. -/
@[simp]
theorem integrable_natCast_rpow_poissonMeasure (r : ℝ≥0) (p : ℝ) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ p) (poissonMeasure r) := by
  rcases le_total 0 p with hp | hp
  · have h := integrable_rpow_of_mem_interior_integrableExpSet
      (X := fun x : ℝ ↦ x) (μ := Po(ℝ, r)) (by simp) hp
    simpa only [Function.comp_def] using
      (MeasurableEmbedding.natCast (α := ℝ)).integrable_map_iff.1 h
  · exact MeasureTheory.integrable_natCast_rpow_of_nonpos hp

/-- The native Poisson count is integrable. -/
@[simp]
theorem integrable_natCast_poissonMeasure (r : ℝ≥0) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
  simpa using integrable_natCast_rpow_poissonMeasure r 1

/-- Every natural power of the native Poisson count is integrable. -/
@[simp]
theorem integrable_natCast_pow_poissonMeasure (r : ℝ≥0) (m : ℕ) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ m) (poissonMeasure r) := by
  simpa using integrable_natCast_rpow_poissonMeasure r m

/-- Every real power of the identity is integrable under the real-valued Poisson law, using Lean's
totalized `Real.rpow` at zero. -/
@[simp]
theorem integrable_rpow_id_map_cast_poissonMeasure (r : ℝ≥0) (p : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ p) Po(ℝ, r) :=
  (MeasurableEmbedding.natCast (α := ℝ)).integrable_map_iff.2
    (integrable_natCast_rpow_poissonMeasure r p)

/-- The mean of the native Poisson count is its rate. -/
@[simp]
theorem integral_natCast_poissonMeasure (r : ℝ≥0) :
    ∫ n : ℕ, (n : ℝ) ∂poissonMeasure r = r := by
  have h := integral_id_map_cast_poissonMeasure r
  rwa [integral_map (by fun_prop) (by fun_prop)] at h

/-- The variance of the native Poisson count is its rate. -/
@[simp]
theorem variance_natCast_poissonMeasure (r : ℝ≥0) :
    variance (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) = r := by
  have h := variance_id_map_cast_poissonMeasure r
  rwa [variance_map (by fun_prop) (by fun_prop), Function.id_comp] at h

/-- A real random variable with Poisson law has expectation equal to the rate. -/
theorem integral_of_hasLaw_map_cast_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {r : ℝ≥0} (hX : HasLaw X Po(ℝ, r) P) :
    ∫ ω, X ω ∂P = r := by
  rw [hX.integral_eq]
  exact integral_id_map_cast_poissonMeasure r

/-- A real random variable with Poisson law has variance equal to the rate. -/
theorem variance_of_hasLaw_map_cast_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {r : ℝ≥0} (hX : HasLaw X Po(ℝ, r) P) :
    variance X P = r := by
  rw [hX.variance_eq]
  exact variance_id_map_cast_poissonMeasure r

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

open MeasureTheory TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {r : ℝ≥0}

/-- The probability-generating function of a Poisson random variable. -/
theorem pgf_poissonMeasure {N : Ω → ℕ} (hN : HasLaw N (poissonMeasure r) P) :
    pgf N P = fun t ↦ Real.exp ((r : ℝ) * (t - 1)) := by
  funext t
  exact (TauCeti.Probability.HasLaw.pgf_eq hN t).trans
    (TauCeti.Probability.pgf_poissonMeasure r t)

grind_pattern pgf_poissonMeasure => HasLaw N (poissonMeasure r) P, pgf N P

/-- The parity moment of a Poisson random variable: `E[(-1)^N] = e^(-2r)`, the value of the
probability-generating function at `-1`. -/
theorem integral_neg_one_pow_poissonMeasure {N : Ω → ℕ} (hN : HasLaw N (poissonMeasure r) P) :
    ∫ ω, (-1 : ℝ) ^ N ω ∂P = Real.exp (-(2 * r)) := by
  rw [← pgf_def, hN.pgf_poissonMeasure]
  exact congrArg Real.exp (by ring)

/-- The mean of a Poisson random variable with values in `ℕ` is its rate. -/
theorem integral_natCast_poissonMeasure {N : Ω → ℕ} (hN : HasLaw N (poissonMeasure r) P) :
    ∫ ω, (N ω : ℝ) ∂P = r :=
  (hN.integral_comp (f := fun n : ℕ ↦ (n : ℝ)) .of_discrete).trans
    (TauCeti.Probability.integral_natCast_poissonMeasure r)

/-- Every real exponential moment of a Poisson random variable is integrable. -/
theorem integrable_exp_mul_map_cast_poissonMeasure
    (hX : HasLaw X Po(ℝ, r) P) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) P :=
  hX.integrable_fun_comp (integrable_exp_mul_id_map_cast_poissonMeasure r t)

/-- The exact exponential-integrability domain of a Poisson random variable is all of `ℝ`. -/
theorem integrableExpSet_map_cast_poissonMeasure (hX : HasLaw X Po(ℝ, r) P) :
    integrableExpSet X P = Set.univ := by
  exact hX.integrableExpSet_eq.trans (integrableExpSet_id_map_cast_poissonMeasure r)

grind_pattern integrableExpSet_map_cast_poissonMeasure =>
  HasLaw X Po(ℝ, r) P, integrableExpSet X P

/-- Every real power of the cast of a native Poisson random variable is integrable. For a negative
exponent this uses Lean's totalized `Real.rpow`, so the integrand vanishes at zero. -/
theorem integrable_natCast_rpow_poissonMeasure
    {N : Ω → ℕ} (hN : HasLaw N (poissonMeasure r) P) (p : ℝ) :
    Integrable (fun ω ↦ (N ω : ℝ) ^ p) P :=
  hN.integrable_fun_comp (TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r p)

/-- Every real power of a Poisson random variable is integrable. For a negative exponent this uses
Lean's totalized `Real.rpow`, so the integrand is zero wherever the random variable is zero. -/
theorem integrable_rpow_map_cast_poissonMeasure (hX : HasLaw X Po(ℝ, r) P) (p : ℝ) :
    Integrable (fun ω ↦ X ω ^ p) P :=
  hX.integrable_fun_comp (integrable_rpow_id_map_cast_poissonMeasure r p)

/-- A Poisson random variable belongs to every finite `Lᵖ` space. -/
theorem memLp_map_cast_poissonMeasure (hX : HasLaw X Po(ℝ, r) P) (p : ℝ≥0) :
    MemLp X p P :=
  hX.memLp (memLp_id_map_cast_poissonMeasure r p)

/-- The second raw moment of a Poisson random variable is `r² + r`. -/
theorem integral_sq_map_cast_poissonMeasure (hX : HasLaw X Po(ℝ, r) P) :
    ∫ ω, X ω ^ 2 ∂P = (r : ℝ) ^ 2 + r := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ x ^ 2), hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_sq_map_cast_poissonMeasure]

grind_pattern integral_sq_map_cast_poissonMeasure =>
  HasLaw X Po(ℝ, r) P, ∫ ω, X ω ^ 2 ∂P

/-- The moment-generating function of a Poisson random variable. -/
theorem mgf_map_cast_poissonMeasure (hX : HasLaw X Po(ℝ, r) P) :
    mgf X P = fun t ↦ Real.exp ((r : ℝ) * (Real.exp t - 1)) := by
  funext t
  rw [← mgf_id_map hX.aemeasurable, hX.map_eq]
  exact congrFun (TauCeti.Probability.mgf_id_map_cast_poissonMeasure r) t

grind_pattern mgf_map_cast_poissonMeasure => HasLaw X Po(ℝ, r) P, mgf X P

/-- The complex moment-generating function of a Poisson random variable of rate `r` is
`z ↦ exp (r * (exp z - 1))`. -/
theorem complexMGF_map_cast_poissonMeasure (hX : HasLaw X Po(ℝ, r) P) :
    complexMGF X P = fun z ↦ Complex.exp ((r : ℝ) * (Complex.exp z - 1)) := by
  rw [← complexMGF_id_map hX.aemeasurable, hX.map_eq]
  exact TauCeti.Probability.complexMGF_id_map_cast_poissonMeasure r

grind_pattern complexMGF_map_cast_poissonMeasure => HasLaw X Po(ℝ, r) P, complexMGF X P

/-- The cumulant-generating function of a Poisson random variable. -/
theorem cgf_map_cast_poissonMeasure (hX : HasLaw X Po(ℝ, r) P) :
    cgf X P = fun t ↦ (r : ℝ) * (Real.exp t - 1) :=
  calc
    cgf X P = cgf id (P.map X) := by
      unfold cgf
      rw [mgf_id_map hX.aemeasurable]
    _ = cgf id Po(ℝ, r) := by rw [hX.map_eq]
    _ = _ := TauCeti.Probability.cgf_id_map_cast_poissonMeasure r

grind_pattern cgf_map_cast_poissonMeasure => HasLaw X Po(ℝ, r) P, cgf X P

/-- The characteristic function of a Poisson random variable. -/
theorem charFun_map_cast_poissonMeasure (hX : HasLaw X Po(ℝ, r) P) :
    charFun (P.map X) = fun (t : ℝ) ↦
      Complex.exp (r * (Complex.exp (t * Complex.I) - 1)) := by
  rw [hX.map_eq]
  funext t
  rw [ProbabilityTheory.charFun_map_cast_poissonMeasure]

grind_pattern charFun_map_cast_poissonMeasure =>
  HasLaw X Po(ℝ, r) P, charFun (P.map X)

/-- A real random variable with Poisson law has centered second moment equal to the rate. -/
theorem integral_sub_sq_map_cast_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {r : ℝ≥0} (hX : HasLaw X Po(ℝ, r) P) :
    ∫ ω, (X ω - r) ^ 2 ∂P = r := by
  have h := TauCeti.Probability.variance_of_hasLaw_map_cast_poissonMeasure hX
  rwa [variance_eq_integral hX.aemeasurable,
    TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure hX] at h

end ProbabilityTheory.HasLaw

namespace ProbabilityTheory

/-- If `M` and `N` are natural-valued processes with independent paths, almost surely ordered at
the times `s` and `t`, whose increments from `s` to `t` are Poisson of parameters `a` and `b`, then
the increment of `M + N` from `s` to `t` is Poisson of parameter `a + b`. -/
theorem IndepFun.hasLaw_add_sub_add_poissonMeasure {T Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {M N : T → Ω → ℕ} {a b : ℝ≥0} {s t : T}
    (hMN : IndepFun (fun ω t ↦ M t ω) (fun ω t ↦ N t ω) P)
    (hMmono : ∀ᵐ ω ∂P, M s ω ≤ M t ω) (hNmono : ∀ᵐ ω ∂P, N s ω ≤ N t ω)
    (hM : HasLaw (fun ω ↦ M t ω - M s ω) Po(a) P)
    (hN : HasLaw (fun ω ↦ N t ω - N s ω) Po(b) P) :
    HasLaw (fun ω ↦ (M t ω + N t ω) - (M s ω + N s ω)) Po(a + b) P := by
  have hsub : Measurable fun f : T → ℕ ↦ f t - f s :=
    (measurable_pi_apply t).sub (measurable_pi_apply s)
  refine ((hMN.comp hsub hsub).hasLaw_add_poissonMeasure hM hN).congr ?_
  filter_upwards [hMmono, hNmono] with ω h₁ h₂
  simp only [Pi.add_apply, Function.comp_apply]
  omega

end ProbabilityTheory

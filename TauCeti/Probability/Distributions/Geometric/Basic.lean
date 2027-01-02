/-
Copyright (c) 2026 Tau Ceti Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import TauCeti.Probability.GeneratingFunction

import TauCeti.Probability.Distributions.NegativeBinomial.Transforms
import TauCeti.Topology.UnitInterval.Half

/-!
# Elementary theory of the geometric distribution

This file develops moments and transforms of Mathlib's geometric measure, using the convention
that the random variable counts failures before the first success.  It also records its cumulative
mass and memoryless tail identity.  Mathlib totalizes the zero-success parameter by
`geometricMeasure 0 = Measure.dirac 0`; the boundary formulas are stated separately.  The
hypotheses `p ≠ 0` below only exclude that totalized boundary: they still admit the degenerate
endpoint `p = 1`, where the law is Dirac at zero and the formulas below specialize to the constant
random variable `0`.

For `p ≠ 0` the geometric law is the negative-binomial law of shape one
(`geometricMeasure_eq_negativeBinomialMeasure_one`), so its transforms and moments are
specializations of the negative-binomial ones.

## Main results

* `pgf_geometricMeasure_eq_one_sub` and `pgf_geometricMeasure_eq_inv` evaluate the generating
  function on the full closed interval, including the zero-parameter law.

* `geometricMeasure_singleton_eq_ofReal_mul_pow` writes the singleton masses as a geometric
  sequence in `ℝ≥0∞`.
* `integral_id_map_cast_geometricMeasure` and `variance_id_map_cast_geometricMeasure` compute the
  mean and variance of the real cast of a geometric law.
  `integral_natCast_geometricMeasure` and `variance_natCast_geometricMeasure` are the mean and
  variance on the native carrier.
* `memLp_natCast_geometricMeasure` gives finite moments of every order on the native carrier.
* `integrableExpSet_id_map_cast_geometricMeasure` and `mgf_id_map_cast_geometricMeasure` give its
  exact moment-generating domain and moment-generating function.
* `integrable_pow_geometricMeasure_iff` and `pgf_geometricMeasure` give the exact
  probability-generating domain and probability-generating function on the native carrier.
  `lintegral_pow_geometricMeasure` is the generating function in `ℝ≥0∞`, at every point.
* `charFun_map_cast_geometricMeasure` computes its characteristic function.
* `geometricMeasure_real_Iic`, `geometricMeasure_real_Iio` and `geometricMeasure_memoryless` give
  the cumulative masses up to and strictly below a count, and the division-free memoryless
  identity, on the native carrier. `geometricMeasure_Ici` is the upper tail in `ℝ≥0∞`.
* `geometricMeasure_half_singleton` gives the masses `2^(-k-1)` of the law with parameter `½`.

## References

* N. L. Johnson, A. W. Kemp, S. Kotz, *Univariate Discrete Distributions*, 3rd ed.,
  Wiley, 2005, Chapter 5.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TauCeti

namespace Probability

variable {p : unitInterval}

/-- For a nonzero success probability, the geometric probability-generating-function integrand
is integrable exactly on the open interval determined by the geometric-series ratio. -/
theorem integrable_pow_geometricMeasure_iff (hp : p ≠ 0) (t : ℝ) :
    Integrable (fun n : ℕ => t ^ n) (geometricMeasure p) ↔
      |(1 - (p : ℝ)) * t| < 1 := by
  rw [geometricMeasure_eq_negativeBinomialMeasure_one p hp]
  exact integrable_pow_negativeBinomialMeasure_iff one_pos
    (unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)) p.property.2 t

/-- The probability-generating function of a geometric distribution with nonzero parameter, on its
exact integrability domain.  The boundary case `p = 1`, whose law is a Dirac mass at zero, is
included. -/
theorem pgf_geometricMeasure (hp : p ≠ 0) {t : ℝ}
    (ht : |(1 - (p : ℝ)) * t| < 1) :
    pgf id (geometricMeasure p) t = (p : ℝ) / (1 - (1 - (p : ℝ)) * t) := by
  rw [geometricMeasure_eq_negativeBinomialMeasure_one p hp,
    pgf_negativeBinomialMeasure one_pos
      (unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)) p.property.2 ht]
  exact Real.rpow_one _

/-- The exponential integrand for the cast geometric law is integrable exactly below the pole of
its geometric series. -/
theorem integrable_exp_mul_id_map_cast_geometricMeasure_iff (hp : p ≠ 0) (t : ℝ) :
    Integrable (fun x : ℝ ↦ exp (t * x))
        ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) ↔
      (1 - (p : ℝ)) * exp t < 1 := by
  rw [geometricMeasure_eq_negativeBinomialMeasure_one p hp]
  exact integrable_exp_mul_id_map_cast_negativeBinomialMeasure_iff one_pos
    (unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)) t

/-- The exact moment-generating domain of the real cast of a nonzero-parameter geometric law. -/
theorem integrableExpSet_id_map_cast_geometricMeasure (hp : p ≠ 0) :
    integrableExpSet id ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) =
      {t | (1 - (p : ℝ)) * exp t < 1} := by
  rw [geometricMeasure_eq_negativeBinomialMeasure_one p hp]
  exact integrableExpSet_id_map_cast_negativeBinomialMeasure one_pos
    (unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp))

/-- The moment-generating function of the real cast of a nonzero-parameter geometric law. -/
theorem mgf_id_map_cast_geometricMeasure (hp : p ≠ 0)
    (ht : (1 - (p : ℝ)) * exp t < 1) :
    mgf id ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) t =
      (p : ℝ) / (1 - (1 - (p : ℝ)) * exp t) := by
  rw [geometricMeasure_eq_negativeBinomialMeasure_one p hp,
    mgf_id_map_cast_negativeBinomialMeasure zero_le_one
      (unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)) p.property.2 ht]
  exact Real.rpow_one _

/-- At success probability zero, Mathlib's totalized geometric law is Dirac at zero. -/
theorem geometricMeasure_zero : geometricMeasure (0 : unitInterval) = Measure.dirac 0 := by
  simp [geometricMeasure]

/-- The moment-generating function at the zero parameter is identically one. -/
@[simp] theorem mgf_id_map_cast_geometricMeasure_zero (t : ℝ) :
    mgf id ((geometricMeasure (0 : unitInterval)).map (Nat.cast : ℕ → ℝ)) t = 1 := by
  rw [geometricMeasure_zero, Measure.map_dirac' (by fun_prop)]
  norm_num
  rw [mgf_dirac']
  simp

/-- The cumulant-generating function at the zero parameter is identically zero. -/
@[simp] theorem cgf_id_map_cast_geometricMeasure_zero (t : ℝ) :
    cgf id ((geometricMeasure (0 : unitInterval)).map (Nat.cast : ℕ → ℝ)) t = 0 := by
  rw [cgf, mgf_id_map_cast_geometricMeasure_zero]
  simp

/-- The cumulant-generating function of the real cast of a geometric law, for
`(1 - p) * exp t < 1`. For `p ≠ 0` this is the exact moment-generating domain; at `p = 0` both sides
are zero, and `cgf_id_map_cast_geometricMeasure_zero` covers every `t`. -/
theorem cgf_id_map_cast_geometricMeasure (ht : (1 - (p : ℝ)) * exp t < 1) :
    cgf id ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) t =
      log ((p : ℝ) / (1 - (1 - (p : ℝ)) * exp t)) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [cgf_id_map_cast_geometricMeasure_zero]
  rw [cgf, mgf_id_map_cast_geometricMeasure hp ht]

/-- At success probability one, the geometric law is concentrated at zero. -/
@[simp]
theorem geometricMeasure_one : geometricMeasure (1 : unitInterval) = Measure.dirac 0 := by
  apply Measure.ext_of_singleton
  intro n
  rw [geometricMeasure_singleton (by norm_num), Measure.dirac_apply]
  cases n <;> simp

/-- The inclusion of `ℕ` in the reals has finite moments of every order under a geometric law,
including at the totalized zero parameter. -/
theorem memLp_natCast_geometricMeasure (q : ℝ≥0) :
    MemLp (Nat.cast : ℕ → ℝ) q (geometricMeasure p) := by
  refine (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).1 ?_
  by_cases hp : p = 0
  · subst p
    rw [geometricMeasure_zero, Measure.map_dirac' (by fun_prop)]
    exact memLp_dirac (by simp)
  · rw [geometricMeasure_eq_negativeBinomialMeasure_one p hp]
    exact memLp_id_map_cast_negativeBinomialMeasure q

/-- The real cast of a geometric random variable is integrable, including at the totalized
zero parameter. -/
theorem integrable_cast_geometricMeasure :
    Integrable (Nat.cast : ℕ → ℝ) (geometricMeasure p) :=
  memLp_one_iff_integrable.1 (mod_cast memLp_natCast_geometricMeasure 1)

/-- The mean of the real cast of a geometric law. -/
theorem integral_id_map_cast_geometricMeasure :
    ∫ x, x ∂((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) =
      (1 - (p : ℝ)) / (p : ℝ) := by
  by_cases hp : p = 0
  · subst p
    norm_num [geometricMeasure]
  · rw [geometricMeasure_eq_negativeBinomialMeasure_one p hp,
      integral_id_map_cast_negativeBinomialMeasure zero_le_one
        (unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)) p.property.2, one_mul]

/-- The mean of the inclusion of `ℕ` in the reals under a geometric law. At the parameter `0`, at
which the law is the point mass at `0`, both sides are `0`. -/
theorem integral_natCast_geometricMeasure :
    ∫ k, (k : ℝ) ∂geometricMeasure p = (1 - (p : ℝ)) / p := by
  rw [← integral_id_map_cast_geometricMeasure,
    integral_map (φ := (Nat.cast : ℕ → ℝ)) (f := fun x ↦ x) (by fun_prop) (by fun_prop)]

/-- The nonnegative extended integral of a geometric failure count equals its mean. -/
theorem lintegral_cast_geometricMeasure (p : unitInterval) :
    ∫⁻ n, (n : ℝ≥0∞) ∂geometricMeasure p = ENNReal.ofReal ((1 - (p : ℝ)) / p) := by
  rw [← integral_natCast_geometricMeasure,
    ofReal_integral_eq_lintegral_ofReal integrable_cast_geometricMeasure
      (.of_forall fun n ↦ Nat.cast_nonneg n)]
  simp

/-- At a nonzero parameter, the singleton masses form a geometric sequence in `ℝ≥0∞`, of first term
`p` and ratio `1 - p`. -/
theorem geometricMeasure_singleton_eq_ofReal_mul_pow (hp : p ≠ 0) (k : ℕ) :
    geometricMeasure p {k} = ENNReal.ofReal p * ENNReal.ofReal (1 - (p : ℝ)) ^ k := by
  have hq : 0 ≤ 1 - (p : ℝ) := sub_nonneg.2 p.property.2
  rw [geometricMeasure_singleton hp, ENNReal.ofReal_mul (pow_nonneg hq k), ENNReal.ofReal_pow hq,
    mul_comm]

/-- The generating function of a geometric failure count in `ℝ≥0∞`, at every `r`. It is infinite
exactly when `r * (1 - p) ≥ 1`, where the difference below is truncated to `0`. -/
theorem lintegral_pow_geometricMeasure (hp : p ≠ 0) (r : ℝ≥0∞) :
    ∫⁻ n, r ^ n ∂geometricMeasure p =
      ENNReal.ofReal p * (1 - r * ENNReal.ofReal (1 - (p : ℝ)))⁻¹ := by
  rw [lintegral_countable']
  simp_rw [geometricMeasure_singleton_eq_ofReal_mul_pow hp, mul_left_comm _ (ENNReal.ofReal p),
    ← mul_pow]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- At a parameter other than `0` and `1`, no number has full mass under the geometric law. At the
parameters `0` and `1` the law is the Dirac mass at `0`. -/
theorem geometricMeasure_singleton_ne_one (hp : p ≠ 0) (hp1 : p ≠ 1) (k : ℕ) :
    geometricMeasure p {k} ≠ 1 := by
  rw [geometricMeasure_singleton_eq_ofReal_mul_pow hp]
  have hlt : ENNReal.ofReal p < 1 := ENNReal.ofReal_lt_one.2 (unitInterval.lt_one_iff_ne_one.2 hp1)
  have hle : ENNReal.ofReal (1 - (p : ℝ)) ≤ 1 :=
    ENNReal.ofReal_le_one.2 (sub_le_self 1 p.property.1)
  exact ((mul_le_of_le_one_right' (pow_le_one hle k)).trans_lt hlt).ne

/-- At a nonzero parameter, each successive singleton mass is the preceding mass
multiplied by the failure probability. -/
theorem geometricMeasure_singleton_succ (hp : p ≠ 0) (n : ℕ) :
    geometricMeasure p {n + 1} = ENNReal.ofReal (1 - (p : ℝ)) * geometricMeasure p {n} := by
  simp only [geometricMeasure_singleton hp, ← ENNReal.ofReal_mul (sub_nonneg.mpr p.property.2)]
  congr 1
  ring

/-- The geometric law with parameter `½` has mass `2^(-k-1)` at `k`. -/
theorem geometricMeasure_half_singleton (k : ℕ) :
    geometricMeasure unitInterval.half {k} = 2⁻¹ ^ (k + 1) := by
  rw [geometricMeasure_singleton unitInterval.half_ne_zero]
  have : (1 - (unitInterval.half : ℝ)) ^ k * (unitInterval.half : ℝ) = (2⁻¹ : ℝ) ^ (k + 1) := by
    simp only [unitInterval.coe_half, pow_succ]
    norm_num
  rw [this, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]

/-- The expected excess above a natural threshold for a geometric number of failures is the
mean multiplied by the probability of reaching that threshold. -/
theorem lintegral_sub_geometricMeasure (p : unitInterval) (N : ℕ) :
    ∫⁻ n, ((n - N : ℕ) : ℝ≥0∞) ∂geometricMeasure p =
      ENNReal.ofReal (1 - (p : ℝ)) ^ N * ENNReal.ofReal ((1 - (p : ℝ)) / p) := by
  by_cases hp : p = 0
  · subst p
    simp [geometricMeasure_zero]
  induction N with
  | zero => simpa using lintegral_cast_geometricMeasure p
  | succ N ih =>
    rw [pow_succ', mul_assoc, ← ih, lintegral_countable', lintegral_countable',
      ← ENNReal.tsum_mul_left]
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    simp only [Nat.zero_sub, Nat.cast_zero, zero_mul, zero_add]
    apply tsum_congr
    intro n
    rw [Nat.succ_sub_succ_eq_sub, geometricMeasure_singleton_succ hp]
    ac_rfl

/-- The variance of the real cast of a geometric law. -/
theorem variance_id_map_cast_geometricMeasure :
    variance id ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) =
      (1 - (p : ℝ)) / (p : ℝ) ^ 2 := by
  by_cases hp : p = 0
  · subst p
    norm_num [geometricMeasure]
  · rw [geometricMeasure_eq_negativeBinomialMeasure_one p hp,
      variance_id_map_cast_negativeBinomialMeasure zero_le_one
        (unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)) p.property.2, one_mul]

/-- The variance of the inclusion of `ℕ` in the reals under a geometric law. At the parameter `0`,
at which the law is the point mass at `0`, both sides are `0`. -/
theorem variance_natCast_geometricMeasure :
    Var[fun k : ℕ ↦ (k : ℝ); geometricMeasure p] = (1 - (p : ℝ)) / (p : ℝ) ^ 2 := by
  rw [← variance_id_map_cast_geometricMeasure, variance_map aemeasurable_id .of_discrete,
    Function.id_comp]

/-- The characteristic function of the real cast of a nonzero-parameter geometric law. -/
theorem charFun_map_cast_geometricMeasure (hp : p ≠ 0) (t : ℝ) :
    charFun ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) t =
      (p : ℂ) / (1 - (1 - (p : ℂ)) * Complex.exp (Complex.I * t)) := by
  rw [geometricMeasure_eq_negativeBinomialMeasure_one p hp,
    charFun_map_cast_negativeBinomialMeasure zero_le_one
      (unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)) p.property.2,
    Complex.ofReal_one, Complex.cpow_one]

/-- The cumulative mass strictly below `n` of a nonzero-parameter geometric law on its native
carrier. -/
theorem geometricMeasure_real_Iio (hp : p ≠ 0) (n : ℕ) :
    (geometricMeasure p).real {k | k < n} = 1 - (1 - (p : ℝ)) ^ n := by
  have hset : {k : ℕ | k < n} = (Finset.range n : Set ℕ) := by ext k; simp
  rw [hset, ← sum_measureReal_singleton]
  simp_rw [geometricMeasure_real_singleton hp]
  rw [← Finset.sum_mul]
  calc
    (∑ i ∈ Finset.range n, (1 - (p : ℝ)) ^ i) * (p : ℝ) =
        (∑ i ∈ Finset.range n, (1 - (p : ℝ)) ^ i) * (1 - (1 - (p : ℝ))) := by ring
    _ = 1 - (1 - (p : ℝ)) ^ n := geom_sum_mul_of_le_one (sub_le_self 1 p.property.1) n

/-- The cumulative mass of a nonzero-parameter geometric law on its native carrier. -/
theorem geometricMeasure_real_Iic (hp : p ≠ 0) (n : ℕ) :
    (geometricMeasure p).real {k | k ≤ n} = 1 - (1 - (p : ℝ)) ^ (n + 1) := by
  have hset : {k : ℕ | k ≤ n} = {k | k < n + 1} := by ext k; simp
  rw [hset, geometricMeasure_real_Iio hp]

/-- The upper-tail mass of a nonzero-parameter geometric law on its native carrier. -/
theorem geometricMeasure_real_Ici (hp : p ≠ 0) (n : ℕ) :
    (geometricMeasure p).real {k | n ≤ k} = (1 - (p : ℝ)) ^ n := by
  have hcompl : {k : ℕ | n ≤ k} = {k : ℕ | k < n}ᶜ := by ext k; simp
  rw [hcompl, probReal_compl_eq_one_sub .of_discrete, geometricMeasure_real_Iio hp]
  ring

/-- The upper-tail mass in `ℝ≥0∞` of a nonzero-parameter geometric law on its native carrier. -/
theorem geometricMeasure_Ici (hp : p ≠ 0) (n : ℕ) :
    geometricMeasure p {k | n ≤ k} = (1 - ENNReal.ofReal p) ^ n := by
  rw [← ofReal_measureReal, geometricMeasure_real_Ici hp,
    ENNReal.ofReal_pow (sub_nonneg.mpr p.property.2),
    ENNReal.ofReal_sub 1 p.property.1, ENNReal.ofReal_one]

/-- For nonzero success probability, the number of trials up to and including the first
success exceeds `k` exactly when the first `k` trials fail. -/
theorem geometricMeasure_map_cast_succ_Ioi (hp : p ≠ 0) (k : ℕ) :
    (geometricMeasure p).map (fun n : ℕ => ((n + 1 : ℕ) : ℕ∞)) (Ioi (k : ℕ∞)) =
      (1 - ENNReal.ofReal p) ^ k := by
  have hpre : (fun n : ℕ => ((n + 1 : ℕ) : ℕ∞)) ⁻¹' Ioi (k : ℕ∞) = {n | k ≤ n} := by
    ext
    simp only [mem_preimage, mem_Ioi, Nat.cast_lt, Nat.lt_succ_iff, mem_ofPred_eq]
  rw [Measure.map_apply (measurable_of_countable _) .of_discrete, hpre, geometricMeasure_Ici hp]

/-- The geometric law is memoryless for every parameter: the mass of the tail beyond `n + m`
is the product of the masses of the tails beyond `n` and beyond `m`. -/
theorem geometricMeasure_memoryless (p : unitInterval) (n m : ℕ) :
    (geometricMeasure p).real {k | n + m ≤ k} =
      (geometricMeasure p).real {k | n ≤ k} * (geometricMeasure p).real {k | m ≤ k} := by
  by_cases hp : p = 0
  · subst p
    rcases n with _ | n <;> rcases m with _ | m <;>
      simp [geometricMeasure, measureReal_def]
  · rw [geometricMeasure_real_Ici hp, geometricMeasure_real_Ici hp,
      geometricMeasure_real_Ici hp, pow_add]

/-- Conditional form of geometric memorylessness, stated only when the conditioning tail has
nonzero mass. -/
theorem geometricMeasure_cond_Ici (p : unitInterval) (n m : ℕ)
    (hn : geometricMeasure p {k | n ≤ k} ≠ 0) :
    (ProbabilityTheory.cond (geometricMeasure p) {k | n ≤ k}).real {k | n + m ≤ k} =
      (geometricMeasure p).real {k | m ≤ k} := by
  by_cases hp : p = 0
  · subst p
    rcases n with _ | n
    · simp [geometricMeasure]
    · simp [geometricMeasure] at hn
  · rw [measureReal_def,
      cond_apply (MeasurableSet.of_discrete : MeasurableSet {k : ℕ | n ≤ k}),
      ENNReal.toReal_mul, ENNReal.toReal_inv]
    have hinter : {k : ℕ | n ≤ k} ∩ {k | n + m ≤ k} = {k | n + m ≤ k} := by
      ext k
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      omega
    rw [hinter, ← measureReal_def, ← measureReal_def, geometricMeasure_real_Ici hp,
      geometricMeasure_real_Ici hp, geometricMeasure_real_Ici hp, pow_add]
    have hn' : (1 - (p : ℝ)) ^ n ≠ 0 := by
      rw [← geometricMeasure_real_Ici hp]
      exact (measureReal_ne_zero_iff (μ := geometricMeasure p) (s := {k | n ≤ k})).2 hn
    field_simp

/-- At the zero parameter, Mathlib's geometric distribution is a Dirac mass at zero, so its
probability-generating function is identically one. -/
@[simp]
theorem pgf_geometricMeasure_zero (t : ℝ) : pgf id (geometricMeasure 0) t = 1 := by
  rw [geometricMeasure_zero, pgf_def]
  simp

/-- The real cast of the zero-parameter geometric law has every exponential moment. -/
@[simp] theorem integrableExpSet_id_map_cast_geometricMeasure_zero :
    integrableExpSet id
      ((geometricMeasure (0 : unitInterval)).map (Nat.cast : ℕ → ℝ)) = Set.univ := by
  rw [geometricMeasure_zero, Measure.map_dirac' (by fun_prop)]
  norm_num
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact integrable_dirac (by simp)

/-- The zero-parameter geometric law has mean zero after casting to the reals. -/
@[simp] theorem integral_id_map_cast_geometricMeasure_zero :
    ∫ x, x ∂((geometricMeasure (0 : unitInterval)).map (Nat.cast : ℕ → ℝ)) = 0 := by
  simpa using integral_id_map_cast_geometricMeasure (p := 0)

/-- The zero-parameter geometric law has variance zero after casting to the reals. -/
@[simp] theorem variance_id_map_cast_geometricMeasure_zero :
    variance id ((geometricMeasure (0 : unitInterval)).map (Nat.cast : ℕ → ℝ)) = 0 := by
  simpa using variance_id_map_cast_geometricMeasure (p := 0)

/-- The characteristic function at the zero parameter is identically one. -/
@[simp] theorem charFun_map_cast_geometricMeasure_zero (t : ℝ) :
    charFun ((geometricMeasure (0 : unitInterval)).map (Nat.cast : ℕ → ℝ)) t = 1 := by
  rw [geometricMeasure_zero, Measure.map_dirac' (by fun_prop)]
  norm_num

/-- The cumulative mass of the zero-parameter geometric law is one at every natural cutoff. -/
@[simp] theorem geometricMeasure_real_Iic_zero (n : ℕ) :
    (geometricMeasure (0 : unitInterval)).real {k | k ≤ n} = 1 := by
  rw [geometricMeasure_zero]
  rw [measureReal_def, Measure.dirac_apply_of_mem (by simp)]
  simp

/-- On `[-1, 1]`, the probability-generating function of `geometricMeasure p` has the
fractional-linear form `1 - m * (1 - s) / (1 + m * (1 - s))` with `m = (1 - p) / p`, for every `p`
in the unit interval (including `p = 0`, where `geometricMeasure 0 = dirac 0` and `m = 0`). -/
theorem pgf_geometricMeasure_eq_one_sub (p : unitInterval) {s : ℝ} (hs : |s| ≤ 1) :
    pgf id (geometricMeasure p) s =
      1 - ((1 - (p : ℝ)) / p) * (1 - s) / (1 + ((1 - (p : ℝ)) / p) * (1 - s)) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [pgf_geometricMeasure_zero]
  · have hp0 : 0 < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
    have hq0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr (unitInterval.le_one p)
    have ht : |(1 - (p : ℝ)) * s| < 1 := by
      rw [abs_mul, abs_of_nonneg hq0]
      calc (1 - (p : ℝ)) * |s| ≤ (1 - (p : ℝ)) * 1 := mul_le_mul_of_nonneg_left hs hq0
        _ < 1 := by linarith
    have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr (abs_le.mp hs).right
    have hden1 : 0 < 1 - (1 - (p : ℝ)) * s := by linarith [(abs_lt.mp ht).right]
    have hden2 : 0 < 1 + (1 - (p : ℝ)) / p * (1 - s) := by positivity
    rw [pgf_geometricMeasure hp ht]
    field_simp [hp0.ne', hden1.ne', hden2.ne']
    ring

/-- On `[-1, 1]`, the probability-generating function of `geometricMeasure p` equals
`(1 + ((1 - p) / p) * (1 - s))⁻¹`, for every `p` in the unit interval. -/
theorem pgf_geometricMeasure_eq_inv (p : unitInterval) {s : ℝ} (hs : |s| ≤ 1) :
    pgf id (geometricMeasure p) s = (1 + ((1 - (p : ℝ)) / p) * (1 - s))⁻¹ := by
  rw [pgf_geometricMeasure_eq_one_sub p hs]
  set x : ℝ := (1 - (p : ℝ)) / p * (1 - s)
  have hden : 0 < 1 + x := by
    have : 0 ≤ x := mul_nonneg
      (div_nonneg (sub_nonneg.mpr (unitInterval.le_one p)) (unitInterval.nonneg p))
      (sub_nonneg.mpr (abs_le.mp hs).right)
    linarith
  field_simp [hden.ne']
  ring

end Probability

end TauCeti

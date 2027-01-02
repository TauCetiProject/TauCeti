/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.GeneratingFunction
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Support

/-!
# Elementary theory of the binomial distribution

This file develops the moments, transforms, convolution law, and independent-sum
characterization of Mathlib's binomial measure.  The native law remains
`ProbabilityTheory.binomial n p` on `ℕ`; real-valued moments and transforms use its cast pushforward
`Bin(ℝ, n, p)`. Its variance is `n * p * (1 - p)`.

## Main results

* `TauCeti.Probability.pgf_binomial` computes the probability-generating function on the native
  carrier;
* `TauCeti.Probability.continuous_integral_binomial` and
  `TauCeti.Probability.integrable_integral_binomial` prove continuity and finite-measure
  integrability of parameter-dependent binomial expectations;
* `TauCeti.Probability.integral_natCast_binomial` computes the mean `p n` on the native carrier, and
  `TauCeti.Probability.integral_mul_natCast_add_const_binomial` the mean of an affine function;
* `TauCeti.Probability.variance_id_map_cast_binomial` computes the variance of the cast law;
* `TauCeti.Probability.integral_sq_id_map_cast_binomial` computes its second raw moment;
* `TauCeti.Probability.integrableExpSet_binomial` and
  `TauCeti.Probability.integrableExpSet_map_cast_binomial` identify the exact
  exponential-integrability domains of the native and cast laws;
* `TauCeti.Probability.mgf_id_map_cast_binomial` and
  `TauCeti.Probability.cgf_id_map_cast_binomial` compute its moment and cumulant generating
  functions;
* `TauCeti.Probability.charFun_map_cast_binomial` computes its characteristic function;
* `TauCeti.Probability.binomial_zero_right` and `TauCeti.Probability.binomial_one_right` identify
  the degenerate laws `Bin(n, 0) = δ₀` and `Bin(n, 1) = δₙ`;
* `TauCeti.Probability.map_cast_binomial_one_eq_bernoulliMeasure` identifies the single-trial cast
  binomial law `Bin(R, 1, p)` with `Ber((1 : R), 0, p)`;
* `TauCeti.Probability.binomial_singleton_eq_toNNReal`: the mass of `Bin(n, p)` at `k`, as a
  product in `[0, ∞]`;
* `TauCeti.Probability.binomial_singleton_eq_one_iff`: `Bin(n, p)` is the point mass at `k`
  exactly when `k = 0` and `n = 0` or `p = 0`, or `k = n` and `p = 1`, and
  `TauCeti.Probability.binomial_singleton_eq_one_iff_of_ne_zero` is its case `k ≠ 0`;
* `TauCeti.Probability.binomial_half_real_singleton`: the fair binomial law `Bin(n, 1/2)` gives
  mass `C(n, k) / 2ⁿ` to `k`;
* `TauCeti.Probability.hasSum_binomial_real_singleton`: the masses `Bin(n, p) {k}` for fixed `k` and
  `p > 0`, summed over all `n`, add up to `1 / p`, so that
  `Finset.sum_binomial_real_singleton_le_inv` bounds their sum over a finite set of `n`;
* `TauCeti.Probability.binomial_real_abs_sub_ge_le_div_sq` is Chebyshev's inequality for the
  binomial law;
* `TauCeti.Probability.binomial_conv_binomial` proves additivity of the native binomial laws;
* `TauCeti.Probability.binomial_add_one` and `TauCeti.Probability.binomial_add_one_real_apply`
  give Pascal's rule: `Bin(n + 1, p)` is the mixture of `Bin(n, p).map (· + 1)` with weight `p`
  and of `Bin(n, p)` with weight `1 - p`;
* `TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli` identifies a finite sum of independent
  Bernoulli variables with a binomial law.
* `TauCeti.Probability.hasLaw_sum_pi_bernoulliMeasure` gives the law `Bin(n, p)` of the sum of
  the coordinates of the product of `n` Bernoulli laws.
* `TauCeti.Probability.map_sum_range_infinitePi_bernoulliMeasure` gives the law `Bin(n, p)` of the
  sum of the first `n` coordinates of the product of countably many Bernoulli laws.
* `ProbabilityTheory.HasLaw.pgf_binomial` computes the probability-generating function of a
  natural-valued binomial random variable;
* `ProbabilityTheory.HasLaw.integral_sq_map_cast_binomial` gives the second raw moment;
* `ProbabilityTheory.HasLaw.integrableExpSet_map_cast_binomial` gives the exact exponential
  domain;
* `ProbabilityTheory.HasLaw.mgf_map_cast_binomial` and
  `ProbabilityTheory.HasLaw.cgf_map_cast_binomial` compute the real exponential transforms.

## References

* N. L. Johnson, A. W. Kemp, S. Kotz, *Univariate Discrete Distributions*, 3rd ed., Wiley,
  2005, Chapter 3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

namespace TauCeti

namespace Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The probability-generating function of a binomial distribution. -/
@[simp]
theorem pgf_binomial (n : ℕ) (p : unitInterval) (t : ℝ) :
    pgf id (binomial n p) t = (1 - (p : ℝ) + (p : ℝ) * t) ^ n := by
  -- `add_pow` attaches the binomial weights to its first summand.
  have hbase : 1 - (p : ℝ) + (p : ℝ) * t = (p : ℝ) * t + (1 - (p : ℝ)) := add_comm _ _
  rw [pgf_def, integral_binomial, ← Nat.range_succ_eq_Iic, hbase, add_pow]
  simp only [smul_eq_mul, id_eq]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- If `f · k : unitInterval → E` is continuous for every `k ≤ n`, then the binomial expectation
`p ↦ ∫ k, f p k ∂Bin(n, p)` is continuous on `unitInterval`. -/
theorem continuous_integral_binomial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) {f : unitInterval → ℕ → E}
    (hf : ∀ k ≤ n, Continuous fun p ↦ f p k) :
    Continuous fun p : unitInterval ↦ ∫ k, f p k ∂Bin(n, p) := by
  by_cases hE : CompleteSpace E; swap
  · simpa [integral_of_not_completeSpace hE] using continuous_const
  simp_rw [integral_binomial]
  refine continuous_finsetSum _ fun k hk ↦ Continuous.smul ?_ (hf k (Finset.mem_Iic.1 hk))
  fun_prop

/-- If `f · k : unitInterval → E` is continuous for every `k ≤ n`, then the binomial expectation
`p ↦ ∫ k, f p k ∂Bin(n, p)` is integrable against every finite measure on `unitInterval`. -/
theorem integrable_integral_binomial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) {f : unitInterval → ℕ → E}
    (hf : ∀ k ≤ n, Continuous fun p ↦ f p k) (π : Measure unitInterval) [IsFiniteMeasure π] :
    Integrable (fun p : unitInterval ↦ ∫ k, f p k ∂Bin(n, p)) π :=
  (continuous_integral_binomial n hf).integrable_of_compactSpace

/-- Every real observable of a native binomial law has full exponential-integrability domain. -/
@[simp]
theorem integrableExpSet_binomial (X : ℕ → ℝ) (n : ℕ) (p : unitInterval) :
    integrableExpSet X Bin(n, p) = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ integrable_binomial _

/-- Every real observable of a cast binomial law has full exponential-integrability domain. -/
@[simp]
theorem integrableExpSet_map_cast_binomial {R : Type*} [MeasurableSpace R]
    [AddMonoidWithOne R] [MeasurableSingletonClass R] (X : R → ℝ) (n : ℕ)
    (p : unitInterval) : integrableExpSet X Bin(R, n, p) = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ integrable_map_cast_binomial _

/-- The moment generating function of the real-valued binomial law. -/
theorem mgf_id_map_cast_binomial (n : ℕ) (p : unitInterval) (t : ℝ) :
    mgf id Bin(ℝ, n, p) t = (1 - (p : ℝ) + (p : ℝ) * Real.exp t) ^ n := by
  rw [mgf_id_map_natCast, pgf_binomial]

/-- The cumulant generating function of the real-valued binomial law. -/
theorem cgf_id_map_cast_binomial (n : ℕ) (p : unitInterval) (t : ℝ) :
    cgf id Bin(ℝ, n, p) t =
      Real.log ((1 - (p : ℝ) + (p : ℝ) * Real.exp t) ^ n) := by
  rw [cgf, mgf_id_map_cast_binomial]

private theorem charFun_map_cast_binomial_aux (n : ℕ) (p : unitInterval) (t : ℝ) :
    charFun Bin(ℝ, n, p) t =
      ∑ k ∈ Finset.Iic n, (n.choose k : ℂ) * (p : ℂ) ^ k * (1 - p : ℂ) ^ (n - k) *
        Complex.exp (((k : ℝ) * t) * Complex.I) := by
  rw [charFun_apply, integral_map_cast_binomial]
  simp only [Real.inner_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.real_smul]
  push_cast
  ring

/-- The characteristic function of the real-valued binomial law. -/
theorem charFun_map_cast_binomial (n : ℕ) (p : unitInterval) (t : ℝ) :
    charFun Bin(ℝ, n, p) t =
      (1 - (p : ℂ) + (p : ℂ) * Complex.exp (Complex.I * t)) ^ n := by
  rw [charFun_map_cast_binomial_aux, ← n.range_succ_eq_Iic]
  calc
    _ = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) *
        ((p : ℂ) * Complex.exp (Complex.I * t)) ^ k * (1 - p : ℂ) ^ (n - k) := by
      apply Finset.sum_congr rfl
      intro k _
      have hexp : Complex.exp (((k : ℝ) * t) * Complex.I) =
          Complex.exp (Complex.I * t) ^ k := by
        rw [← Complex.exp_natCast_mul]
        congr 1
        push_cast
        ring
      rw [hexp, mul_pow]
      ring
    _ = ((p : ℂ) * Complex.exp (Complex.I * t) + (1 - p : ℂ)) ^ n := by
      simpa only [Nat.cast_choose, nsmul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using
        (add_pow ((p : ℂ) * Complex.exp (Complex.I * t)) (1 - p : ℂ) n).symm
    _ = (1 - (p : ℂ) + (p : ℂ) * Complex.exp (Complex.I * t)) ^ n := by ring

private theorem map_cast_binomial_conv_real (n m : ℕ) (p : unitInterval) :
    Bin(ℝ, n, p) ∗ Bin(ℝ, m, p) = Bin(ℝ, n + m, p) := by
  apply Measure.ext_of_charFun
  ext t
  simp only [charFun_conv, charFun_map_cast_binomial, ← pow_add]

/-- With success probability `0`, no trial succeeds: `Bin(n, 0)` is the point mass at `0`. -/
@[simp]
theorem binomial_zero_right (n : ℕ) : Bin(n, 0) = Measure.dirac 0 := by
  simp [binomial]

/-- With success probability `1`, every trial succeeds: `Bin(n, 1)` is the point mass at `n`. -/
@[simp]
theorem binomial_one_right (n : ℕ) : Bin(n, 1) = Measure.dirac n := by
  simp [binomial, Set.ncard_Iio_nat]

/-- A cast binomial law with a single trial is the cast Bernoulli law `Ber(1, 0, p)`. -/
theorem map_cast_binomial_one_eq_bernoulliMeasure {R : Type*} [MeasurableSpace R]
    [AddMonoidWithOne R] (p : unitInterval) :
    Bin(R, 1, p) = Ber((1 : R), 0, p) := by
  rw [binomial_one_eq_bernoulliMeasure, map_bernoulliMeasure' _ _ .of_discrete,
    Nat.cast_one, Nat.cast_zero]

/-- The mass of `Bin(n, p)` at `k`, as a product in `[0, ∞]`. Mathlib's
`ProbabilityTheory.binomial_singleton` has the same value as the `ENNReal.ofReal` of a real
product. -/
theorem binomial_singleton_eq_toNNReal (n k : ℕ) (p : unitInterval) :
    Bin(n, p) {k} = (n.choose k : ℝ≥0∞) * (unitInterval.toNNReal p : ℝ≥0∞) ^ k *
      (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ (n - k) := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness), ← measureReal_def,
    binomial_real_singleton]
  simp

/-- The binomial law `Bin(n, p)` is the point mass at `k` exactly when `k = 0` and either `n = 0`
or `p = 0`, or when `k = n` and `p = 1`. -/
@[simp]
theorem binomial_singleton_eq_one_iff {n k : ℕ} {p : unitInterval} :
    Bin(n, p) {k} = 1 ↔ (k = 0 ∧ (n = 0 ∨ p = 0)) ∨ (k = n ∧ p = 1) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [Pi.single_apply, eq_comm]
  rcases eq_or_ne p 1 with rfl | hp1
  · -- The first alternative `k = 0 ∧ n = 0` is a case of the second, `k = n`.
    rw [or_iff_right_of_imp fun ⟨hk, hn⟩ ↦ ⟨hk.trans (hn.resolve_right hp0).symm, rfl⟩,
      and_iff_left rfl]
    simp [Pi.single_apply, eq_comm]
  simp only [hp0, hp1, or_false, and_false]
  constructor
  · intro h
    -- Full mass at `k` makes `Bin(n, p)` the point mass at `k`, so it charges no `j ≠ k`.
    have hz : ∀ j ≠ k, Bin(n, p) {j} = 0 := fun j hj ↦ by
      rw [Measure.eq_dirac_of_measure_singleton_eq_one h]
      simp [hj.symm]
    -- Both `0` and `n` carry positive mass, so both are `k`.
    have h0 : 0 = k := by_contra fun hk ↦
      ((binomial_singleton_pos_iff n 0 p).2 ⟨n.zero_le, .inr rfl, .inl hp1⟩).ne' (hz 0 hk)
    have hn : n = k := by_contra fun hn ↦
      ((binomial_singleton_pos_iff n n p).2 ⟨le_rfl, .inl hp0, .inr rfl⟩).ne' (hz n hn)
    exact ⟨h0.symm, hn.trans h0.symm⟩
  · rintro ⟨rfl, rfl⟩
    simp [binomial_zero]

/-- For `k ≠ 0`, the binomial law `Bin(n, p)` is the point mass at `k` exactly when `n = k` and
`p = 1`. -/
theorem binomial_singleton_eq_one_iff_of_ne_zero {n k : ℕ} {p : unitInterval} (hk : k ≠ 0) :
    Bin(n, p) {k} = 1 ↔ n = k ∧ p = 1 := by
  simp [hk, eq_comm (a := k)]

/-- The convolution of two native binomial laws with the same success probability is binomial,
with the numbers of trials added. -/
theorem binomial_conv_binomial (n m : ℕ) (p : unitInterval) :
    Bin(n, p) ∗ Bin(m, p) = Bin(n + m, p) := by
  apply (MeasurableEmbedding.natCast (α := ℝ)).map_injective
  rw [← Nat.coe_castAddMonoidHom, Measure.map_conv_addMonoidHom _ (by fun_prop)]
  exact map_cast_binomial_conv_real n m p

/-- The fair binomial law `Bin(n, 1/2)` gives mass `C(n, k) / 2ⁿ` to `k`. This includes `k > n`,
where the binomial coefficient vanishes. -/
theorem binomial_half_real_singleton (n k : ℕ) :
    (binomial n unitInterval.half).real {k} = n.choose k / 2 ^ n := by
  rw [binomial_real_singleton, unitInterval.coe_half]
  rcases le_or_gt k n with hk | hk
  · rw [mul_assoc, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_cancel' hk,
      one_div, inv_pow, div_eq_mul_inv]
  · simp [Nat.choose_eq_zero_of_lt hk]

/-- For `p > 0`, the masses of `k` under the laws `Bin(n, p)`, summed over the number `n` of trials,
add up to `1 / p`: this is the expected number of `n` for which `n` trials give `k` successes. -/
theorem hasSum_binomial_real_singleton {p : unitInterval} (hp : 0 < p) (k : ℕ) :
    HasSum (fun n : ℕ ↦ Bin(n, p).real {k}) (p : ℝ)⁻¹ := by
  have hp0 : (0 : ℝ) < p := hp
  have hr : ‖(1 - p : ℝ)‖ < 1 := by
    rw [Real.norm_of_nonneg (sub_nonneg.2 (unitInterval.le_one p))]
    linarith
  have hsum := (hasSum_choose_mul_geometric_of_norm_lt_one k hr).mul_left ((p : ℝ) ^ k)
  have hval : (p : ℝ) ^ k * (1 / (1 - (1 - p : ℝ)) ^ (k + 1)) = (p : ℝ)⁻¹ := by
    rw [sub_sub_cancel, pow_succ]
    field_simp
  -- No mass is lost by starting at `n = k`.
  have hzero : ∑ n ∈ Finset.range k, Bin(n, p).real {k} = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hn)]
      simp
  rw [← hasSum_nat_add_iff' k, hzero, sub_zero, ← hval]
  refine hsum.congr_fun fun n ↦ ?_
  rw [binomial_real_singleton, Nat.add_sub_cancel]
  ring

/-- For `p > 0`, the masses of `k` under the laws `Bin(n, p)`, over any finite set of numbers `n` of
trials, add up to at most `1 / p`. -/
theorem _root_.Finset.sum_binomial_real_singleton_le_inv (t : Finset ℕ) {p : unitInterval}
    (hp : 0 < p) (k : ℕ) : ∑ n ∈ t, Bin(n, p).real {k} ≤ (p : ℝ)⁻¹ :=
  sum_le_hasSum t (fun _ _ ↦ measureReal_nonneg) (hasSum_binomial_real_singleton hp k)

open unitInterval in
/-- **Pascal's rule** for the binomial law: `Bin(n + 1, p)` is the mixture of the law of
`1 + B` with weight `p` and of the law of `B` with weight `1 - p`, for `B ~ Bin(n, p)`. -/
theorem binomial_add_one (n : ℕ) (p : unitInterval) :
    Bin(n + 1, p) = toNNReal p • Bin(n, p).map (· + 1) + toNNReal (σ p) • Bin(n, p) := by
  rw [← binomial_conv_binomial n 1 p, binomial_one_eq_bernoulliMeasure, bernoulliMeasure_def,
    Measure.conv_add]
  simp only [ENNReal.smul_def, Measure.conv_smul_right, Measure.conv_dirac, add_zero,
    Measure.map_id']

/-- **Pascal's rule** for the mass of a set `s` under the binomial law. -/
theorem binomial_add_one_real_apply (n : ℕ) (p : unitInterval) (s : Set ℕ) :
    Bin(n + 1, p).real s =
      p * Bin(n, p).real ((· + 1) ⁻¹' s) + (1 - p) * Bin(n, p).real s := by
  rw [binomial_add_one, measureReal_add_apply]
  simp [measureReal_nnreal_smul_apply, map_measureReal_apply, Measurable.of_discrete]

/-- A finite sum of independent Bernoulli variables with common success probability `p` has the
native binomial law, with as many trials as the index type has elements. -/
theorem iIndepFun.hasLaw_sum_bernoulli {ι : Type*} [Fintype ι] {p : unitInterval} {X : ι → Ω → ℕ}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) Ber((1 : ℕ), 0, p) P) :
    HasLaw (fun ω ↦ ∑ i, X i ω) Bin(Fintype.card ι, p) P := by
  -- `Bin(ℝ, n, p)` is *notation* for `Bin(n, p).map (Nat.cast : ℕ → ℝ)`, not a wrapper
  -- definition, so the `map_eq` field of `hnatCast` is a syntactic identity rather than an
  -- unfolding; stating it as a standalone lemma is a syntactic tautology.
  have hcast (i : ι) :
      HasLaw (fun ω ↦ (X i ω : ℝ)) Bin(ℝ, 1, p) P := by
    have hnatCast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, 1, p) Bin(1, p) :=
      ⟨Measurable.of_discrete.aemeasurable, rfl⟩
    have hi := hX i
    rw [← binomial_one_eq_bernoulliMeasure] at hi
    simpa [Function.comp_def] using hnatCast.comp hi
  have hindepCast : iIndepFun (fun i ω ↦ (X i ω : ℝ)) P := by
    simpa [Function.comp_def] using
      hindep.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsumCast :
      P.map (fun ω ↦ ∑ i, (X i ω : ℝ)) = Bin(ℝ, Fintype.card ι, p) := by
    apply Measure.ext_of_charFun
    ext t
    calc
      charFun (P.map (fun ω ↦ ∑ i, (X i ω : ℝ))) t =
          (∏ i, charFun (P.map (fun ω ↦ (X i ω : ℝ)))) t := by
        exact congrFun (hindepCast.charFun_map_fun_sum_eq_prod fun i ↦ (hcast i).aemeasurable) t
      _ = ∏ _i : ι,
          (1 - (p : ℂ) + (p : ℂ) * Complex.exp (Complex.I * t)) := by
        rw [Fintype.prod_apply]
        apply Finset.prod_congr rfl
        intro i _
        rw [(hcast i).map_eq, charFun_map_cast_binomial]
        simp
      _ = (1 - (p : ℂ) + (p : ℂ) * Complex.exp (Complex.I * t)) ^ Fintype.card ι := by simp
      _ = charFun Bin(ℝ, Fintype.card ι, p) t :=
        (charFun_map_cast_binomial (Fintype.card ι) p t).symm
  refine ⟨Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (hX i).aemeasurable, ?_⟩
  apply (MeasurableEmbedding.natCast (α := ℝ)).map_injective
  rw [AEMeasurable.map_map_of_aemeasurable Measurable.of_discrete.aemeasurable
    (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (hX i).aemeasurable)]
  have hcomp : (Nat.cast : ℕ → ℝ) ∘ (fun ω ↦ ∑ i, X i ω) =
      fun ω ↦ ∑ i, (X i ω : ℝ) := by
    funext ω
    simp
  rw [hcomp]
  exact hsumCast

/-- On the product of finitely many Bernoulli laws `Ber(p)` on `ℕ`, the sum of the coordinates has
the binomial law `Bin(n, p)`, with as many trials as the index type has elements. -/
theorem hasLaw_sum_pi_bernoulliMeasure {ι : Type*} [Fintype ι] (p : unitInterval) :
    HasLaw (fun ω : ι → ℕ ↦ ∑ i, ω i) Bin(Fintype.card ι, p)
      (Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)) :=
  iIndepFun.hasLaw_sum_bernoulli (iIndepFun_pi (X := fun _ (k : ℕ) ↦ k) fun _ ↦ aemeasurable_id)
    fun i ↦ (measurePreserving_eval (fun _ : ι ↦ Ber((1 : ℕ), 0, p)) i).hasLaw

/-- On the product of countably many Bernoulli laws `Ber(p)` on `ℕ`, the sum of the first `n`
coordinates has the binomial law `Bin(n, p)`. -/
theorem map_sum_range_infinitePi_bernoulliMeasure (p : unitInterval) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ Ber((1 : ℕ), 0, p)).map
      (fun ω ↦ ∑ i ∈ Finset.range n, ω i) = Bin(n, p) := by
  have hindep : iIndepFun (fun (i : Fin n) (ω : ℕ → ℕ) ↦ ω i)
      (Measure.infinitePi fun _ : ℕ ↦ Ber((1 : ℕ), 0, p)) :=
    (iIndepFun_infinitePi (X := fun _ b ↦ b) fun _ ↦ measurable_id).precomp Fin.val_injective
  have hlaw := iIndepFun.hasLaw_sum_bernoulli hindep fun i ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Ber((1 : ℕ), 0, p)) i).hasLaw
  simpa only [Fintype.card_fin, Fin.sum_univ_eq_sum_range] using hlaw.map_eq

/-! ### Mean and variance -/

/-- Exact descending factorial moments of the binomial distribution:
`∫ (x)_k dBin(n, p) = (n)_k p ^ k`. -/
theorem integral_descFactorial_binomial (n k : ℕ) (p : unitInterval) :
    ∫ x : ℕ, (x.descFactorial k : ℝ) ∂binomial n p =
      (n.descFactorial k : ℝ) * (p : ℝ) ^ k := by
  rw [integral_binomial]
  rcases lt_or_ge n k with hlt | hle
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul]
    exact Finset.sum_eq_zero fun x hx => by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp hx) hlt),
        Nat.cast_zero, smul_zero]
  · rw [← Nat.range_succ_eq_Iic, show n + 1 = k + (n - k + 1) by omega, Finset.sum_range_add]
    have hlow : ∑ x ∈ Finset.range k,
        ((n.choose x : ℝ) * (p : ℝ) ^ x * (1 - (p : ℝ)) ^ (n - x)) •
          (x.descFactorial k : ℝ) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hx), Nat.cast_zero, smul_zero]
    rw [hlow, zero_add]
    have hterm (j : ℕ) :
        ((n.choose (k + j) : ℝ) * (p : ℝ) ^ (k + j) * (1 - (p : ℝ)) ^ (n - (k + j))) •
            ((k + j).descFactorial k : ℝ) =
          (n.descFactorial k : ℝ) * (p : ℝ) ^ k *
            ((p : ℝ) ^ j * (1 - (p : ℝ)) ^ (n - k - j) * ((n - k).choose j : ℝ)) := by
      have hnat : n.choose (k + j) * (k + j).descFactorial k =
          n.descFactorial k * (n - k).choose j := by
        rw [Nat.mul_comm, Nat.descFactorial_mul_choose (Nat.le_add_right k j),
          Nat.add_sub_cancel_left]
      have hcast : (n.choose (k + j) : ℝ) * ((k + j).descFactorial k : ℝ) =
          (n.descFactorial k : ℝ) * ((n - k).choose j : ℝ) := by exact_mod_cast hnat
      rw [smul_eq_mul, pow_add, show n - (k + j) = n - k - j by omega]
      linear_combination (p : ℝ) ^ k * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (n - k - j) * hcast
    simp_rw [hterm, ← Finset.mul_sum, ← add_pow, add_sub_cancel, one_pow, mul_one]

/-- The mean of the binomial law on `ℕ`: `∫ k, k ∂Bin(n, p) = p n`. -/
@[simp]
theorem integral_natCast_binomial (n : ℕ) (p : unitInterval) :
    ∫ k, (k : ℝ) ∂Bin(n, p) = p * n :=
  integral_of_hasLaw_binomial (hasLaw_map (by fun_prop))

/-- The mean of an affine function under the binomial law on `ℕ`:
`∫ k, (c k + d) ∂Bin(n, p) = c (p n) + d`. -/
theorem integral_mul_natCast_add_const_binomial (n : ℕ) (p : unitInterval) (c d : ℝ) :
    ∫ k, (c * (k : ℝ) + d) ∂Bin(n, p) = c * (p * n) + d := by
  rw [integral_add (integrable_binomial _) (integrable_const d), integral_const_mul,
    integral_natCast_binomial, integral_const, probReal_univ, one_smul]

/-- The variance of the real-valued binomial measure itself. -/
theorem variance_id_map_cast_binomial (n : ℕ) (p : unitInterval) :
    Var[id; Bin(ℝ, n, p)] = (p : ℝ) * (1 - p) * n := by
  let μ : Fin n → Measure ℕ := fun _ ↦ Ber((1 : ℕ), 0, p)
  have hsum : HasLaw (fun ω : Fin n → ℕ ↦ ∑ i, ω i) Bin(n, p) (Measure.pi μ) := by
    simpa only [Fintype.card_fin] using hasLaw_sum_pi_bernoulliMeasure (ι := Fin n) p
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hsumCast : HasLaw (∑ i : Fin n, fun ω : Fin n → ℕ ↦ (ω i : ℝ))
      Bin(ℝ, n, p) (Measure.pi μ) := by
    simpa only [Function.comp_def, Nat.cast_sum, Finset.sum_fn] using hcast.comp hsum
  have hber : HasLaw (Nat.cast : ℕ → ℝ) Ber((1 : ℝ), 0, p) Ber((1 : ℕ), 0, p) :=
    ⟨Measurable.of_discrete.aemeasurable, by simp [map_bernoulliMeasure]⟩
  have hmem : MemLp (Nat.cast : ℕ → ℝ) 2 Ber((1 : ℕ), 0, p) :=
    hber.memLp_comp_bernoulliMeasure id 2
  rw [← hsumCast.variance_eq, variance_sum_pi (fun _ ↦ hmem)]
  simp [variance_of_hasLaw_bernoulliMeasure hber, mul_comm]

/-- The variance of a real-valued binomial random variable with parameters `n` and `p` is
`p(1-p)n`. -/
theorem variance_of_hasLaw_binomial {n : ℕ} {p : unitInterval} {X : Ω → ℝ}
    (hX : HasLaw X Bin(ℝ, n, p) P) : Var[X; P] = p * (1 - p) * n := by
  rw [hX.variance_eq, variance_id_map_cast_binomial]

/-- **Chebyshev's inequality for the binomial law**: `Bin(n, p)` deviates from its mean `p n` by at
least `d > 0` with probability at most `p (1 - p) n / d ^ 2`. -/
theorem binomial_real_abs_sub_ge_le_div_sq (n : ℕ) (p : unitInterval) {d : ℝ} (hd : 0 < d) :
    Bin(n, p).real {k | d ≤ |(k : ℝ) - p * n|} ≤ p * (1 - p) * n / d ^ 2 := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p) := hasLaw_map (by fun_prop)
  have hmem : MemLp (Nat.cast : ℕ → ℝ) 2 Bin(n, p) :=
    (memLp_two_iff_integrable_sq .of_discrete).2 (integrable_binomial _)
  have h := meas_ge_le_variance_div_sq hmem hd
  rw [variance_of_hasLaw_binomial hcast, integral_natCast_binomial] at h
  have hp0 := unitInterval.nonneg p
  have hp1 := sub_nonneg.2 (unitInterval.le_one p)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

/-- The second raw moment of a real-valued binomial law. -/
theorem integral_sq_id_map_cast_binomial (n : ℕ) (p : unitInterval) :
    ∫ x : ℝ, x ^ 2 ∂Bin(ℝ, n, p) =
      (p : ℝ) * (1 - p) * n + ((p : ℝ) * n) ^ 2 := by
  have hmem : MemLp id 2 Bin(ℝ, n, p) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
      (integrable_map_cast_binomial _)
  have hvar := variance_eq_sub hmem
  have hmean : ∫ x : ℝ, x ∂Bin(ℝ, n, p) = (p : ℝ) * n :=
    integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, n, p)))
  simp only [id_eq, Pi.pow_apply, variance_id_map_cast_binomial, hmean] at hvar
  linarith

end Probability

end TauCeti

namespace ProbabilityTheory.HasLaw

open TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The probability-generating function of a natural-valued binomial random variable. -/
theorem pgf_binomial {X : Ω → ℕ} {n : ℕ} {p : unitInterval}
    (hX : HasLaw X Bin(n, p) P) (t : ℝ) :
    pgf X P t = (1 - (p : ℝ) + (p : ℝ) * t) ^ n :=
  (TauCeti.Probability.HasLaw.pgf_eq hX t).trans
    (TauCeti.Probability.pgf_binomial n p t)

/-- Every real exponential moment of a real-valued binomial random variable is integrable. -/
theorem integrable_exp_mul_map_cast_binomial {X : Ω → ℝ} {n : ℕ} {p : unitInterval}
    (hX : HasLaw X Bin(ℝ, n, p) P) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) P := by
  simpa only [Function.comp_def] using
    hX.integrable_fun_comp (integrable_map_cast_binomial fun x : ℝ ↦ Real.exp (t * x))

/-- The exact exponential-integrability domain of a real-valued binomial random variable is all
of `ℝ`. -/
theorem integrableExpSet_map_cast_binomial {X : Ω → ℝ} {n : ℕ} {p : unitInterval}
    (hX : HasLaw X Bin(ℝ, n, p) P) : integrableExpSet X P = Set.univ := by
  ext t
  simpa only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true] using
    hX.integrable_exp_mul_map_cast_binomial t

/-- The second raw moment of a real-valued binomial random variable. -/
theorem integral_sq_map_cast_binomial {X : Ω → ℝ} {n : ℕ} {p : unitInterval}
    (hX : HasLaw X Bin(ℝ, n, p) P) :
    ∫ ω, X ω ^ 2 ∂P = (p : ℝ) * (1 - p) * n + ((p : ℝ) * n) ^ 2 := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ x ^ 2), hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_sq_id_map_cast_binomial]

/-- The moment-generating function of a real-valued binomial random variable. -/
theorem mgf_map_cast_binomial {X : Ω → ℝ} {n : ℕ} {p : unitInterval}
    (hX : HasLaw X Bin(ℝ, n, p) P) (t : ℝ) :
    mgf X P t = (1 - (p : ℝ) + (p : ℝ) * Real.exp t) ^ n := by
  rw [← mgf_id_map hX.aemeasurable, hX.map_eq]
  exact TauCeti.Probability.mgf_id_map_cast_binomial n p t

/-- The cumulant-generating function of a real-valued binomial random variable. -/
theorem cgf_map_cast_binomial {X : Ω → ℝ} {n : ℕ} {p : unitInterval}
    (hX : HasLaw X Bin(ℝ, n, p) P) (t : ℝ) :
    cgf X P t = Real.log ((1 - (p : ℝ) + (p : ℝ) * Real.exp t) ^ n) := by
  rw [cgf, hX.mgf_map_cast_binomial]

end ProbabilityTheory.HasLaw

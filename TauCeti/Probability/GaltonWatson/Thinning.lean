/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Binomial.Basic
public import TauCeti.Probability.GaltonWatson.Kernel
public import TauCeti.Probability.StochasticOrder.UpperSets
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.GiryMonad
import TauCeti.Probability.Distributions.Binomial.LIntegral
import TauCeti.Probability.Distributions.Binomial.StochasticOrder
import TauCeti.Probability.Distributions.Binomial.Support

/-!
# The binomial thinning of an offspring law

For `p ∈ [0, 1]` and a measure `ν` on `ℕ`, the *binomial thinning* `TauCeti.Probability.thinLaw p ν`
is the law of `Bin(L, p)` with `L` of law `ν`: each of `L` individuals is kept independently with
probability `p`. Its mass at `k` is `∑_j ν{j} C(j, k) pᵏ (1 - p)^(j - k)`.

The thinned law arises in Bernoulli(`p`) bond percolation on a Bienaymé–Galton–Watson tree with
offspring law `ν`: the number of open edges from a vertex to its children has law `thinLaw p ν`,
which is therefore the offspring law of the open cluster of the root (Lyons–Peres, p. 141). The
mean `p m` and the generating function `s ↦ f(1 - p + p s)` proved here are the inputs from which
the critical point and the survival probability of that cluster are computed.

## Main definitions

* `TauCeti.Probability.thinLaw p ν`: the binomial thinning `ν.bind fun k ↦ Bin(k, p)`.

## Main statements

* `TauCeti.Probability.thinLaw_apply`: the mass of a set is `∑_k ν{k} Bin(k, p)(s)`.
* `TauCeti.Probability.thinLaw_dirac`: the thinning of `δ_n` is `Bin(n, p)`.
* `TauCeti.Probability.thinLaw_binomial`: the thinning of `Bin(n, p)` by `q` is `Bin(n, p q)`.
* `TauCeti.Probability.thinLaw_one`, `TauCeti.Probability.thinLaw_zero`: `thinLaw 1 ν = ν`, and
  `thinLaw 0 ν` is the point mass at `0` with the total mass of `ν`.
* `TauCeti.Probability.thinLaw_singleton_one_eq_one_iff`: for an offspring law `ν`, the thinned law
  is the point mass at `1` exactly when `p = 1` and `ν` is itself that point mass.
* `TauCeti.Probability.offspringMean_binomial`: the mean of `Bin(n, p)` is `n p`, in `[0, ∞]`.
* `TauCeti.Probability.offspringMean_thinLaw`: the mean of the thinned law is `p m`, in `[0, ∞]`,
  for every offspring law, including those of infinite mean.
* `TauCeti.Probability.pgf_thinLaw`: for a finite measure `ν`, on `[-1, 1]` the generating
  function of the thinned law is `s ↦ f(1 - p + p s)`, where `f` is the generating function of `ν`.
* `TauCeti.Probability.thinLaw_real_singleton_zero`: for a finite measure `ν`, the thinned law has
  mass `f(1 - p)` at `0`.
* `TauCeti.Probability.stochasticLE_thinLaw`: the thinned law increases with the retention
  probability in the usual stochastic order.
* `TauCeti.Probability.iteratedDeriv_pgf_thinLaw`: its `n`-th derivative on `(-1, 1)` is
  `s ↦ pⁿ f⁽ⁿ⁾(1 - p + p s)`.
* `TauCeti.Probability.thinLaw_real_singleton`, `TauCeti.Probability.thinLaw_real_Iio`: the mass at
  `k` is `pᵏ f⁽ᵏ⁾(1 - p) / k!`, and the probability that fewer than `d` individuals are kept is the
  sum of these masses over `k < d`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press (2016),
  proof of Proposition 5.9 (p. 141, the mean of the thinned law) and the Remark after
  Proposition 5.28 (p. 158, its generating function), and (5.27) (p. 158, the probability that fewer
  than `d` individuals are kept).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal Topology

namespace TauCeti.Probability

variable (p : I) (ν : Measure ℕ)

/-- The *binomial thinning* of a measure `ν` on `ℕ` with retention probability `p`: the law of
`Bin(L, p)` with `L` of law `ν`, that is, the number of individuals kept when each of `L`
individuals is kept independently with probability `p`. -/
def thinLaw : Measure ℕ :=
  ν.bind fun k ↦ binomial k p

/-- Unfolding `TauCeti.Probability.thinLaw`. -/
theorem thinLaw_def : thinLaw p ν = ν.bind fun k ↦ binomial k p := (rfl)

/-- The mass of a set `s` under the thinned law is `∑_k ν{k} Bin(k, p)(s)`. -/
theorem thinLaw_apply (s : Set ℕ) : thinLaw p ν s = ∑' k, ν {k} * binomial k p s := by
  rw [thinLaw_def, Measure.bind_apply (.of_discrete) (measurable_of_countable _).aemeasurable,
    lintegral_countable']
  exact tsum_congr fun k ↦ mul_comm _ _

/-- The thinning preserves the total mass. -/
@[simp]
theorem thinLaw_univ : thinLaw p ν Set.univ = ν Set.univ := by
  rw [thinLaw_def, Measure.bind_apply .univ (measurable_of_countable _).aemeasurable]
  simp

/-- The thinning of a finite measure is finite. -/
instance [IsFiniteMeasure ν] : IsFiniteMeasure (thinLaw p ν) :=
  ⟨by simp⟩

/-- The thinning of a probability measure is a probability measure. -/
instance [IsProbabilityMeasure ν] : IsProbabilityMeasure (thinLaw p ν) :=
  ⟨by simp⟩

/-- The thinning of the point mass at `n` is the binomial law `Bin(n, p)`. -/
@[simp]
theorem thinLaw_dirac (n : ℕ) : thinLaw p (Measure.dirac n) = binomial n p := by
  rw [thinLaw_def, Measure.dirac_bind (measurable_of_countable _)]

/-- The thinning is additive in the offspring law. -/
@[simp]
theorem thinLaw_add (μ₁ μ₂ : Measure ℕ) :
    thinLaw p (μ₁ + μ₂) = thinLaw p μ₁ + thinLaw p μ₂ := by
  simp only [thinLaw_def]
  exact Measure.bind_add (measurable_of_countable _).aemeasurable

/-- The thinning commutes with scaling the offspring law. -/
@[simp]
theorem thinLaw_smul (c : ℝ≥0∞) : thinLaw p (c • ν) = c • thinLaw p ν := by
  simp only [thinLaw_def]
  exact Measure.bind_smul c ν (measurable_of_countable _).aemeasurable

/-- Keeping every individual does not change the law: `thinLaw 1 ν = ν`. -/
@[simp]
theorem thinLaw_one : thinLaw 1 ν = ν := by
  simp [thinLaw_def, Measure.bind_dirac]

/-- Keeping no individual gives the point mass at `0`, with the total mass of `ν`. -/
@[simp]
theorem thinLaw_zero : thinLaw 0 ν = ν Set.univ • Measure.dirac 0 := by
  simp [thinLaw_def, Measure.bind_const]

/-- For an offspring law `ν`, the thinned law is the point mass at `1` exactly when every individual
is kept and `ν` is the point mass at `1`: for `p < 1`, all of the offspring are lost with positive
probability. -/
@[simp]
theorem thinLaw_singleton_one_eq_one_iff [IsProbabilityMeasure ν] :
    thinLaw p ν {1} = 1 ↔ p = 1 ∧ ν {1} = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hp, hν⟩ ↦ by rwa [hp, thinLaw_one]⟩
  suffices hp : p = 1 from ⟨hp, by rwa [hp, thinLaw_one] at h⟩
  by_contra hp
  -- the thinned law has no mass at `0`, so no number `k` of offspring has positive probability
  have h0 : thinLaw p ν {0} = 0 := by
    rw [Measure.eq_dirac_of_measure_singleton_eq_one h]
    simp
  rw [thinLaw_apply, tsum_eq_zero_iff] at h0
  have hν (k : ℕ) : ν {k} = 0 := by
    refine (mul_eq_zero.1 (h0 k)).resolve_right ?_
    exact ((binomial_singleton_pos_iff k 0 p).2 ⟨k.zero_le, .inr rfl, .inl hp⟩).ne'
  exact IsProbabilityMeasure.ne_zero ν (Measure.ext_of_singleton fun k ↦ by simp [hν k])

/-- The mean of the binomial law `Bin(n, p)` is `n p`, in `[0, ∞]`. -/
@[simp]
theorem offspringMean_binomial (n : ℕ) :
    (binomial n p).offspringMean = n * ENNReal.ofReal p := by
  rw [Measure.offspringMean_def, lintegral_natCast_binomial, mul_comm]

/-- The mean of the thinned law is `p m`, in `[0, ∞]`, where `m` is the mean of `ν`. No moment
assumption is needed: when `m = ∞` the mean of the thinned law is `∞` for `p > 0` and `0` for
`p = 0`. -/
@[simp]
theorem offspringMean_thinLaw :
    (thinLaw p ν).offspringMean = ENNReal.ofReal p * ν.offspringMean := by
  rw [Measure.offspringMean_def, thinLaw_def,
    Measure.lintegral_bind (measurable_of_countable _).aemeasurable .of_discrete]
  simp_rw [← Measure.offspringMean_def, offspringMean_binomial]
  rw [lintegral_mul_const _ .of_discrete, Measure.offspringMean_def, mul_comm]

/-- For a finite measure `ν`, on `[-1, 1]` the generating function of the thinned law is
`s ↦ f(1 - p + p s)`, where `f` is the generating function of `ν`. -/
theorem pgf_thinLaw [IsFiniteMeasure ν] {s : ℝ} (hs : |s| ≤ 1) :
    pgf id (thinLaw p ν) s = pgf id ν (1 - p + p * s) := by
  have hint : Integrable (fun k : ℕ ↦ s ^ k) (thinLaw p ν) :=
    integrable_pow_of_abs_le_one (X := id) aemeasurable_id hs
  rw [pgf_def, pgf_def]
  simp only [id_eq]
  rw [thinLaw_def] at hint ⊢
  rw [Measure.integral_bind (measurable_of_countable _).aemeasurable hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  simpa [pgf_def] using pgf_binomial k p s

/-- For a finite measure `ν`, the mass at `0` of the thinned law is `f(1 - p)`, where `f` is the
generating function of `ν`: no individual is kept. -/
@[simp]
theorem thinLaw_real_singleton_zero [IsFiniteMeasure ν] :
    (thinLaw p ν).real {0} = pgf id ν (1 - p) := by
  rw [← pgf_zero, pgf_thinLaw _ _ (by simp), mul_zero, add_zero]

/-- For a finite measure `ν` with generating function `f`, the `n`-th derivative on `(-1, 1)` of the
generating function of the thinned law is `s ↦ pⁿ f⁽ⁿ⁾(1 - p + p s)`. -/
theorem iteratedDeriv_pgf_thinLaw [IsFiniteMeasure ν] {s : ℝ} (hs : |s| < 1) (n : ℕ) :
    iteratedDeriv n (pgf id (thinLaw p ν)) s =
      p ^ n * iteratedDeriv n (pgf id ν) (1 - p + p * s) := by
  have h : pgf id (thinLaw p ν) =ᶠ[𝓝 s] fun x ↦ pgf id ν (1 - p + p * x) := by
    filter_upwards [continuous_abs.continuousAt.eventually_lt_const hs] with x hx
    exact pgf_thinLaw p ν hx.le
  rw [h.iteratedDeriv_eq n,
    iteratedDeriv_comp_mul_left n (p : ℝ) fun x ↦ pgf id ν (1 - p + x),
    iteratedDeriv_comp_const_add]
  simp only [smul_eq_mul]

/-- For a finite measure `ν` with generating function `f`, the mass at `k` of the thinned law is
`pᵏ f⁽ᵏ⁾(1 - p) / k!`. At `p = 0` the derivatives are taken at the endpoint `1`, where they need not
exist, but there only the term `k = 0`, which is `f(1)`, has a nonzero factor `pᵏ`. -/
theorem thinLaw_real_singleton [IsFiniteMeasure ν] (k : ℕ) :
    (thinLaw p ν).real {k} = p ^ k * iteratedDeriv k (pgf id ν) (1 - p) / k.factorial := by
  have h := iteratedDeriv_pgf_thinLaw p ν (s := 0) (by simp) k
  rw [iteratedDeriv_pgf_zero, mul_zero, add_zero] at h
  rw [← h, mul_div_cancel_left₀ _ (by positivity)]

/-- For a finite measure `ν` with generating function `f`, the mass that the thinned law gives to
the numbers less than `d` is `∑_{k < d} pᵏ f⁽ᵏ⁾(1 - p) / k!`. -/
theorem thinLaw_real_Iio [IsFiniteMeasure ν] (d : ℕ) :
    (thinLaw p ν).real (Set.Iio d) =
      ∑ k ∈ Finset.range d, p ^ k * iteratedDeriv k (pgf id ν) (1 - p) / k.factorial := by
  simp_rw [← thinLaw_real_singleton, sum_measureReal_singleton, Finset.coe_range]

/-- **Thinning a binomial law.** Keeping each success of `Bin(n, p)` independently with
probability `q` leaves `Bin(n, p q)` successes. -/
@[simp]
theorem thinLaw_binomial (n : ℕ) (p q : I) : thinLaw q (binomial n p) = binomial n (p * q) := by
  refine measure_eq_of_pgf_eqOn fun s hs ↦ ?_
  rw [pgf_thinLaw q _ (abs_le.2 ⟨hs.1.le, hs.2.le⟩), pgf_binomial, pgf_binomial, Set.Icc.coe_mul]
  ring

/-- Increasing the retention probability increases the thinned law in the usual stochastic
order. -/
theorem stochasticLE_thinLaw {p q : I} (hpq : p ≤ q) :
    StochasticLE (thinLaw p ν) (thinLaw q ν) := by
  refine (stochasticLE_def _ _).2 fun s hs hu ↦ ?_
  rw [thinLaw_apply, thinLaw_apply]
  refine tsum_le_tsum fun k ↦ ?_
  gcongr ν {k} * ?_
  exact (stochasticLE_binomial_of_le_prob k hpq).measure_le hs hu

end TauCeti.Probability

/-! ### Checks -/

section Checks

open MeasureTheory ProbabilityTheory TauCeti.Probability unitInterval
open scoped ENNReal

/-- For `ν = ¼ δ₀ + ¼ δ₁ + ½ δ₂` and `p = 9/10`, the thinned law has masses `7/25`, `63/200` and
`81/200` at `0`, `1` and `2`. -/
example {ν : Measure ℕ}
    (hν : ν = (4 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (4 : ℝ≥0∞)⁻¹ • Measure.dirac 1 +
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac 2) {p : I} (hp : (p : ℝ) = 9 / 10) :
    thinLaw p ν {0} = ENNReal.ofReal (7 / 25) ∧ thinLaw p ν {1} = ENNReal.ofReal (63 / 200) ∧
      thinLaw p ν {2} = ENNReal.ofReal (81 / 200) := by
  have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have h4 : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 4⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos four_pos, ENNReal.ofReal_ofNat]
  simp only [hν, thinLaw_add, thinLaw_smul, thinLaw_dirac, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, binomial_singleton, hp, h2, h4]
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4⁻¹),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num

/-- For `ν = ¼ δ₀ + ¼ δ₁ + ½ δ₂`, of mean `5/4`, and `p = 9/10`, the thinned law has mean
`9/8 = (9/10)(5/4)`. -/
example {ν : Measure ℕ}
    (hν : ν = (4 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (4 : ℝ≥0∞)⁻¹ • Measure.dirac 1 +
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac 2) {p : I} (hp : (p : ℝ) = 9 / 10) :
    (thinLaw p ν).offspringMean = 9 / 8 := by
  have h4 : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 4⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos four_pos, ENNReal.ofReal_ofNat]
  have h98 : (9 / 8 : ℝ≥0∞) = ENNReal.ofReal (9 / 8) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  rw [offspringMean_thinLaw, Measure.offspringMean_def, hν, hp]
  simp only [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_add, mul_one]
  rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, h4, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by norm_num), h98]
  norm_num

/-- For an offspring law of infinite mean, every positive thinning still has infinite mean. -/
example {ν : Measure ℕ} (hν : ν.offspringMean = ∞) {p : I} (hp : 0 < (p : ℝ)) :
    (thinLaw p ν).offspringMean = ∞ := by
  rw [offspringMean_thinLaw, hν, ENNReal.mul_top (by simpa using hp)]

/-- The thinning with `p = 0` of any offspring law, even of infinite mean, has mean `0`. -/
example (ν : Measure ℕ) : (thinLaw 0 ν).offspringMean = 0 := by
  rw [offspringMean_thinLaw]
  simp

/-- For a probability offspring law, keeping no individual gives `δ₀`. -/
example (ν : Measure ℕ) [IsProbabilityMeasure ν] : thinLaw 0 ν = Measure.dirac 0 := by
  simp

/-- With `p = 0` the generating function is the constant `f(1) = 1`, that of `δ₀`. -/
example (ν : Measure ℕ) [IsProbabilityMeasure ν] (s : ℝ) (hs : |s| ≤ 1) :
    pgf id (thinLaw 0 ν) s = 1 := by
  rw [pgf_thinLaw _ _ hs]
  simp [pgf_one]

/-- In terms of the probability `s` that an individual is lost, the probability that fewer than `d`
individuals are kept is `∑_{k < d} (1 - s)ᵏ f⁽ᵏ⁾(s) / k!`. -/
example (ν : Measure ℕ) [IsProbabilityMeasure ν] (s : I) (d : ℕ) :
    (thinLaw (σ s) ν).real (Set.Iio d) =
      ∑ k ∈ Finset.range d, (1 - s : ℝ) ^ k * iteratedDeriv k (pgf id ν) s / k.factorial := by
  simp [thinLaw_real_Iio]

/-- For `ν = Bin(3, 9/10)` and `d = 2`, the probability that fewer than two individuals are kept is
`7/250 + 243 s/500 + 243 s²/125 - 729 s³/500`, where `s` is the probability that an individual is
lost. -/
example {p : I} (hp : (p : ℝ) = 9 / 10) (s : I) :
    (thinLaw (σ s) (binomial 3 p)).real (Set.Iio 2) =
      7 / 250 + 243 * s / 500 + 243 * s ^ 2 / 125 - 729 * s ^ 3 / 500 := by
  have hf : pgf id (binomial 3 p) = fun t : ℝ ↦ (1 / 10 + 9 / 10 * t) ^ 3 := by
    funext t
    rw [pgf_binomial, hp]
    norm_num
  have hd : deriv (fun t : ℝ ↦ (1 / 10 + 9 / 10 * t) ^ 3) s =
      3 * (1 / 10 + 9 / 10 * (s : ℝ)) ^ 2 * (9 / 10) :=
    ((((hasDerivAt_id (s : ℝ)).const_mul (9 / 10)).const_add (1 / 10)).fun_pow 3).deriv.trans
      (by simp)
  rw [thinLaw_real_Iio, hf, Finset.sum_range_succ, Finset.sum_range_one, coe_symm_eq,
    sub_sub_cancel, iteratedDeriv_zero, iteratedDeriv_one, hd]
  norm_num
  ring

end Checks

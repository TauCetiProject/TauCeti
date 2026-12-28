/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.Limit
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Sum.Real
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Gaussian series and Gaussian random power series

Let `a k`, for `k` in a countable type, be real random variables with Gaussian laws. For
coefficients `b k`, the series `∑ k, a k * b k` is a *Gaussian series*. If the `a k` are jointly
Gaussian, then wherever the series converges almost surely its sum is again Gaussian; if they are
moreover independent, its variances and covariances are the series of the variances and covariances
of its terms:

* `ProbabilityTheory.IsGaussianProcess.tsum_mul`: if `∑ k, a k * b t k` converges almost surely
  for every index `t`, the sums form a Gaussian process indexed by `t`;
* `ProbabilityTheory.IsGaussianProcess.hasSum_integral_tsum_mul`: the mean of the sum is
  `∑ k, E[a k] * b k`, without independence;
* `TauCeti.Probability.hasSum_variance_tsum_mul`: the variance of the sum is
  `∑ k, Var[a k] * b k ^ 2`;
* `TauCeti.Probability.hasSum_covariance_tsum_mul`: the covariance of two such sums is
  `∑ k, Var[a k] * b k * b' k`.

No moment assumption is made on the sums: almost sure limits of Gaussian variables are Gaussian,
and their means and variances are the limits of the means and variances
(`ProbabilityTheory.tendsto_integral_of_ae_tendsto` and
`ProbabilityTheory.tendsto_variance_of_ae_tendsto`).

Convergence in measure suffices for real Gaussian series. Let `gᵢ` be independent real standard
Gaussian variables and `bᵢ` real coefficients. If the partial sums of `∑ i, bᵢ gᵢ` converge in
measure to `Y`, then:

* `ProbabilityTheory.iIndepFun.hasLaw_of_tendstoInMeasure_sum_mul_gaussianReal`: `Y` is a centred
  real Gaussian variable with variance `𝔼 Y²`;
* `ProbabilityTheory.iIndepFun.hasSum_sq_of_tendstoInMeasure_sum_mul_gaussianReal`: this variance
  is the sum of the series `∑ i, bᵢ²`.

Applied to `bᵢ = f(xᵢ)` and `Y = f(S)`, these describe the scalar projections of a series
`∑ i, gᵢ xᵢ` of vectors whose partial sums `Sₙ` satisfy `f(Sₙ) → f(S)` in measure.

For a power series `∑ k, a k * t ^ k` whose second moments satisfy `∑ k, E[a k ²] r ^ (2 k) < ∞`
for every `r < R`, the series converges almost surely, for all `|t| < R` at once
(`MeasureTheory.ae_summable_mul_pow`); independence is not needed for this. For centred Gaussian
coefficients the condition can be checked on the variances
(`TauCeti.Probability.summable_integral_sq_mul_iff_of_hasLaw_gaussianReal`). For independent
centred Gaussian coefficients `a k` of variances `c k`, the sum is therefore a Gaussian process on
`{t | |t| < R}` with covariance `∑ k, c k (s t) ^ k`
(`TauCeti.Probability.randomPowerSeries_isGaussianProcess`). Random power series of this kind are
the Gaussian random functions whose mean number of real zeros is computed by Edelman and Kostlan.

Counting zeros needs the derivatives of the sum as well. Under the same moment condition, almost
surely each derivative `F⁽ʲ⁾(t)` of `F(t) = ∑' k, a k t ^ k` is the sum of the termwise
differentiated series (`MeasureTheory.ae_hasSum_iteratedDeriv_tsum_mul_pow`), and hence:

* `ProbabilityTheory.IsGaussianProcess.iteratedDeriv_tsum_mul_pow`: for jointly Gaussian
  coefficients, the derivatives `F⁽ʲ⁾(t)` of all orders `j` at all points `|t| < R` are jointly
  Gaussian;
* `ProbabilityTheory.IsGaussianProcess.integral_iteratedDeriv_tsum_mul_pow`: if moreover the
  coefficients `a k` with `j ≤ k` are centred, the derivatives of order `j` have mean `0`;
* `TauCeti.Probability.hasSum_covariance_iteratedDeriv_randomPowerSeries`: for independent Gaussian
  coefficients, the covariances of the derivatives are the series of the covariances of the
  termwise derivatives.

If the coefficients are independent, the constant coefficient `a 0` is independent of the others
(`ProbabilityTheory.iIndepFun.indepFun_compl_singleton`), so `F(t) = 0` says that
`G(t) = ∑' k, a (k + 1) t ^ (k + 1)` attains the independent random level `-a 0`. Almost surely
`F = a 0 + G` and `F' = G'` on `{t | |t| < R}`, and `G` is analytic there; this needs only the
moment condition (`MeasureTheory.ae_tsum_mul_pow_eq_add_tsum_succ`,
`MeasureTheory.ae_deriv_tsum_mul_pow_succ_eq` and
`MeasureTheory.ae_map_analyticOnNhd_tsum_mul_pow_succ`). For counting zeros in this way, the law of
`G` is described by:

* `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_tsum_mul_pow_succ_deriv`: for jointly
  Gaussian coefficients `a (k + 1)`, `G(t)` and `G'(t)` are jointly Gaussian;
* `ProbabilityTheory.IsGaussianProcess.integral_tsum_mul_pow_succ` and
  `ProbabilityTheory.IsGaussianProcess.integral_deriv_tsum_mul_pow_succ`: if moreover these
  coefficients are centred, `G(t)` and `G'(t)` have means `0`;
* `ProbabilityTheory.IsGaussianProcess.add_variance_tsum_mul_pow_succ` and
  `ProbabilityTheory.IsGaussianProcess.covariance_tsum_mul_pow_succ_deriv`: if moreover `a 0` is
  square-integrable and independent of the sequence of these coefficients,
  `Var[a 0] + Var G(t) = Var F(t)` and `cov(G(t), G'(t)) = cov(F(t), F'(t))`.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer. Math.
  Soc. (N.S.) 32 (1995), 1–37, §3.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory.IsGaussianProcess

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {a : ι → Ω → ℝ}

/-- **Gaussian series are Gaussian.** If jointly Gaussian variables `a k` and coefficients `b t k`
are such that `∑ k, a k * b t k` converges almost surely for every `t`, then the sums form a
Gaussian process indexed by `t`. Independent Gaussian variables are jointly Gaussian
(`ProbabilityTheory.iIndepFun.isGaussianProcess_of_hasGaussianLaw`). -/
theorem tsum_mul [Countable ι] {T : Type*} (ha : IsGaussianProcess a P)
    {b : T → ι → ℝ} (hb : ∀ t, ∀ᵐ ω ∂P, Summable fun k ↦ a k ω * b t k) :
    IsGaussianProcess (fun t ω ↦ ∑' k, a k ω * b t k) P := by
  have : (atTop : Filter (Finset ι)).NeBot := atTop_neBot
  refine isGaussianProcess_of_ae_tendsto (l := atTop) (X := fun s t ω ↦ ∑ k ∈ s, a k ω * b t k)
    (fun s ↦ by simpa only [smul_eq_mul] using (ha.comp_right Prod.fst).sum_smul s b) fun t ↦ ?_
  filter_upwards [hb t] with ω hω using hω.hasSum

/-- **The mean of a Gaussian series.** If jointly Gaussian variables `a k` and coefficients `b k`
are such that `∑ k, a k * b k` converges almost surely, then its sum has mean `∑ k, E[a k] * b k`,
and this series converges. -/
theorem hasSum_integral_tsum_mul [Countable ι] (ha : IsGaussianProcess a P) {b : ι → ℝ}
    (hb : ∀ᵐ ω ∂P, Summable fun k ↦ a k ω * b k) :
    HasSum (fun k ↦ P[a k] * b k) (∫ ω, ∑' k, a k ω * b k ∂P) := by
  have : (atTop : Filter (Finset ι)).NeBot := atTop_neBot
  have hlim := tendsto_integral_of_ae_tendsto (l := atTop)
    (X := fun s ω ↦ ∑ k ∈ s, a k ω * b k) (fun s ↦ by
      simpa only [smul_eq_mul, mul_comm] using (ha.smul b).hasGaussianLaw_fun_sum (I := s))
    (hb.mono fun ω hω ↦ hω.hasSum)
  refine hlim.congr fun s ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ (ha.hasGaussianLaw_eval k).integrable.mul_const _]
  simp only [integral_mul_const]

section PowerSeries

variable {a : ℕ → Ω → ℝ} {R : ℝ≥0∞}

/-- **The derivatives of a Gaussian random power series are jointly Gaussian.** Let `a k` be
jointly Gaussian, and let `R ∈ [0, ∞]` be such that `∑ k, E[a k ²] r ^ (2 k) < ∞` for every
`r < R`. Then the iterated derivatives `F⁽ʲ⁾(t)` of the sum `F(t) = ∑' k, a k t ^ k`, indexed by
`j ∈ ℕ` and `|t| < R`, form a Gaussian process. -/
theorem iteratedDeriv_tsum_mul_pow (ha : IsGaussianProcess a P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R →
      Summable fun k ↦ (∫ ω, a k ω ^ 2 ∂P) * (r : ℝ) ^ (2 * k)) :
    IsGaussianProcess (fun (p : ℕ × {t : ℝ // ENNReal.ofReal |t| < R}) ω ↦
      iteratedDeriv p.1 (fun s ↦ ∑' k, a k ω * s ^ k) (p.2 : ℝ)) P := by
  have h := ae_hasSum_iteratedDeriv_tsum_mul_pow (fun k ↦ (ha.hasGaussianLaw_eval k).memLp_two) hc
  refine IsGaussianProcess.congr (X := fun (p : ℕ × {t : ℝ // ENNReal.ofReal |t| < R}) ω ↦
      ∑' k, a k ω * (k.descFactorial p.1 * (p.2 : ℝ) ^ (k - p.1)))
    (ha.tsum_mul fun p ↦ h.mono fun ω hω ↦ (hω p.1 p.2 p.2.property).summable) fun p ↦ ?_
  filter_upwards [h] with ω hω using (hω p.1 p.2 p.2.property).tsum_eq

/-- **The derivatives of a centred Gaussian random power series are centred.** Let `a k` be jointly
Gaussian, and let `R ∈ [0, ∞]` be such that `∑ k, E[a k ²] r ^ (2 k) < ∞` for every `r < R`. If the
coefficients `a k` with `j ≤ k` have means `0`, then for `|t| < R` the derivative of order `j` at
`t` of the sum `F(x) = ∑' k, a k x ^ k` has mean `0`; the case `j = 0` is the mean of `F(t)`. -/
theorem integral_iteratedDeriv_tsum_mul_pow (ha : IsGaussianProcess a P) {j : ℕ}
    (h0 : ∀ k, j ≤ k → P[a k] = 0)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R →
      Summable fun k ↦ (∫ ω, a k ω ^ 2 ∂P) * (r : ℝ) ^ (2 * k))
    {t : ℝ} (ht : ENNReal.ofReal |t| < R) :
    ∫ ω, iteratedDeriv j (fun x ↦ ∑' k, a k ω * x ^ k) t ∂P = 0 := by
  have h := ae_hasSum_iteratedDeriv_tsum_mul_pow (fun k ↦ (ha.hasGaussianLaw_eval k).memLp_two) hc
  rw [integral_congr_ae (h.mono fun ω hω ↦ (hω j t ht).tsum_eq.symm),
    ← (ha.hasSum_integral_tsum_mul (h.mono fun ω hω ↦ (hω j t ht).summable)).tsum_eq]
  -- The terms of index `k < j` are differentiated away.
  refine (tsum_congr fun k ↦ ?_).trans tsum_zero
  rcases lt_or_ge k j with hk | hk
  · simp [Nat.descFactorial_eq_zero_iff_lt.2 hk]
  · simp [h0 k hk]

/-- The value at `t` of the series without its constant coefficient is almost surely `F(t) - F(0)`,
for the whole series `F`. -/
private theorem ae_tsum_mul_pow_succ_eq_sub (ha : IsGaussianProcess a P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R →
      Summable fun k ↦ (∫ ω, a k ω ^ 2 ∂P) * (r : ℝ) ^ (2 * k))
    {t : ℝ} (ht : ENNReal.ofReal |t| < R) :
    (fun ω ↦ ∑' k, a (k + 1) ω * t ^ (k + 1)) =ᵐ[P]
      (fun ω ↦ ∑' k, a k ω * t ^ k) - fun ω ↦ ∑' k, a k ω * (0 : ℝ) ^ k := by
  filter_upwards [ae_tsum_mul_pow_eq_add_tsum_succ
    (fun k ↦ (ha.hasGaussianLaw_eval (k + 1)).memLp_two) hc] with ω hω
  simp [hω t ht, hω 0 (by simpa using zero_le.trans_lt ht)]

/-- Jointly Gaussian variables `a 1, a 2, …` are the coefficients of positive degree of a jointly
Gaussian sequence. The moment condition for `a` passes to it, whatever `a 0` is. -/
private theorem exists_succ_eq (ha : IsGaussianProcess (fun k ↦ a (k + 1)) P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R →
      Summable fun k ↦ (∫ ω, a k ω ^ 2 ∂P) * (r : ℝ) ^ (2 * k)) :
    ∃ a' : ℕ → Ω → ℝ, IsGaussianProcess a' P ∧ (∀ k, a (k + 1) = a' (k + 1)) ∧
      ∀ r : ℝ≥0, (r : ℝ≥0∞) < R →
        Summable fun k ↦ (∫ ω, a' k ω ^ 2 ∂P) * (r : ℝ) ^ (2 * k) :=
  -- Repeat `a 1` as the constant coefficient.
  ⟨_, ha.comp_right Nat.pred, fun _ ↦ rfl, fun r hr ↦
    (summable_nat_add_iff 1).1 ((summable_nat_add_iff 1).2 (hc r hr))⟩

/-- **The value and the derivative of the series without its constant coefficient are jointly
Gaussian.** Let the `a (k + 1)` be jointly Gaussian, and let `R ∈ [0, ∞]` be such that
`∑ k, E[a k ²] r ^ (2 k) < ∞` for every `r < R`. For `|t| < R` the value and the derivative at `t`
of `x ↦ ∑' k, a (k + 1) x ^ (k + 1)` have a joint Gaussian law. Nothing is assumed of `a 0`. -/
theorem hasGaussianLaw_tsum_mul_pow_succ_deriv (ha : IsGaussianProcess (fun k ↦ a (k + 1)) P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R →
      Summable fun k ↦ (∫ ω, a k ω ^ 2 ∂P) * (r : ℝ) ^ (2 * k))
    {t : ℝ} (ht : ENNReal.ofReal |t| < R) :
    HasGaussianLaw (fun ω ↦ (∑' k, a (k + 1) ω * t ^ (k + 1),
      deriv (fun s ↦ ∑' k, a (k + 1) ω * s ^ (k + 1)) t)) P := by
  obtain ⟨a, ha, haa, hc⟩ := ha.exists_succ_eq hc
  simp only [haa]
  have h0 : ENNReal.ofReal |(0 : ℝ)| < R := by simpa using zero_le.trans_lt ht
  -- The pair is `(F(t) - F(0), F'(t))`, a linear combination of `F(t)`, `F(0)` and `F'(t)`.
  let e : Fin 3 → ℕ × {t : ℝ // ENNReal.ofReal |t| < R} :=
    ![(0, ⟨t, ht⟩), (0, ⟨0, h0⟩), (1, ⟨t, ht⟩)]
  have h := (IsGaussianProcess.sum_smul (T := Unit) (X := fun i _ ω ↦
    iteratedDeriv (e i).1 (fun s ↦ ∑' k, a k ω * s ^ k) (e i).2)
    ((ha.iteratedDeriv_tsum_mul_pow hc).comp_right fun p : Fin 3 × Unit ↦ e p.1) Finset.univ
    fun _ ↦ ![((1 : ℝ), (0 : ℝ)), (-1, 0), (0, 1)]).hasGaussianLaw_eval ()
  refine h.congr ?_
  filter_upwards [ha.ae_tsum_mul_pow_succ_eq_sub hc ht,
    ae_deriv_tsum_mul_pow_succ_eq (fun k ↦ (ha.hasGaussianLaw_eval (k + 1)).memLp_two) hc]
    with ω hω hω'
  simp [e, Fin.sum_univ_three, hω, hω' t ht, sub_eq_add_neg]

/-- If the `a (k + 1)` are jointly Gaussian with means `0`, the series without its constant
coefficient `a 0` has mean `0` at every `|t| < R`. -/
theorem integral_tsum_mul_pow_succ (ha : IsGaussianProcess (fun k ↦ a (k + 1)) P)
    (h0 : ∀ k, P[a (k + 1)] = 0)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R →
      Summable fun k ↦ (∫ ω, a k ω ^ 2 ∂P) * (r : ℝ) ^ (2 * k))
    {t : ℝ} (ht : ENNReal.ofReal |t| < R) :
    ∫ ω, ∑' k, a (k + 1) ω * t ^ (k + 1) ∂P = 0 := by
  obtain ⟨a, ha, haa, hc⟩ := ha.exists_succ_eq hc
  simp only [haa] at h0 ⊢
  have hs : ∀ᵐ ω ∂P, Summable fun k ↦ a (k + 1) ω * t ^ (k + 1) :=
    (ae_summable_mul_pow (fun k ↦ (ha.hasGaussianLaw_eval k).memLp_two) hc).mono fun ω hω ↦
      (summable_nat_add_iff 1).2 (hω t ht)
  refine ((ha.comp_right Nat.succ).hasSum_integral_tsum_mul hs).unique ?_
  simp [h0, hasSum_zero]

/-- If the `a (k + 1)` are jointly Gaussian with means `0`, the derivative of the series without its
constant coefficient `a 0` has mean `0` at every `|t| < R`. -/
theorem integral_deriv_tsum_mul_pow_succ (ha : IsGaussianProcess (fun k ↦ a (k + 1)) P)
    (h0 : ∀ k, P[a (k + 1)] = 0)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R →
      Summable fun k ↦ (∫ ω, a k ω ^ 2 ∂P) * (r : ℝ) ^ (2 * k))
    {t : ℝ} (ht : ENNReal.ofReal |t| < R) :
    ∫ ω, deriv (fun s ↦ ∑' k, a (k + 1) ω * s ^ (k + 1)) t ∂P = 0 := by
  obtain ⟨a, ha, haa, hc⟩ := ha.exists_succ_eq hc
  simp only [haa] at h0 ⊢
  rw [integral_congr_ae ((ae_deriv_tsum_mul_pow_succ_eq
    (fun k ↦ (ha.hasGaussianLaw_eval (k + 1)).memLp_two) hc).mono fun ω hω ↦ hω t ht)]
  have h1 (k : ℕ) (hk : 1 ≤ k) : P[a k] = 0 := by
    simpa only [Nat.sub_add_cancel hk] using h0 (k - 1)
  simpa only [iteratedDeriv_one] using ha.integral_iteratedDeriv_tsum_mul_pow h1 hc ht

/-- The derivative at `t` of the series without its constant coefficient is almost surely the sum of
the termwise derivatives. -/
private theorem ae_deriv_tsum_mul_pow_succ_eq_tsum (ha : IsGaussianProcess (fun k ↦ a (k + 1)) P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R →
      Summable fun k ↦ (∫ ω, a k ω ^ 2 ∂P) * (r : ℝ) ^ (2 * k))
    {t : ℝ} (ht : ENNReal.ofReal |t| < R) :
    (fun ω ↦ deriv (fun s ↦ ∑' k, a (k + 1) ω * s ^ (k + 1)) t) =ᵐ[P]
      fun ω ↦ ∑' k, a (k + 1) ω * ((k + 1 : ℕ) * t ^ k) := by
  obtain ⟨a, ha, haa, hc⟩ := ha.exists_succ_eq hc
  simp only [haa]
  have hL (k : ℕ) : MemLp (a k) 2 P := (ha.hasGaussianLaw_eval k).memLp_two
  filter_upwards [ae_deriv_tsum_mul_pow_succ_eq (fun k ↦ hL (k + 1)) hc,
    ae_hasSum_iteratedDeriv_tsum_mul_pow hL hc] with ω hω hω'
  have h := hω' 1 t ht
  rw [hω t ht, ← iteratedDeriv_one, ← h.tsum_eq, h.summable.tsum_eq_zero_add]
  simp

/-- **The constant coefficient carries variance `Var[a 0]`.** Let the `a (k + 1)` be jointly
Gaussian, and let `a 0` be square-integrable and independent of the sequence of the `a (k + 1)`. For
`|t| < R`, the variance of the constant coefficient plus the variance at `t` of the series without
it is the variance at `t` of the whole series. -/
theorem add_variance_tsum_mul_pow_succ (ha : IsGaussianProcess (fun k ↦ a (k + 1)) P)
    (h0 : MemLp (a 0) 2 P) (hind : IndepFun (a 0) (fun ω k ↦ a (k + 1) ω) P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R →
      Summable fun k ↦ (∫ ω, a k ω ^ 2 ∂P) * (r : ℝ) ^ (2 * k))
    {t : ℝ} (ht : ENNReal.ofReal |t| < R) :
    Var[a 0; P] + Var[fun ω ↦ ∑' k, a (k + 1) ω * t ^ (k + 1); P] =
      Var[fun ω ↦ ∑' k, a k ω * t ^ k; P] := by
  have hi : IndepFun (a 0) (fun ω ↦ ∑' k, a (k + 1) ω * t ^ (k + 1)) P :=
    hind.comp (ψ := fun x : ℕ → ℝ ↦ ∑' k, x k * t ^ (k + 1)) measurable_id (by fun_prop)
  have h : (fun ω ↦ ∑' k, a k ω * t ^ k) =ᵐ[P]
      a 0 + fun ω ↦ ∑' k, a (k + 1) ω * t ^ (k + 1) := by
    filter_upwards [ae_tsum_mul_pow_eq_add_tsum_succ
      (fun k ↦ (ha.hasGaussianLaw_eval k).memLp_two) hc] with ω hω using hω t ht
  rw [variance_congr h,
    hi.variance_add h0 (ha.hasGaussianLaw_tsum_mul_pow_succ_deriv hc ht).fst.memLp_two]

/-- Let the `a (k + 1)` be jointly Gaussian, and let `a 0` be square-integrable and independent of
the sequence of the `a (k + 1)`. For `|t| < R`, the covariance of the value and the derivative at
`t` is the same for the series without its constant coefficient as for the whole series. -/
theorem covariance_tsum_mul_pow_succ_deriv (ha : IsGaussianProcess (fun k ↦ a (k + 1)) P)
    (h0 : MemLp (a 0) 2 P) (hind : IndepFun (a 0) (fun ω k ↦ a (k + 1) ω) P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R →
      Summable fun k ↦ (∫ ω, a k ω ^ 2 ∂P) * (r : ℝ) ^ (2 * k))
    {t : ℝ} (ht : ENNReal.ofReal |t| < R) :
    cov[fun ω ↦ ∑' k, a (k + 1) ω * t ^ (k + 1),
        fun ω ↦ deriv (fun s ↦ ∑' k, a (k + 1) ω * s ^ (k + 1)) t; P] =
      cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ deriv (fun s ↦ ∑' k, a k ω * s ^ k) t; P] := by
  have := ha.isProbabilityMeasure
  have hL (k : ℕ) : MemLp (a (k + 1)) 2 P := (ha.hasGaussianLaw_eval k).memLp_two
  have hG := ha.hasGaussianLaw_tsum_mul_pow_succ_deriv hc ht
  have hF : (fun ω ↦ ∑' k, a k ω * t ^ k) =ᵐ[P]
      a 0 + fun ω ↦ ∑' k, a (k + 1) ω * t ^ (k + 1) :=
    (ae_tsum_mul_pow_eq_add_tsum_succ hL hc).mono fun ω hω ↦ hω t ht
  -- The derivative is a function of the `a (k + 1)`, so it is independent of `a 0`.
  have hi : IndepFun (a 0) (fun ω ↦ deriv (fun s ↦ ∑' k, a (k + 1) ω * s ^ (k + 1)) t) P :=
    (hind.comp (ψ := fun x : ℕ → ℝ ↦ ∑' k, x k * ((k + 1 : ℕ) * t ^ k)) measurable_id
      (by fun_prop)).congr .rfl (ha.ae_deriv_tsum_mul_pow_succ_eq_tsum hc ht).symm
  rw [← TauCeti.covariance_congr_ae hF.symm
      ((ae_deriv_tsum_mul_pow_succ_eq hL hc).mono fun ω hω ↦ hω t ht),
    covariance_add_left h0 hG.fst.memLp_two hG.snd.memLp_two,
    hi.covariance_eq_zero h0 hG.snd.memLp_two, zero_add]

end PowerSeries

end ProbabilityTheory.IsGaussianProcess

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g : ℕ → Ω → ℝ} {Y : Ω → ℝ}

/-- If the centred Gaussian variables `∑ i < n, bᵢ gᵢ`, of variances `∑ i < n, bᵢ²`, converge in
measure to `Y`, then `Y` is centred Gaussian and these variances converge to its variance. -/
private theorem exists_tendsto_sum_sq_and_hasLaw_gaussianReal (hi : iIndepFun g μ)
    (hg : ∀ i, HasLaw (g i) (gaussianReal 0 1) μ) (b : ℕ → ℝ)
    (hY : TendstoInMeasure μ (fun n ω ↦ ∑ i ∈ Finset.range n, b i * g i ω) atTop Y) :
    ∃ v : ℝ≥0, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, b i ^ 2) atTop (𝓝 (v : ℝ)) ∧
      HasLaw Y (gaussianReal 0 v) μ := by
  have := hi.isProbabilityMeasure
  have hlaw (n : ℕ) : HasLaw (fun ω ↦ ∑ i ∈ Finset.range n, b i * g i ω)
      (gaussianReal 0 (∑ i ∈ Finset.range n, ‖b i‖₊ ^ 2)) μ := by
    simpa using (hi.restrict (Finset.range n)).hasLaw_sum_mul_gaussianReal (fun i _ ↦ hg i) b
  have hdist := hY.tendstoInDistribution fun n ↦ (hlaw n).aemeasurable
  obtain ⟨m₀, v₀, hm, hv, heq⟩ := exists_tendsto_and_eq_gaussianReal_of_tendsto_charFun
    (l := atTop) (μ := μ.map Y) (m := fun _ ↦ 0)
    (v := fun n ↦ ∑ i ∈ Finset.range n, ‖b i‖₊ ^ 2) fun u ↦ by
      simpa only [(hlaw _).map_eq] using hdist.tendsto_charFun u
  obtain rfl : m₀ = 0 := tendsto_nhds_unique hm tendsto_const_nhds
  refine ⟨v₀, ?_, ⟨hdist.aemeasurable_limit, heq⟩⟩
  simpa [NNReal.coe_sum] using NNReal.tendsto_coe.2 hv

/-- **Limits in measure of real Gaussian series are Gaussian.** Let `gᵢ` be independent real
standard Gaussian variables. If the partial sums of `∑ i, bᵢ gᵢ` converge in measure to `Y`, then
`Y` is a centred real Gaussian variable with variance `𝔼 Y²`. -/
theorem hasLaw_of_tendstoInMeasure_sum_mul_gaussianReal (hi : iIndepFun g μ)
    (hg : ∀ i, HasLaw (g i) (gaussianReal 0 1) μ) (b : ℕ → ℝ)
    (hY : TendstoInMeasure μ (fun n ω ↦ ∑ i ∈ Finset.range n, b i * g i ω) atTop Y) :
    HasLaw Y (gaussianReal 0 (∫ ω, Y ω ^ 2 ∂μ).toNNReal) μ := by
  obtain ⟨v, -, hlaw⟩ := exists_tendsto_sum_sq_and_hasLaw_gaussianReal hi hg b hY
  rwa [hlaw.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero, Real.toNNReal_coe]

/-- **Variances of limits in measure of real Gaussian series.** Let `gᵢ` be independent real
standard Gaussian variables. If the partial sums of `∑ i, bᵢ gᵢ` converge in measure to `Y`, then
`∑ i, bᵢ² = 𝔼 Y²`. -/
theorem hasSum_sq_of_tendstoInMeasure_sum_mul_gaussianReal (hi : iIndepFun g μ)
    (hg : ∀ i, HasLaw (g i) (gaussianReal 0 1) μ) (b : ℕ → ℝ)
    (hY : TendstoInMeasure μ (fun n ω ↦ ∑ i ∈ Finset.range n, b i * g i ω) atTop Y) :
    HasSum (fun i ↦ b i ^ 2) (∫ ω, Y ω ^ 2 ∂μ) := by
  obtain ⟨v, hv, hlaw⟩ := exists_tendsto_sum_sq_and_hasLaw_gaussianReal hi hg b hY
  rw [hlaw.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero]
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ sq_nonneg _) _).2 hv

end ProbabilityTheory.iIndepFun

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section Series

variable {ι : Type*} {a : ι → Ω → ℝ}

/-- **The variance of a Gaussian series.** If independent Gaussian variables `a k` and
coefficients `b k` are such that `∑ k, a k * b k` converges almost surely, then its sum has
variance `∑ k, Var[a k] * b k ^ 2`, and this series converges. -/
theorem hasSum_variance_tsum_mul [Countable ι] (ha : ∀ k, HasGaussianLaw (a k) P)
    (hind : iIndepFun a P) {b : ι → ℝ} (hb : ∀ᵐ ω ∂P, Summable fun k ↦ a k ω * b k) :
    HasSum (fun k ↦ Var[a k; P] * b k ^ 2) Var[fun ω ↦ ∑' k, a k ω * b k; P] := by
  have := hind.isProbabilityMeasure
  have : (atTop : Filter (Finset ι)).NeBot := atTop_neBot
  have hvar (s : Finset ι) :
      Var[fun ω ↦ ∑ k ∈ s, a k ω * b k; P] = ∑ k ∈ s, Var[a k; P] * b k ^ 2 := by
    simpa only [mul_comm] using variance_weighted_coordinate_sum b (fun k _ ↦ (ha k).memLp_two)
      fun i _ j _ hij ↦ hind.indepFun hij
  have hG := hind.isGaussianProcess_of_hasGaussianLaw ha
  have hlim := tendsto_variance_of_ae_tendsto (l := atTop)
    (X := fun s ω ↦ ∑ k ∈ s, a k ω * b k) (fun s ↦ by
      simpa only [smul_eq_mul, mul_comm] using (hG.smul b).hasGaussianLaw_fun_sum (I := s))
    (hb.mono fun ω hω ↦ hω.hasSum)
  simp only [hvar] at hlim
  exact hlim

/-- **The covariance of two Gaussian series.** If independent Gaussian variables `a k` and
coefficients `b k`, `b' k` are such that `∑ k, a k * b k` and `∑ k, a k * b' k` converge almost
surely, then the covariance of their sums is `∑ k, Var[a k] * (b k * b' k)`, and this series
converges. -/
theorem hasSum_covariance_tsum_mul [Countable ι] (ha : ∀ k, HasGaussianLaw (a k) P)
    (hind : iIndepFun a P) {b b' : ι → ℝ} (hb : ∀ᵐ ω ∂P, Summable fun k ↦ a k ω * b k)
    (hb' : ∀ᵐ ω ∂P, Summable fun k ↦ a k ω * b' k) :
    HasSum (fun k ↦ Var[a k; P] * (b k * b' k))
      cov[fun ω ↦ ∑' k, a k ω * b k, fun ω ↦ ∑' k, a k ω * b' k; P] := by
  have := hind.isProbabilityMeasure
  set X := fun ω ↦ ∑' k, a k ω * b k
  set Y := fun ω ↦ ∑' k, a k ω * b' k
  have hsum : ∀ᵐ ω ∂P, Summable fun k ↦ a k ω * (b k + b' k) := by
    filter_upwards [hb, hb'] with ω hω hω'
    simpa only [mul_add] using hω.add hω'
  -- The sum of the two series is the series with coefficients `b + b'`.
  have hXY : (fun ω ↦ ∑' k, a k ω * (b k + b' k)) =ᵐ[P] fun ω ↦ X ω + Y ω := by
    filter_upwards [hb, hb'] with ω hω hω'
    simp only [X, Y, mul_add, hω.tsum_add hω']
  have hG (c : ι → ℝ) (hc : ∀ᵐ ω ∂P, Summable fun k ↦ a k ω * c k) :
      MemLp (fun ω ↦ ∑' k, a k ω * c k) 2 P :=
    (((hind.isGaussianProcess_of_hasGaussianLaw ha).tsum_mul
      (b := fun (_ : Unit) ↦ c) fun _ ↦ hc).hasGaussianLaw_eval ()).memLp_two
  have hadd := variance_fun_add (hG b hb) (hG b' hb')
  rw [← variance_congr hXY] at hadd
  -- Polarization: `cov[X, Y] = (Var[X + Y] - Var[X] - Var[Y]) / 2`.
  convert (((hasSum_variance_tsum_mul ha hind hsum).sub (hasSum_variance_tsum_mul ha hind hb)).sub
    (hasSum_variance_tsum_mul ha hind hb')).div_const 2 using 1
  · ext k
    ring
  · rw [hadd]
    ring

/-- For centred Gaussian variables `a k` of variances `c k`, a weighted series of the second moments
is summable if and only if the series of the variances with the same weights is. With the weights
`r ^ (2 * k)` this gives the moment condition for the random power series `∑ k, a k * t ^ k`. -/
theorem summable_integral_sq_mul_iff_of_hasLaw_gaussianReal {c : ι → ℝ≥0}
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P) (b : ι → ℝ) :
    (Summable fun k ↦ (∫ ω, a k ω ^ 2 ∂P) * b k) ↔ Summable fun k ↦ (c k : ℝ) * b k := by
  have hsq (k : ι) : ∫ ω, a k ω ^ 2 ∂P = c k := by simpa using (ha k).integral_sq_gaussianReal
  simp only [hsq]

end Series

section PowerSeries

/-- **Gaussian random power series.** Let `a k` be independent with laws `N(0, c k)`, and let
`R ∈ [0, ∞]` be such that `∑ k, c k r ^ (2 k) < ∞` for every `r < R`. Then almost surely
`∑ k, a k * t ^ k` converges for every `|t| < R`; on `{t | |t| < R}` its sum is a Gaussian process;
and the covariance of its values at `s` and `t` is `∑ k, c k (s t) ^ k`. -/
theorem randomPowerSeries_isGaussianProcess {a : ℕ → Ω → ℝ} {c : ℕ → ℝ≥0}
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P) (hind : iIndepFun a P) {R : ℝ≥0∞}
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k)) :
    (∀ᵐ ω ∂P, ∀ t : ℝ, ENNReal.ofReal |t| < R → Summable fun k ↦ a k ω * t ^ k) ∧
    IsGaussianProcess
      (fun (t : {t : ℝ // ENNReal.ofReal |t| < R}) ω ↦ ∑' k, a k ω * (t : ℝ) ^ k) P ∧
    ∀ s t : ℝ, ENNReal.ofReal |s| < R → ENNReal.ofReal |t| < R →
      cov[fun ω ↦ ∑' k, a k ω * s ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P] =
        ∑' k, (c k : ℝ) * (s * t) ^ k := by
  have hG (k : ℕ) : HasGaussianLaw (a k) P := (ha k).hasGaussianLaw
  have := hind.isProbabilityMeasure
  have h1 := ae_summable_mul_pow (fun k ↦ (hG k).memLp_two) fun r hr ↦
    (summable_integral_sq_mul_iff_of_hasLaw_gaussianReal ha _).2 (hc r hr)
  refine ⟨h1, (hind.isGaussianProcess_of_hasGaussianLaw hG).tsum_mul
    fun t ↦ h1.mono fun ω hω ↦ hω t t.property, fun s t hs ht ↦ ?_⟩
  refine ((hasSum_covariance_tsum_mul hG hind (h1.mono fun ω hω ↦ hω s hs)
    (h1.mono fun ω hω ↦ hω t ht)).tsum_eq.symm).trans (tsum_congr fun k ↦ ?_)
  rw [(ha k).variance_gaussianReal, mul_pow]

variable {a : ℕ → Ω → ℝ} {R : ℝ≥0∞}

/-- **The covariances of the derivatives of a Gaussian random power series.** Let `a k` be
independent Gaussian variables, and let `R ∈ [0, ∞]` be such that `∑ k, E[a k ²] r ^ (2 k) < ∞`
for every `r < R`. For `|s|, |t| < R`, the covariance of the derivatives `F⁽ⁱ⁾(s)` and `F⁽ʲ⁾(t)`
of the sum `F(x) = ∑' k, a k x ^ k` is the sum of the series
`∑ k, Var[a k] (k (k - 1) ⋯ (k - i + 1) s ^ (k - i)) (k (k - 1) ⋯ (k - j + 1) t ^ (k - j))`,
which converges. -/
theorem hasSum_covariance_iteratedDeriv_randomPowerSeries
    (ha : ∀ k, HasGaussianLaw (a k) P) (hind : iIndepFun a P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R →
      Summable fun k ↦ (∫ ω, a k ω ^ 2 ∂P) * (r : ℝ) ^ (2 * k))
    (i j : ℕ) {s t : ℝ} (hs : ENNReal.ofReal |s| < R) (ht : ENNReal.ofReal |t| < R) :
    HasSum (fun k ↦ Var[a k; P] *
        ((k.descFactorial i * s ^ (k - i)) * (k.descFactorial j * t ^ (k - j))))
      cov[fun ω ↦ iteratedDeriv i (fun x ↦ ∑' k, a k ω * x ^ k) s,
        fun ω ↦ iteratedDeriv j (fun x ↦ ∑' k, a k ω * x ^ k) t; P] := by
  have h := ae_hasSum_iteratedDeriv_tsum_mul_pow (fun k ↦ (ha k).memLp_two) hc
  rw [TauCeti.covariance_congr_ae (h.mono fun ω hω ↦ (hω i s hs).tsum_eq.symm)
    (h.mono fun ω hω ↦ (hω j t ht).tsum_eq.symm)]
  exact hasSum_covariance_tsum_mul ha hind (h.mono fun ω hω ↦ (hω i s hs).summable)
    (h.mono fun ω hω ↦ (hω j t ht).summable)

end PowerSeries

end TauCeti.Probability

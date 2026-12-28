/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Probability.RandomPolynomial.PowerSeries
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.MeanVariance
import TauCeti.Probability.Distributions.Gaussian.Series
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.RandomField.Excursion.KacRice.IndependentLevel

/-!
# The mean number of real zeros of a Gaussian random power series

Let `F(t) = ∑ k, a k t ^ k` with independent centred Gaussian coefficients `a k` of variances `c k`,
where `∑ k, c k r ^ (2 k) < ∞` for every `r < R`. This file proves that the mean number of zeros of
`F` in a Borel subset `B` of `{t | |t| < R}` on which `Var F(t)` is positive is the integral over
`B` of the Edelman–Kostlan intensity

`π⁻¹ (Var F(t) Var F'(t) - cov(F(t), F'(t))²) ^ (1/2) / Var F(t)`,

and evaluates it for the two classical series. With standard normal coefficients the zeros in
`(-1, 1)` have intensity `1 / (π (1 - t²))`. With variances `1 / k!` the series is a random entire
function, and its zeros are spread over the line with the constant intensity `1 / π`.

If `c 0 ≠ 0`, then the constant coefficient `a 0` is independent of the rest `G = F - a 0` of the
series, and the zeros of `F` are the points where `G` attains the random level `-a 0`. So the mean
count is given by the Kac–Rice formula at an independent random level,
`TauCeti.lintegral_encard_zeros_add_eq_of_hasLaw_gaussianReal`. If `c 0 = 0`, let `m` be the least
degree with `c m ≠ 0`. Then almost surely `F(t) = t ^ m H(t)`, where the series `H` has the constant
coefficient `a m`. Away from `0` the series `F` and `H` have the same zeros and the same intensity.
The point `0` itself has to be excluded, since it is almost surely a zero of `F`.

## Main results

* `TauCeti.Probability.lintegral_encard_zeros_randomPowerSeries`: the general formula.
* `TauCeti.Probability.lintegral_encard_zeros_randomPowerSeries_of_variance_one`: standard normal
  coefficients, on a Borel subset of `(-1, 1)`.
* `TauCeti.Probability.lintegral_encard_zeros_Icc_randomPowerSeries_of_variance_one`: standard
  normal coefficients, on `[x, y] ⊆ (-1, 1)`, in closed form.
* `TauCeti.Probability.lintegral_encard_zeros_randomPowerSeries_of_variance_inv_factorial`:
  variances `1 / k!`.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer. Math.
  Soc. (N.S.) 32 (1995), 1–37, Theorem 3.1 and §§3.2, 3.2.1 and 3.2.3.
-/

public section

open Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {a : ℕ → Ω → ℝ} {c : ℕ → ℝ≥0}
  {R : ℝ≥0∞}

/-- The formula when the constant coefficient has nonzero variance. The zeros of the series are then
the points where the rest of it attains an independent Gaussian level. -/
private theorem lintegral_encard_zeros_of_coeff_zero_ne_zero
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P) (hind : iIndepFun a P) (hc0 : c 0 ≠ 0)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k))
    {B : Set ℝ} (hB : MeasurableSet B) (hBR : ∀ t ∈ B, ENNReal.ofReal |t| < R) :
    ∫⁻ ω, {t ∈ B | ∑' k, a k ω * t ^ k = 0}.encard ∂P =
      ∫⁻ t in B, ENNReal.ofReal
        (√(cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P] *
              cov[fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t,
                fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] -
            cov[fun ω ↦ ∑' k, a k ω * t ^ k,
              fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] ^ 2) /
          (π * cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P])) := by
  have hA : IsGaussianProcess a P :=
    hind.isGaussianProcess_of_hasGaussianLaw fun k ↦ (ha k).hasGaussianLaw
  have hG : IsGaussianProcess (fun k ↦ a (k + 1)) P := hA.comp_right Nat.succ
  have hmean (k : ℕ) : P[a (k + 1)] = 0 := (ha (k + 1)).integral_gaussianReal
  have hL (k : ℕ) : MemLp (a k) 2 P := (ha k).hasGaussianLaw.memLp_two
  have hc' (r : ℝ≥0) (hr : (r : ℝ≥0∞) < R) :
      Summable fun k ↦ (∫ ω, a k ω ^ 2 ∂P) * (r : ℝ) ^ (2 * k) :=
    (summable_integral_sq_mul_iff_of_hasLaw_gaussianReal ha _).2 (hc r hr)
  have hi : IndepFun (fun ω k ↦ a (k + 1) ω) (a 0) P :=
    (hind.indepFun_compl_singleton (fun k ↦ (ha k).aemeasurable) 0).comp
      (φ := fun (x : {j : ℕ // j ≠ 0} → ℝ) (k : ℕ) ↦ x ⟨k + 1, k.succ_ne_zero⟩)
      (by fun_prop) measurable_id
  -- The zeros of the series are the points where the rest of it attains the level `-a 0`.
  have hset : ∀ᵐ ω ∂P, ({t ∈ B | ∑' k, a k ω * t ^ k = 0}.encard : ℝ≥0∞) =
      {t ∈ B | a 0 ω + ∑' k, a (k + 1) ω * t ^ (k + 1) = 0}.encard := by
    filter_upwards [ae_tsum_mul_pow_eq_add_tsum_succ (fun k ↦ hL (k + 1)) hc'] with ω hω
    congr 2
    ext t
    exact and_congr_right fun ht ↦ by rw [hω t (hBR t ht)]
  rw [lintegral_congr_ae hset,
    lintegral_encard_zeros_add_eq_of_hasLaw_gaussianReal (X := fun ω k ↦ a (k + 1) ω)
      (G := fun t x ↦ ∑' k, x k * t ^ (k + 1)) hc0 (ha 0)
      (.of_eval fun k ↦ (ha (k + 1)).aemeasurable) hi (by fun_prop) hB
      ((ae_map_analyticOnNhd_tsum_mul_pow_succ (fun k ↦ hL (k + 1)) hc').mono
        fun x hx t ht ↦ (hx t (hBR t ht)).differentiableAt)
      (fun t ht ↦ hG.hasGaussianLaw_tsum_mul_pow_succ_deriv hc' (hBR t ht))
      (fun t ht ↦ hG.integral_tsum_mul_pow_succ hmean hc' (hBR t ht))
      fun t ht ↦ hG.integral_deriv_tsum_mul_pow_succ hmean hc' (hBR t ht)]
  refine setLIntegral_congr_fun hB fun t ht ↦ ?_
  have hF := hA.iteratedDeriv_tsum_mul_pow hc'
  have hF0 := (hF.hasGaussianLaw_eval (0, ⟨t, hBR t ht⟩)).aemeasurable
  have hF1 := (hF.hasGaussianLaw_eval (1, ⟨t, hBR t ht⟩)).aemeasurable
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at hF0 hF1
  dsimp only
  rw [covariance_self hF0, covariance_self hF1,
    ← hG.add_variance_tsum_mul_pow_succ (hL 0) hi.symm hc' (hBR t ht), (ha 0).variance_gaussianReal,
    hG.covariance_tsum_mul_pow_succ_deriv (hL 0) hi.symm hc' (hBR t ht),
    variance_congr ((ae_deriv_tsum_mul_pow_succ_eq (fun k ↦ hL (k + 1)) hc').mono
      fun ω hω ↦ hω t (hBR t ht))]

/-- If the variances `c k` vanish for `k < m`, then almost surely `t ^ m` can be taken out of the
series. -/
private theorem ae_tsum_mul_pow_eq_pow_mul (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P) {m : ℕ}
    (hm : ∀ k < m, c k = 0) :
    ∀ᵐ ω ∂P, ∀ x : ℝ, ∑' k, a k ω * x ^ k = x ^ m * ∑' k, a (k + m) ω * x ^ k := by
  have h0 : ∀ᵐ ω ∂P, ∀ k < m, a k ω = 0 :=
    ae_all_iff.2 fun k ↦ Filter.eventually_imp_distrib_left.2 fun hk ↦ by
      have h := ha k
      rw [hm k hk, gaussianReal_zero_var] at h
      exact h.ae_eq_of_dirac
  filter_upwards [h0] with ω hω x
  rw [← tsum_mul_left, ← (add_left_injective m).tsum_eq fun k hk ↦ ?_]
  · exact tsum_congr fun k ↦ by ring
  · have hkm : m ≤ k := not_lt.1 fun h ↦ hk (by simp [hω k h])
    exact ⟨k - m, Nat.sub_add_cancel hkm⟩

/-- The variances of the series divided by `t ^ m` satisfy the same summability condition. -/
private theorem summable_add_mul_pow
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k)) (m : ℕ)
    (r : ℝ≥0) (hr : (r : ℝ≥0∞) < R) : Summable fun k ↦ (c (k + m) : ℝ) * (r : ℝ) ^ (2 * k) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp_all
  · refine (((summable_nat_add_iff m).2 (hc r hr)).mul_right ((r : ℝ) ^ (2 * m))⁻¹).congr fun k ↦ ?_
    have : (r : ℝ) ≠ 0 := by exact_mod_cast hr0
    rw [mul_add, pow_add]
    field_simp

/-- **The mean number of zeros of a Gaussian random power series.** Let `a k` be independent with
laws `N(0, c k)`, let `R ∈ [0, ∞]` be such that `∑ k, c k r ^ (2 k) < ∞` for every `r < R`, and let
`F(x) = ∑' k, a k x ^ k`. Let `B` be a Borel set of points `t` with `|t| < R` at which some term
`a k t ^ k` has nonzero variance, that is, `F(t)` has positive variance. Then the mean number of
zeros of `F` in `B` is the integral over `B` of the Edelman–Kostlan intensity
`(Var F(t) Var F'(t) - cov(F(t), F'(t))²) ^ (1/2) / (π Var F(t))`. Both sides may be infinite.

If `c 0 ≠ 0`, the hypothesis on the variance holds for every `B`. It cannot be dropped: if
`c 0 = 0`, then `0` is almost surely a zero of `F`, and the formula fails for `B = {0}`. -/
theorem lintegral_encard_zeros_randomPowerSeries
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P) (hind : iIndepFun a P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k))
    {B : Set ℝ} (hB : MeasurableSet B) (hBR : ∀ t ∈ B, ENNReal.ofReal |t| < R)
    (hq : ∀ t ∈ B, ∃ k, c k ≠ 0 ∧ t ^ k ≠ 0) :
    ∫⁻ ω, {t ∈ B | ∑' k, a k ω * t ^ k = 0}.encard ∂P =
      ∫⁻ t in B, ENNReal.ofReal
        (√(cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P] *
              cov[fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t,
                fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] -
            cov[fun ω ↦ ∑' k, a k ω * t ^ k,
              fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] ^ 2) /
          (π * cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P])) := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · simp
  have hex : ∃ k, c k ≠ 0 := (hq s hs).imp fun _ h ↦ h.1
  -- Divide the series by `t ^ m`, where `m` is the least degree of a nonzero variance.
  set m := Nat.find hex
  have hm : c m ≠ 0 := Nat.find_spec hex
  have hBm (t : ℝ) (ht : t ∈ B) : t ^ m ≠ 0 := by
    obtain ⟨k, hk, hk0⟩ := hq t ht
    rcases eq_or_ne t 0 with rfl | ht0
    · have hk' : k = 0 := by_contra fun h ↦ hk0 (zero_pow h)
      simp [show m = 0 from Nat.le_zero.1 (hk' ▸ Nat.find_min' hex hk)]
    · exact pow_ne_zero m ht0
  have ha' (k : ℕ) : HasLaw (a (k + m)) (gaussianReal 0 (c (k + m))) P := ha (k + m)
  have hind' : iIndepFun (fun k ↦ a (k + m)) P := hind.precomp (add_left_injective m)
  have hL (k : ℕ) : MemLp (a (k + m)) 2 P := (ha' k).hasGaussianLaw.memLp_two
  have hc' := summable_add_mul_pow hc m
  have hc'' (r : ℝ≥0) (hr : (r : ℝ≥0∞) < R) :=
    (summable_integral_sq_mul_iff_of_hasLaw_gaussianReal ha' _).2 (hc' r hr)
  have hfac := ae_tsum_mul_pow_eq_pow_mul ha fun k hk ↦ not_not.1 (Nat.find_min hex hk)
  have hset : ∀ᵐ ω ∂P, ({t ∈ B | ∑' k, a k ω * t ^ k = 0}.encard : ℝ≥0∞) =
      {t ∈ B | ∑' k, a (k + m) ω * t ^ k = 0}.encard := by
    filter_upwards [hfac] with ω hω
    congr 2
    ext t
    exact and_congr_right fun ht ↦ by rw [hω t, mul_eq_zero, or_iff_right (hBm t ht)]
  rw [lintegral_congr_ae hset, lintegral_encard_zeros_of_coeff_zero_ne_zero ha' hind'
    (by simpa using hm) hc' hB hBR]
  refine setLIntegral_congr_fun hB fun t ht ↦ ?_
  have hF := (hind'.isGaussianProcess_of_hasGaussianLaw fun k ↦
    (ha' k).hasGaussianLaw).iteratedDeriv_tsum_mul_pow hc''
  have hF0 := (hF.hasGaussianLaw_eval (0, ⟨t, hBR t ht⟩)).memLp_two
  have hF1 := (hF.hasGaussianLaw_eval (1, ⟨t, hBR t ht⟩)).memLp_two
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at hF0 hF1
  have hval : (fun ω ↦ ∑' k, a k ω * t ^ k) =ᵐ[P]
      fun ω ↦ t ^ m * ∑' k, a (k + m) ω * t ^ k := hfac.mono fun ω hω ↦ hω t
  have hder : (fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t) =ᵐ[P]
      fun ω ↦ m * t ^ (m - 1) * ∑' k, a (k + m) ω * t ^ k +
        t ^ m * deriv (fun x ↦ ∑' k, a (k + m) ω * x ^ k) t := by
    filter_upwards [hfac, ae_analyticOnNhd_tsum_mul_pow hL hc''] with ω hω hana
    rw [funext hω]
    exact ((hasDerivAt_pow m t).fun_mul (hana t (hBR t ht)).differentiableAt.hasDerivAt).deriv
  have := hind.isProbabilityMeasure
  rw [covariance_congr_ae hval hval, covariance_congr_ae hder hder, covariance_congr_ae hval hder,
    zeroIntensity_mul hF0 hF1 (hBm t ht)]

/-! ### The two classical series -/

/-- **The zeros of the power series with standard normal coefficients.** Let `a k` be independent
standard normal variables. The mean number of zeros of `∑' k, a k t ^ k` in a Borel subset `B` of
`(-1, 1)` is `∫_B 1 / (π (1 - t²))`. -/
theorem lintegral_encard_zeros_randomPowerSeries_of_variance_one
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 1) P) (hind : iIndepFun a P) {B : Set ℝ}
    (hB : MeasurableSet B) (hB1 : B ⊆ Ioo (-1) 1) :
    ∫⁻ ω, {t ∈ B | ∑' k, a k ω * t ^ k = 0}.encard ∂P =
      ∫⁻ t in B, ENNReal.ofReal (1 / (π * (1 - t ^ 2))) := by
  have habs (t : ℝ) (ht : t ∈ B) : |t| < 1 := abs_lt.2 (hB1 ht)
  rw [lintegral_encard_zeros_randomPowerSeries (R := 1) (c := fun _ ↦ 1) ha hind ?_ hB
    (fun t ht ↦ ENNReal.ofReal_lt_one.2 (habs t ht)) fun _ _ ↦ ⟨0, by simp⟩]
  · exact setLIntegral_congr_fun hB fun t ht ↦ by
      rw [zeroIntensity_randomPowerSeries_of_variance_one ha hind (habs t ht)]
  · intro r hr
    have hr' : (r : ℝ) ^ 2 < 1 := pow_lt_one₀ r.coe_nonneg (by exact_mod_cast hr) two_ne_zero
    simpa [pow_mul] using summable_geometric_of_lt_one (sq_nonneg (r : ℝ)) hr'

/-- **The zeros of the power series with standard normal coefficients in an interval.** Let `a k` be
independent standard normal variables. For `-1 < x ≤ y < 1` the mean number of zeros of
`∑' k, a k t ^ k` in `[x, y]` is `(2 π)⁻¹ log ((1 - x) (1 + y) / ((1 + x) (1 - y)))`. -/
theorem lintegral_encard_zeros_Icc_randomPowerSeries_of_variance_one
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 1) P) (hind : iIndepFun a P) {x y : ℝ} (hx : -1 < x)
    (hxy : x ≤ y) (hy : y < 1) :
    ∫⁻ ω, {t ∈ Icc x y | ∑' k, a k ω * t ^ k = 0}.encard ∂P =
      ENNReal.ofReal ((2 * π)⁻¹ * log ((1 - x) * (1 + y) / ((1 + x) * (1 - y)))) := by
  rw [lintegral_encard_zeros_randomPowerSeries_of_variance_one ha hind measurableSet_Icc
    (Icc_subset_Ioo hx hy), setLIntegral_Icc_one_div_pi_mul_one_sub_sq hx hxy hy]

open scoped Nat in
/-- **The zeros of the random entire series with variances `1 / k!`.** Let `a k` be independent
centred normal variables of variances `1 / k!`. Then the mean number of zeros of `∑' k, a k t ^ k`
in a Borel set `B ⊆ ℝ` is `volume B / π`. -/
theorem lintegral_encard_zeros_randomPowerSeries_of_variance_inv_factorial
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (k ! : ℝ≥0)⁻¹) P) (hind : iIndepFun a P) {B : Set ℝ}
    (hB : MeasurableSet B) :
    ∫⁻ ω, {t ∈ B | ∑' k, a k ω * t ^ k = 0}.encard ∂P =
      volume B * ENNReal.ofReal (1 / π) := by
  have hc (r : ℝ≥0) (_ : (r : ℝ≥0∞) < ⊤) :
      Summable fun k ↦ (((k ! : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (r : ℝ) ^ (2 * k) := by
    simpa [pow_mul, div_eq_inv_mul] using Real.summable_pow_div_factorial ((r : ℝ) ^ 2)
  rw [lintegral_encard_zeros_randomPowerSeries ha hind hc hB (fun _ _ ↦ ENNReal.ofReal_lt_top)
    fun _ _ ↦ ⟨0, by simp⟩]
  simp only [zeroIntensity_randomPowerSeries_of_variance_inv_factorial ha hind]
  rw [setLIntegral_const, mul_comm]

end TauCeti.Probability

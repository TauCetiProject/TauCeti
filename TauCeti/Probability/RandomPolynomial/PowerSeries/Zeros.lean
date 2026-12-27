/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Probability.RandomPolynomial.PowerSeries
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Series
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.Sign
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.RandomField.Excursion.KacRice.IndependentLevel

/-!
# The mean number of real zeros of a Gaussian random power series

Let `F(t) = ∑ k, a k t ^ k` be a power series whose coefficients `a k` are independent centred
Gaussian variables of variances `c k`, with `∑ k, c k r ^ (2 k) < ∞` for every `r < R`. If
`c 0 ≠ 0`, then the mean number of zeros of `F` in a Borel subset of `{t | |t| < R}` is the integral
of the Edelman–Kostlan intensity

`(Var F(t) Var F'(t) - cov(F(t), F'(t))²) ^ (1/2) / (π Var F(t))`.

For the two classical series this intensity is known in closed form. With standard normal
coefficients the zeros in `(-1, 1)` have intensity `1 / (π (1 - t²))`. With variances `1 / k!` the
zeros are spread over the whole line with constant intensity `1 / π`.

The constant coefficient `a 0` is independent of the rest `G(t) = F(t) - a 0` of the series, so the
zeros of `F` are the points where `G` attains an independent Gaussian level, and the Kac–Rice
formula at such a level (`TauCeti.lintegral_encard_zeros_add_eq_of_hasLaw_gaussianReal`) applies. It
asks only that the paths of `G` be differentiable. In particular there is no hypothesis on the
modulus of continuity of `F'` or on the joint law of `F(t)` and `F'(t)`, which may be degenerate.

## Main results

* `TauCeti.Probability.lintegral_encard_zeros_randomPowerSeries_eq`: the mean number of zeros for
  any variances `c` with `c 0 ≠ 0`.
* `TauCeti.Probability.lintegral_encard_zeros_randomPowerSeries_of_variance_one`: standard normal
  coefficients, on a Borel subset of `(-1, 1)`.
* `TauCeti.Probability.lintegral_encard_zeros_Icc_randomPowerSeries_of_variance_one`: standard
  normal coefficients, on `[x, y] ⊆ (-1, 1)`, in closed form.
* `TauCeti.Probability.lintegral_encard_zeros_randomPowerSeries_of_variance_inv_factorial`:
  variances `1 / k!`, on a Borel subset of `ℝ`.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer. Math.
  Soc. (N.S.) 32 (1995), 1–37, Theorem 3.1 and §§3.2.1 and 3.2.3.
-/

public section

open Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {a : ℕ → Ω → ℝ} {c : ℕ → ℝ≥0}
  {R : ℝ≥0∞}

/-- A weighted series of independent centred Gaussian variables has mean `0`: changing the signs of
all the variables does not change their joint law. Wherever the series diverges its value is `0`. -/
private theorem integral_tsum_mul_eq_zero (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P)
    (hind : iIndepFun a P) (w : ℕ → ℝ) : ∫ ω, ∑' k, a k ω * w k ∂P = 0 := by
  have hs (k : ℕ) : IdentDistrib (fun ω ↦ -a k ω) (a k) P P :=
    ⟨(ha k).aemeasurable.neg, (ha k).aemeasurable, by
      rw [(ha k).map_eq]
      simpa [Pi.neg_def] using (gaussianReal_neg (ha k)).map_eq⟩
  have h := ((hind.identDistrib_pi_neg_ite hs fun _ ↦ True).comp
    (by fun_prop : Measurable fun x : ℕ → ℝ ↦ ∑' k, x k * w k)).integral_eq
  simp only [Function.comp_def, ite_true, neg_mul, tsum_neg, integral_neg] at h
  linarith

/-! ### Removing the constant coefficient

Replacing `a 0` by `0` keeps the coefficients independent and centred Gaussian, so the series
without its constant coefficient is again a Gaussian random power series. -/

private theorem hasLaw_update_zero (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P)
    (hind : iIndepFun a P) (k : ℕ) :
    HasLaw (update a 0 0 k) (gaussianReal 0 (update c 0 0 k)) P := by
  have := hind.isProbabilityMeasure
  rcases eq_or_ne k 0 with rfl | hk
  · exact ⟨by simp [Pi.zero_def], by simp [Pi.zero_def]⟩
  · simpa [hk] using ha k

private theorem iIndepFun_update_zero (hind : iIndepFun a P) : iIndepFun (update a 0 0) P := by
  convert hind.comp (fun k (x : ℝ) ↦ if k = 0 then 0 else x) fun k ↦ ?_ using 2 with k
  · rcases eq_or_ne k 0 with rfl | hk
    · ext; simp
    · ext; simp [hk]
  · split_ifs <;> fun_prop

private theorem indepFun_update_zero (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P)
    (hind : iIndepFun a P) : IndepFun (fun ω k ↦ update a 0 0 k ω) (a 0) P := by
  have h := (hind.indepFun_compl_singleton (fun k ↦ (ha k).aemeasurable) 0).comp
    (φ := fun z k ↦ if h : k = 0 then (0 : ℝ) else z ⟨k, h⟩) (ψ := id)
    (.of_eval fun k ↦ by split_ifs <;> fun_prop) measurable_id
  convert h using 1
  · ext ω k
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [hk]
  · rfl

private theorem summable_update_zero {u : ℕ → ℝ} (h : Summable fun k ↦ (c k : ℝ) * u k) :
    Summable fun k ↦ (update c 0 0 k : ℝ) * u k := by
  refine (h.update 0 0).congr fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp [hk]

/-- The moment condition of the general results on random power series, for centred Gaussian
coefficients. -/
private theorem summable_integral_sq_mul (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k)) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < R) : Summable fun k ↦ (∫ ω, a k ω ^ 2 ∂P) * (r : ℝ) ^ (2 * k) := by
  have hsq (k : ℕ) : ∫ ω, a k ω ^ 2 ∂P = c k := by simpa using (ha k).integral_sq_gaussianReal
  simpa only [hsq] using hc r hr

/-- Almost surely the series converges at every `|t| < R`, and its derivative is the sum of the
termwise derivatives. -/
private theorem ae_summable_and_hasSum_deriv (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, ENNReal.ofReal |t| < R → (Summable fun k ↦ a k ω * t ^ k) ∧
      HasSum (fun k ↦ a k ω * (k * t ^ (k - 1))) (deriv (fun x ↦ ∑' k, a k ω * x ^ k) t) := by
  filter_upwards [ae_hasSum_iteratedDeriv_tsum_mul_pow
    (fun k ↦ (ha k).hasGaussianLaw.memLp_two) (summable_integral_sq_mul ha hc)] with ω hω t ht
  exact ⟨by simpa using (hω 0 t ht).summable, by simpa using hω 1 t ht⟩

/-- The value and the derivative of a Gaussian random power series at a point are jointly Gaussian
and centred. -/
private theorem hasGaussianLaw_and_integral_eq_zero
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P) (hind : iIndepFun a P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k)) {t : ℝ}
    (ht : ENNReal.ofReal |t| < R) :
    HasGaussianLaw
        (fun ω ↦ (∑' k, a k ω * t ^ k, deriv (fun x ↦ ∑' k, a k ω * x ^ k) t)) P ∧
      ∫ ω, ∑' k, a k ω * t ^ k ∂P = 0 ∧
      ∫ ω, deriv (fun x ↦ ∑' k, a k ω * x ^ k) t ∂P = 0 := by
  have h := ae_summable_and_hasSum_deriv ha hc
  refine ⟨?_, integral_tsum_mul_eq_zero ha hind _, ?_⟩
  · have hG := (hind.isGaussianProcess_of_hasGaussianLaw fun k ↦ (ha k).hasGaussianLaw).tsum_mul
      (b := fun (i : Bool) k ↦ if i then (k : ℝ) * t ^ (k - 1) else t ^ k) fun i ↦ by
        filter_upwards [h] with ω hω
        cases i
        · simpa using (hω t ht).1
        · simpa using (hω t ht).2.summable
    refine (hG.hasGaussianLaw_prodMk (s := false) (t := true)).congr ?_
    filter_upwards [h] with ω hω
    simp [(hω t ht).2.tsum_eq]
  · rw [← integral_tsum_mul_eq_zero ha hind fun k ↦ k * t ^ (k - 1)]
    exact integral_congr_ae (h.mono fun ω hω ↦ (hω t ht).2.tsum_eq.symm)

/-- The constant coefficient contributes its variance to that of the value of the series, and
nothing to the covariances with the derivative. -/
private theorem covariance_eq_update_zero (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P)
    (hind : iIndepFun a P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k)) {t : ℝ}
    (ht : ENNReal.ofReal |t| < R) :
    cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P] =
        c 0 + cov[fun ω ↦ ∑' k, update a 0 0 k ω * t ^ k,
          fun ω ↦ ∑' k, update a 0 0 k ω * t ^ k; P] ∧
      cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] =
        cov[fun ω ↦ ∑' k, update a 0 0 k ω * t ^ k,
          fun ω ↦ deriv (fun x ↦ ∑' k, update a 0 0 k ω * x ^ k) t; P] ∧
      cov[fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t,
          fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] =
        cov[fun ω ↦ deriv (fun x ↦ ∑' k, update a 0 0 k ω * x ^ k) t,
          fun ω ↦ deriv (fun x ↦ ∑' k, update a 0 0 k ω * x ^ k) t; P] := by
  obtain ⟨h00, h01, h11⟩ := hasSum_covariance_valueDeriv_randomPowerSeries ha hind hc ht ht
  obtain ⟨g00, g01, g11⟩ := hasSum_covariance_valueDeriv_randomPowerSeries
    (hasLaw_update_zero ha hind) (iIndepFun_update_zero hind)
    (fun r hr ↦ summable_update_zero (hc r hr)) ht ht
  refine ⟨h00.unique ((g00.add (hasSum_ite_eq 0 (c 0 : ℝ))).congr_fun fun k ↦ ?_) |>.trans
    (add_comm _ _), h01.unique (g01.congr_fun fun k ↦ ?_), h11.unique (g11.congr_fun fun k ↦ ?_)⟩
  all_goals
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [hk]

/-- Separating the constant coefficient of a convergent power series. -/
private theorem tsum_eq_add_tsum_update_zero {ω : Ω} {t : ℝ}
    (h : Summable fun k ↦ a k ω * t ^ k) :
    ∑' k, a k ω * t ^ k = a 0 ω + ∑' k, update a 0 0 k ω * t ^ k := by
  rw [h.tsum_eq_add_tsum_ite 0]
  congr 1
  · simp
  · refine tsum_congr fun k ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [hk]

/-- **The mean number of zeros of a Gaussian random power series.** Let `a k` be independent with
laws `N(0, c k)`, and let `R ∈ [0, ∞]` be such that `∑ k, c k r ^ (2 k) < ∞` for every `r < R`. If
`c 0 ≠ 0`, then the mean number of zeros of `F(t) = ∑' k, a k t ^ k` in a Borel subset `B` of
`{t | |t| < R}` is the integral over `B` of the Edelman–Kostlan intensity
`(Var F(t) Var F'(t) - cov(F(t), F'(t))²) ^ (1/2) / (π Var F(t))`. Both sides may be infinite.

The hypothesis `c 0 ≠ 0` says that `F(t)` has positive variance for every `t`. Without it `0` is
almost surely a zero of `F`, and the formula fails for `B = {0}`. -/
theorem lintegral_encard_zeros_randomPowerSeries_eq
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P) (hind : iIndepFun a P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k))
    (hc0 : c 0 ≠ 0) {B : Set ℝ} (hB : MeasurableSet B) (hBR : ∀ t ∈ B, ENNReal.ofReal |t| < R) :
    ∫⁻ ω, {t ∈ B | ∑' k, a k ω * t ^ k = 0}.encard ∂P =
      ∫⁻ t in B, ENNReal.ofReal
        (√(cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P] *
              cov[fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t,
                fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] -
            cov[fun ω ↦ ∑' k, a k ω * t ^ k,
              fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] ^ 2) /
          (π * cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P])) := by
  -- `b` is the sequence of coefficients with `a 0` replaced by `0`, of variances `c'`.
  set b : ℕ → Ω → ℝ := update a 0 0
  set c' : ℕ → ℝ≥0 := update c 0 0
  have hb (k : ℕ) : HasLaw (b k) (gaussianReal 0 (c' k)) P := hasLaw_update_zero ha hind k
  have hbind : iIndepFun b P := iIndepFun_update_zero hind
  have hc' : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c' k : ℝ) * (r : ℝ) ^ (2 * k) :=
    fun r hr ↦ summable_update_zero (hc r hr)
  have hX : AEMeasurable (fun ω k ↦ b k ω) P := .of_eval fun k ↦ (hb k).aemeasurable
  have hbG (t : ℝ) (ht : t ∈ B) :=
    hasGaussianLaw_and_integral_eq_zero hb hbind hc' (hBR t ht)
  have hset : ∀ᵐ ω ∂P, {t ∈ B | ∑' k, a k ω * t ^ k = 0} =
      {t ∈ B | a 0 ω + ∑' k, b k ω * t ^ k = 0} := by
    filter_upwards [ae_summable_and_hasSum_deriv ha hc] with ω hω
    ext t
    refine and_congr_right fun ht ↦ ?_
    rw [tsum_eq_add_tsum_update_zero (hω t (hBR t ht)).1]
  rw [lintegral_congr_ae (hset.mono fun ω hω ↦ by rw [hω]),
    lintegral_encard_zeros_add_eq_of_hasLaw_gaussianReal (X := fun ω k ↦ b k ω)
      (G := fun t x ↦ ∑' k, x k * t ^ k) hc0 (ha 0) hX (indepFun_update_zero ha hind)
      (by fun_prop) hB]
  · refine setLIntegral_congr_fun hB fun t ht ↦ ?_
    obtain ⟨h00, h01, h11⟩ := covariance_eq_update_zero ha hind hc (hBR t ht)
    rw [h00, h01, h11, covariance_self (hbG t ht).1.fst.aemeasurable,
      covariance_self (hbG t ht).1.snd.aemeasurable]
  · -- Under the law of `b` on `ℕ → ℝ` the coordinates have the laws of the `b k`.
    have hlaw (k : ℕ) : HasLaw (fun x : ℕ → ℝ ↦ x k) (gaussianReal 0 (c' k))
        (P.map fun ω k ↦ b k ω) :=
      ⟨(measurable_pi_apply k).aemeasurable, by
        rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply k).aemeasurable hX]
        exact (hb k).map_eq⟩
    filter_upwards [ae_analyticOnNhd_tsum_mul_pow (fun k ↦ (hlaw k).hasGaussianLaw.memLp_two)
      (summable_integral_sq_mul hlaw hc')] with x hx t ht
    exact (hx t (hBR t ht)).differentiableAt
  · exact fun t ht ↦ (hbG t ht).1
  · exact fun t ht ↦ (hbG t ht).2.1
  · exact fun t ht ↦ (hbG t ht).2.2

/-- **The zeros of the power series with standard normal coefficients.** Let `a k` be independent
standard normal variables. The mean number of zeros of `∑' k, a k t ^ k` in a Borel subset `B` of
`(-1, 1)` is `∫_B 1 / (π (1 - t²))`. -/
theorem lintegral_encard_zeros_randomPowerSeries_of_variance_one
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 1) P) (hind : iIndepFun a P) {B : Set ℝ}
    (hB : MeasurableSet B) (hB1 : B ⊆ Ioo (-1) 1) :
    ∫⁻ ω, {t ∈ B | ∑' k, a k ω * t ^ k = 0}.encard ∂P =
      ∫⁻ t in B, ENNReal.ofReal (1 / (π * (1 - t ^ 2))) := by
  have habs (t : ℝ) (ht : t ∈ B) : |t| < 1 := abs_lt.2 (hB1 ht)
  rw [lintegral_encard_zeros_randomPowerSeries_eq (R := 1) (c := fun _ ↦ 1) ha hind ?_ one_ne_zero
    hB fun t ht ↦ ENNReal.ofReal_lt_one.2 (habs t ht)]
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
      ENNReal.ofReal (log ((1 - x) * (1 + y) / ((1 + x) * (1 - y))) / (2 * π)) := by
  have hsub : uIcc x y ⊆ Ioo (-1) 1 := by
    rw [uIcc_of_le hxy]
    exact Icc_subset_Ioo hx hy
  have hpos (t : ℝ) (ht : t ∈ uIcc x y) : 0 < 1 - t ^ 2 :=
    sub_pos.2 ((sq_lt_one_iff_abs_lt_one t).2 (abs_lt.2 (hsub ht)))
  have hcont : ContinuousOn (fun t : ℝ ↦ 1 / (π * (1 - t ^ 2))) (uIcc x y) :=
    continuousOn_const.div (by fun_prop) fun t ht ↦ (mul_pos pi_pos (hpos t ht)).ne'
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ π⁻¹ * artanh t)
    (f' := fun t ↦ 1 / (π * (1 - t ^ 2))) (fun t ht ↦ by
      simpa [mul_comm] using (hasDerivAt_artanh (hsub ht)).const_mul π⁻¹)
    hcont.intervalIntegrable
  rw [lintegral_encard_zeros_randomPowerSeries_of_variance_one ha hind measurableSet_Icc
      (Icc_subset_Ioo hx hy), ← restrict_Ioo_eq_restrict_Icc,
    setLIntegral_Ioo_ofReal_eq_ofReal_intervalIntegral hxy hcont.intervalIntegrable
      fun t ht ↦ (one_div_pos.2 (mul_pos pi_pos
        (hpos t (Icc_subset_uIcc (Ioo_subset_Icc_self ht))))).le,
    hint, artanh_eq_half_log ⟨hx.le, hxy.trans hy.le⟩,
    artanh_eq_half_log ⟨hx.le.trans hxy, hy.le⟩]
  have h₁ : 0 < 1 + x := by linarith
  have h₂ : 0 < 1 - x := by linarith
  have h₃ : 0 < 1 + y := by linarith
  have h₄ : 0 < 1 - y := by linarith
  rw [log_div h₃.ne' h₄.ne', log_div h₁.ne' h₂.ne', log_div (by positivity) (by positivity),
    log_mul h₂.ne' h₃.ne', log_mul h₁.ne' h₄.ne']
  congr 1
  field_simp
  ring

open scoped Nat in
/-- **The zeros of the power series with variances `1 / k!`.** Let `a k` be independent centred
normal variables of variances `1 / k!`. The mean number of zeros of `∑' k, a k t ^ k` in a Borel set
`B` is `volume B / π`. -/
theorem lintegral_encard_zeros_randomPowerSeries_of_variance_inv_factorial
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (k ! : ℝ≥0)⁻¹) P) (hind : iIndepFun a P) {B : Set ℝ}
    (hB : MeasurableSet B) :
    ∫⁻ ω, {t ∈ B | ∑' k, a k ω * t ^ k = 0}.encard ∂P =
      volume B * ENNReal.ofReal (1 / π) := by
  rw [lintegral_encard_zeros_randomPowerSeries_eq (R := ⊤) ha hind ?_ (by simp) hB
    fun _ _ ↦ ENNReal.ofReal_lt_top]
  · simp only [zeroIntensity_randomPowerSeries_of_variance_inv_factorial ha hind]
    rw [setLIntegral_const, mul_comm]
  · intro r _
    simpa [pow_mul, div_eq_inv_mul] using Real.summable_pow_div_factorial ((r : ℝ) ^ 2)

end TauCeti.Probability

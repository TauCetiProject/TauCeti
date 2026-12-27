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
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Series
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.RandomField.Excursion.KacRice.IndependentLevel

/-!
# The mean number of real zeros of a Gaussian random power series

Let `F(t) = ∑ k, a k t ^ k` be a power series whose coefficients `a k` are independent centred
Gaussian variables of variances `c k`, with `∑ k, c k r ^ (2 k) < ∞` for every `r < R`. The mean
number of zeros of `F` in a Borel subset of `{t | |t| < R}` on which `Var F(t)` is positive is the
integral of the Edelman–Kostlan intensity

`(Var F(t) Var F'(t) - cov(F(t), F'(t))²) ^ (1/2) / (π Var F(t))`.

For the two classical series this intensity is known in closed form. With standard normal
coefficients the zeros in `(-1, 1)` have intensity `1 / (π (1 - t²))`. With variances `1 / k!` the
zeros are spread over the whole line with constant intensity `1 / π`.

Let `c m ≠ 0`. Where `t ^ m ≠ 0`, the zeros of `F` are the zeros of `F(t) / t ^ m = a m + G(t)`,
where `G(t) = (F(t) - a m t ^ m) / t ^ m` depends only on the other coefficients. So they are the
points where `G` attains an independent Gaussian level, and the Kac–Rice formula at such a level
(`TauCeti.lintegral_encard_zeros_add_eq_of_hasLaw_gaussianReal`) applies. Besides differentiable
paths of `G`, it asks only that `(G(t), G'(t))` be jointly Gaussian and centred, which holds for all
these series. There is no hypothesis on the modulus of continuity of `F'`, and the joint law of
`F(t)` and `F'(t)` may be degenerate.

## Main results

* `TauCeti.Probability.lintegral_encard_zeros_randomPowerSeries_eq`: the mean number of zeros for
  any variances, on a Borel set where `F(t)` has positive variance.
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

/-! ### Removing one coefficient

Replacing the coefficient `a m` by `0` keeps the coefficients independent and centred Gaussian, so
the series without its term of degree `m` is again a Gaussian random power series. -/

private theorem hasLaw_update_zero (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P) (m k : ℕ) :
    HasLaw (update a m (fun _ ↦ 0) k) (gaussianReal 0 (update c m 0 k)) P := by
  have := (ha m).isProbabilityMeasure
  rcases eq_or_ne k m with rfl | hk
  · exact ⟨by simp, by simp⟩
  · simpa [hk] using ha k

private theorem summable_update_zero {u : ℕ → ℝ} (h : Summable fun k ↦ (c k : ℝ) * u k) (m : ℕ) :
    Summable fun k ↦ (update c m 0 k : ℝ) * u k := by
  refine (h.update m 0).congr fun k ↦ ?_
  rcases eq_or_ne k m with rfl | hk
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

/-- Under the law of the sequence of coefficients on `ℕ → ℝ`, the power series of almost every
sequence is differentiable at every `|t| < R`. -/
private theorem ae_map_differentiableAt (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k)) :
    ∀ᵐ x ∂P.map fun ω k ↦ a k ω, ∀ t : ℝ, ENNReal.ofReal |t| < R →
      DifferentiableAt ℝ (fun s ↦ ∑' k, x k * s ^ k) t := by
  -- The coordinates of `ℕ → ℝ` have the laws of the `a k`.
  have hlaw (k : ℕ) : HasLaw (fun x : ℕ → ℝ ↦ x k) (gaussianReal 0 (c k))
      (P.map fun ω k ↦ a k ω) :=
    ⟨(measurable_pi_apply k).aemeasurable, by
      rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply k).aemeasurable
        (.of_eval fun k ↦ (ha k).aemeasurable)]
      exact (ha k).map_eq⟩
  filter_upwards [ae_analyticOnNhd_tsum_mul_pow (fun k ↦ (hlaw k).hasGaussianLaw.memLp_two)
    (summable_integral_sq_mul hlaw hc)] with x hx t ht
  exact (hx t ht).differentiableAt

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
  refine ⟨?_, integral_tsum_mul_eq_zero ha hind _, ?_⟩
  · simpa only [iteratedDeriv_zero, iteratedDeriv_one] using
      (isGaussianProcess_iteratedDeriv_randomPowerSeries ha hind hc).hasGaussianLaw_prodMk
        (s := (0, ⟨t, ht⟩)) (t := (1, ⟨t, ht⟩))
  · rw [← integral_tsum_mul_eq_zero ha hind fun k ↦ k * t ^ (k - 1)]
    exact integral_congr_ae
      ((ae_summable_and_hasSum_deriv ha hc).mono fun ω hω ↦ (hω t ht).2.tsum_eq.symm)

/-- The covariances of the value and the derivative of the series are those of the series without
its term of degree `m`, plus those of that term. -/
private theorem covariance_eq_update_zero (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P)
    (hind : iIndepFun a P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k)) (m : ℕ)
    {t : ℝ} (ht : ENNReal.ofReal |t| < R) :
    cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P] =
        cov[fun ω ↦ ∑' k, update a m (fun _ ↦ 0) k ω * t ^ k,
          fun ω ↦ ∑' k, update a m (fun _ ↦ 0) k ω * t ^ k; P] + c m * (t ^ m * t ^ m) ∧
      cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] =
        cov[fun ω ↦ ∑' k, update a m (fun _ ↦ 0) k ω * t ^ k,
          fun ω ↦ deriv (fun x ↦ ∑' k, update a m (fun _ ↦ 0) k ω * x ^ k) t; P] +
          c m * (t ^ m * (m * t ^ (m - 1))) ∧
      cov[fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t,
          fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] =
        cov[fun ω ↦ deriv (fun x ↦ ∑' k, update a m (fun _ ↦ 0) k ω * x ^ k) t,
          fun ω ↦ deriv (fun x ↦ ∑' k, update a m (fun _ ↦ 0) k ω * x ^ k) t; P] +
          c m * (m * t ^ (m - 1) * (m * t ^ (m - 1))) := by
  obtain ⟨h00, h01, h11⟩ := hasSum_covariance_valueDeriv_randomPowerSeries ha hind hc ht ht
  obtain ⟨g00, g01, g11⟩ := hasSum_covariance_valueDeriv_randomPowerSeries
    (hasLaw_update_zero ha m) (hind.update_const m 0)
    (fun r hr ↦ summable_update_zero (hc r hr) m) ht ht
  refine ⟨h00.unique ((g00.add (hasSum_ite_eq m _)).congr_fun fun k ↦ ?_),
    h01.unique ((g01.add (hasSum_ite_eq m _)).congr_fun fun k ↦ ?_),
    h11.unique ((g11.add (hasSum_ite_eq m _)).congr_fun fun k ↦ ?_)⟩
  all_goals
    rcases eq_or_ne k m with rfl | hk
    · simp
    · simp [hk]

/-- Separating the term of degree `m` of a convergent power series. -/
private theorem tsum_eq_add_tsum_update_zero (m : ℕ) {ω : Ω} {t : ℝ}
    (h : Summable fun k ↦ a k ω * t ^ k) :
    ∑' k, a k ω * t ^ k = a m ω * t ^ m + ∑' k, update a m (fun _ ↦ 0) k ω * t ^ k := by
  rw [h.tsum_eq_add_tsum_ite m]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rcases eq_or_ne k m with rfl | hk
  · simp
  · simp [hk]

/-- Almost surely the zeros of the series at which `t ^ m ≠ 0` are the zeros of its quotient by
`t ^ m`, written as the sum of `a m` and a function of the other coefficients. -/
private theorem ae_zeros_eq_zeros_add_div_pow (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k)) {m : ℕ}
    {B : Set ℝ} (hBR : ∀ t ∈ B, ENNReal.ofReal |t| < R) (hBm : ∀ t ∈ B, t ^ m ≠ 0) :
    ∀ᵐ ω ∂P, {t ∈ B | ∑' k, a k ω * t ^ k = 0} =
      {t ∈ B | a m ω + (∑' k, update a m (fun _ ↦ 0) k ω * t ^ k) / t ^ m = 0} := by
  filter_upwards [ae_summable_and_hasSum_deriv ha hc] with ω hω
  ext t
  refine and_congr_right fun ht ↦ ?_
  rw [tsum_eq_add_tsum_update_zero m (hω t (hBR t ht)).1, ← div_left_inj₀ (hBm t ht), add_div,
    mul_div_cancel_right₀ _ (hBm t ht), zero_div]

/-! ### Dividing by a function

Let `X` and `Y` be the value and the derivative at a point of a random function, and `p ≠ 0` and
`q` those of a deterministic function. Then `X / p` and `(Y * p - X * q) / p ^ 2` are the value and
the derivative of the quotient. -/

section Quotient

variable {X Y : Ω → ℝ}

private theorem hasGaussianLaw_quotient (h : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) (p q : ℝ) :
    HasGaussianLaw (fun ω ↦ (X ω / p, (Y ω * p - X ω * q) / p ^ 2)) P := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (p⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((p ^ 2)⁻¹ • (p • ContinuousLinearMap.snd ℝ ℝ ℝ - q • ContinuousLinearMap.fst ℝ ℝ ℝ))
  refine (h.map_fun L).congr (.of_forall fun ω ↦ ?_)
  simp [L, div_eq_inv_mul, mul_comm]

/-- Adding an independent variable of variance `v` to the quotient, or `p` times it to the function
itself, gives the same zero intensity. -/
private theorem intensity_quotient (h : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) (v : ℝ) {p : ℝ}
    (hp : p ≠ 0) (q : ℝ) :
    √((v + Var[fun ω ↦ X ω / p; P]) * Var[fun ω ↦ (Y ω * p - X ω * q) / p ^ 2; P] -
          cov[fun ω ↦ X ω / p, fun ω ↦ (Y ω * p - X ω * q) / p ^ 2; P] ^ 2) /
        (π * (v + Var[fun ω ↦ X ω / p; P])) =
      √((cov[X, X; P] + v * (p * p)) * (cov[Y, Y; P] + v * (q * q)) -
          (cov[X, Y; P] + v * (p * q)) ^ 2) / (π * (cov[X, X; P] + v * (p * p))) := by
  have := h.isProbabilityMeasure
  have hX := h.fst.memLp_two
  have hY := h.snd.memLp_two
  have hXq := hX.mul_const q
  have hYp := hY.mul_const p
  have hG := hasGaussianLaw_quotient h p q
  rw [← covariance_self hG.fst.aemeasurable, ← covariance_self hG.snd.aemeasurable]
  simp only [covariance_fun_div_left, covariance_fun_div_right]
  rw [covariance_fun_sub_fun_sub hYp hXq hYp hXq, covariance_fun_sub_right hX hYp hXq]
  simp only [covariance_mul_const_left, covariance_mul_const_right, covariance_comm Y X]
  set α := cov[X, X; P]
  set β := cov[X, Y; P]
  set γ := cov[Y, Y; P]
  have hgram : (v + α / p / p) * ((γ * p * p - β * p * q - β * q * p + α * q * q) /
        p ^ 2 / p ^ 2) - ((β * p - α * q) / p / p ^ 2) ^ 2 =
      ((α + v * (p * p)) * (γ + v * (q * q)) - (β + v * (p * q)) ^ 2) / (p ^ 2) ^ 2 := by
    field_simp
    ring
  rw [hgram, sqrt_div' _ (sq_nonneg _), sqrt_sq (sq_nonneg p),
    show v + α / p / p = (α + v * (p * p)) / p ^ 2 by field_simp; ring, ← mul_div_assoc,
    div_div_div_cancel_right₀ (pow_ne_zero 2 hp)]

end Quotient

/-- The formula when the variance `c m` of one coefficient is nonzero and `t ^ m` does not vanish on
`B`. The zeros of the series are then those of its quotient by `t ^ m`, which is the sum of `a m`
and a function of the other coefficients. -/
private theorem lintegral_encard_zeros_eq_of_pow_ne_zero
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P) (hind : iIndepFun a P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k))
    {m : ℕ} (hm : c m ≠ 0) {B : Set ℝ} (hB : MeasurableSet B)
    (hBR : ∀ t ∈ B, ENNReal.ofReal |t| < R) (hBm : ∀ t ∈ B, t ^ m ≠ 0) :
    ∫⁻ ω, {t ∈ B | ∑' k, a k ω * t ^ k = 0}.encard ∂P =
      ∫⁻ t in B, ENNReal.ofReal
        (√(cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P] *
              cov[fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t,
                fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] -
            cov[fun ω ↦ ∑' k, a k ω * t ^ k,
              fun ω ↦ deriv (fun x ↦ ∑' k, a k ω * x ^ k) t; P] ^ 2) /
          (π * cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P])) := by
  -- `b` is the sequence of coefficients with `a m` replaced by `0`, of variances `c'`.
  set b : ℕ → Ω → ℝ := update a m fun _ ↦ 0
  set c' : ℕ → ℝ≥0 := update c m 0
  have hb (k : ℕ) : HasLaw (b k) (gaussianReal 0 (c' k)) P := hasLaw_update_zero ha m k
  have hc' : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c' k : ℝ) * (r : ℝ) ^ (2 * k) :=
    fun r hr ↦ summable_update_zero (hc r hr) m
  have hX : AEMeasurable (fun ω k ↦ b k ω) P := .of_eval fun k ↦ (hb k).aemeasurable
  have hbG (t : ℝ) (ht : t ∈ B) :=
    hasGaussianLaw_and_integral_eq_zero hb (hind.update_const m 0) hc' (hBR t ht)
  have hdiff := ae_map_differentiableAt hb hc'
  have hderiv (t : ℝ) (ht : t ∈ B) : (fun ω ↦ deriv (fun s ↦ (∑' k, b k ω * s ^ k) / s ^ m) t) =ᵐ[P]
      fun ω ↦ (deriv (fun s ↦ ∑' k, b k ω * s ^ k) t * t ^ m -
        (∑' k, b k ω * t ^ k) * (m * t ^ (m - 1))) / (t ^ m) ^ 2 :=
    (ae_of_ae_map hX hdiff).mono fun ω hω ↦
      ((hω t (hBR t ht)).hasDerivAt.fun_div (hasDerivAt_pow m t) (hBm t ht)).deriv
  rw [lintegral_congr_ae ((ae_zeros_eq_zeros_add_div_pow ha hc hBR hBm).mono fun ω hω ↦ by rw [hω]),
    lintegral_encard_zeros_add_eq_of_hasLaw_gaussianReal (X := fun ω k ↦ b k ω)
      (G := fun t x ↦ (∑' k, x k * t ^ k) / t ^ m) hm (ha m) hX
      (hind.indepFun_update_const (fun k ↦ (ha k).aemeasurable) m 0) (by fun_prop) hB]
  · refine setLIntegral_congr_fun hB fun t ht ↦ ?_
    obtain ⟨h00, h01, h11⟩ := covariance_eq_update_zero ha hind hc m (hBR t ht)
    dsimp only
    rw [h00, h01, h11, variance_congr (hderiv t ht), covariance_congr_ae .rfl (hderiv t ht),
      intensity_quotient (hbG t ht).1 _ (hBm t ht)]
  · exact hdiff.mono fun x hx t ht ↦ (hx t (hBR t ht)).fun_div (by fun_prop) (hBm t ht)
  · exact fun t ht ↦ (hasGaussianLaw_quotient (hbG t ht).1 (t ^ m) (m * t ^ (m - 1))).congr
      ((hderiv t ht).mono fun ω hω ↦ Prod.ext rfl hω.symm)
  · intro t ht
    rw [integral_div, (hbG t ht).2.1, zero_div]
  · intro t ht
    rw [integral_congr_ae (hderiv t ht), integral_div,
      integral_sub ((hbG t ht).1.snd.integrable.mul_const _)
        ((hbG t ht).1.fst.integrable.mul_const _),
      integral_mul_const, integral_mul_const, (hbG t ht).2.1, (hbG t ht).2.2]
    simp

/-- **The mean number of zeros of a Gaussian random power series.** Let `a k` be independent with
laws `N(0, c k)`, and let `R ∈ [0, ∞]` be such that `∑ k, c k r ^ (2 k) < ∞` for every `r < R`. Let
`B` be a Borel subset of `{t | |t| < R}` such that at every `t ∈ B` some term `a k t ^ k` has
nonzero variance, that is, `F(t) = ∑' k, a k t ^ k` has positive variance. Then the mean number of
zeros of `F` in `B` is the integral over `B` of the Edelman–Kostlan intensity
`(Var F(t) Var F'(t) - cov(F(t), F'(t))²) ^ (1/2) / (π Var F(t))`. Both sides may be infinite.

If `c 0 ≠ 0`, the hypothesis on the variance holds for every `B`. It cannot be dropped: if
`c 0 = 0`, then `0` is almost surely a zero of `F`, and the formula fails for `B = {0}`. -/
theorem lintegral_encard_zeros_randomPowerSeries_eq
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
  by_cases hc0 : c 0 = 0
  · -- Then `0 ∉ B`, so any coefficient of nonzero variance can be used on all of `B`.
    rcases B.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · simp
    obtain ⟨m, hm, -⟩ := hq s hs
    refine lintegral_encard_zeros_eq_of_pow_ne_zero ha hind hc hm hB hBR fun t ht ↦ pow_ne_zero m ?_
    rintro rfl
    obtain ⟨k, hk, hk0⟩ := hq 0 ht
    rcases eq_or_ne k 0 with rfl | hk'
    exacts [hk hc0, hk0 (zero_pow hk')]
  · exact lintegral_encard_zeros_eq_of_pow_ne_zero ha hind hc hc0 hB hBR (by simp)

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
  rw [lintegral_encard_zeros_randomPowerSeries_eq (R := 1) (c := fun _ ↦ 1) ha hind ?_ hB
    (fun t ht ↦ ENNReal.ofReal_lt_one.2 (habs t ht)) fun _ _ ↦ ⟨0, by simp⟩]
  · exact setLIntegral_congr_fun hB fun t ht ↦ by
      rw [zeroIntensity_randomPowerSeries_of_variance_one ha hind (habs t ht)]
  · intro r hr
    have hr' : (r : ℝ) ^ 2 < 1 := pow_lt_one₀ r.coe_nonneg (by exact_mod_cast hr) two_ne_zero
    simpa [pow_mul] using summable_geometric_of_lt_one (sq_nonneg (r : ℝ)) hr'

/-- The integral of the intensity `1 / (π (1 - t²))` over `[x, y] ⊆ (-1, 1)`. -/
private theorem setLIntegral_Icc_intensity_of_variance_one {x y : ℝ} (hx : -1 < x) (hxy : x ≤ y)
    (hy : y < 1) :
    ∫⁻ t in Icc x y, ENNReal.ofReal (1 / (π * (1 - t ^ 2))) =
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
  rw [← restrict_Ioo_eq_restrict_Icc,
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

/-- **The zeros of the power series with standard normal coefficients in an interval.** Let `a k` be
independent standard normal variables. For `-1 < x ≤ y < 1` the mean number of zeros of
`∑' k, a k t ^ k` in `[x, y]` is `(2 π)⁻¹ log ((1 - x) (1 + y) / ((1 + x) (1 - y)))`. -/
theorem lintegral_encard_zeros_Icc_randomPowerSeries_of_variance_one
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 1) P) (hind : iIndepFun a P) {x y : ℝ} (hx : -1 < x)
    (hxy : x ≤ y) (hy : y < 1) :
    ∫⁻ ω, {t ∈ Icc x y | ∑' k, a k ω * t ^ k = 0}.encard ∂P =
      ENNReal.ofReal (log ((1 - x) * (1 + y) / ((1 + x) * (1 - y))) / (2 * π)) := by
  rw [lintegral_encard_zeros_randomPowerSeries_of_variance_one ha hind measurableSet_Icc
    (Icc_subset_Ioo hx hy), setLIntegral_Icc_intensity_of_variance_one hx hxy hy]

open scoped Nat in
/-- **The zeros of the power series with variances `1 / k!`.** Let `a k` be independent centred
normal variables of variances `1 / k!`. The mean number of zeros of `∑' k, a k t ^ k` in a Borel set
`B` is `volume B / π`. -/
theorem lintegral_encard_zeros_randomPowerSeries_of_variance_inv_factorial
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (k ! : ℝ≥0)⁻¹) P) (hind : iIndepFun a P) {B : Set ℝ}
    (hB : MeasurableSet B) :
    ∫⁻ ω, {t ∈ B | ∑' k, a k ω * t ^ k = 0}.encard ∂P =
      volume B * ENNReal.ofReal (1 / π) := by
  rw [lintegral_encard_zeros_randomPowerSeries_eq (R := ⊤) ha hind ?_ hB
    (fun _ _ ↦ ENNReal.ofReal_lt_top) fun _ _ ↦ ⟨0, by simp⟩]
  · simp only [zeroIntensity_randomPowerSeries_of_variance_inv_factorial ha hind]
    rw [setLIntegral_const, mul_comm]
  · intro r _
    simpa [pow_mul, div_eq_inv_mul] using Real.summable_pow_div_factorial ((r : ℝ) ^ 2)

end TauCeti.Probability

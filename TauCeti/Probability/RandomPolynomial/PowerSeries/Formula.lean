/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Probability.RandomPolynomial.PowerSeries
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Series
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.RandomField.Excursion.KacRice.IndependentLevel

/-!
# The mean number of real zeros of a Gaussian random power series

Let `F(t) = ∑ k, a k t ^ k` with independent centred Gaussian coefficients `a k` of variances `c k`,
where `∑ k, c k r ^ (2 k) < ∞` for every `r < R` and `c 0 ≠ 0`. This file proves that the mean
number of zeros of `F` in a Borel subset `B` of `{t | |t| < R}` is the integral over `B` of the
Edelman–Kostlan intensity

`π⁻¹ (Var F(t) Var F'(t) - cov(F(t), F'(t))²) ^ (1/2) / Var F(t)`,

and evaluates it for the variances `c k = 1 / k!`. Then the series is a random entire function, and
its zeros are spread over the line with the constant intensity `1 / π`.

The constant coefficient `a 0` is independent of the rest `G = F - a 0` of the series, and the zeros
of `F` are the points where `G` attains the random level `-a 0`. So the mean count is given by the
Kac–Rice formula at an independent random level,
`TauCeti.lintegral_encard_zeros_add_eq_of_hasLaw_gaussianReal`. The hypothesis `c 0 ≠ 0` cannot be
dropped: if `a 0 = 0` almost surely, then `t = 0` is almost surely a zero.

## Main results

* `TauCeti.Probability.lintegral_encard_zeros_randomPowerSeries`: the general formula.
* `TauCeti.Probability.lintegral_encard_zeros_randomPowerSeries_of_variance_inv_factorial`:
  variances `1 / k!`.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer. Math.
  Soc. (N.S.) 32 (1995), 1–37, §§3.2 and 3.2.3.
-/

public section

open Function MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {a : ℕ → Ω → ℝ} {c : ℕ → ℝ≥0}
  {R : ℝ≥0∞}

/-! ### The value and the derivative of the series -/

/-- A series of independent centred Gaussian variables has mean `0`, because its law is
symmetric. No convergence is assumed: the mean is `0` even if the series diverges. -/
private theorem integral_tsum_mul_eq_zero (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P)
    (hind : iIndepFun a P) (w : ℕ → ℝ) : ∫ ω, ∑' k, a k ω * w k ∂P = 0 := by
  have hneg (k : ℕ) : HasLaw (fun ω ↦ -a k ω) (gaussianReal 0 (c k)) P := by
    simpa [Pi.neg_def] using gaussianReal_neg (ha k)
  have h := hind.hasLaw_infinitePi ha (.of_eval fun k ↦ (ha k).aemeasurable)
  have h' := (hind.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg).hasLaw_infinitePi hneg
    (.of_eval fun k ↦ (hneg k).aemeasurable)
  have hm : Measurable fun x : ℕ → ℝ ↦ ∑' k, x k * w k := by fun_prop
  have := (h.integral_comp hm.aestronglyMeasurable).trans
    (h'.integral_comp hm.aestronglyMeasurable).symm
  simp only [Function.comp_def, neg_mul, tsum_neg, integral_neg] at this
  linarith

/-- Almost surely, the values and the derivatives of the random power series at all `|t| < R` are
the sums of the termwise series. -/
private theorem ae_hasSum_and_hasSum_deriv (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, ENNReal.ofReal |t| < R →
      HasSum (fun k ↦ a k ω * t ^ k) (∑' k, a k ω * t ^ k) ∧
      HasSum (fun k ↦ a k ω * (k * t ^ (k - 1))) (deriv (fun s ↦ ∑' k, a k ω * s ^ k) t) := by
  have hsq (k : ℕ) : ∫ ω, a k ω ^ 2 ∂P = c k := by simpa using (ha k).integral_sq_gaussianReal
  filter_upwards [ae_hasSum_iteratedDeriv_tsum_mul_pow (fun k ↦ (ha k).hasGaussianLaw.memLp_two)
    (by simpa only [hsq] using hc)] with ω hω t ht
  exact ⟨by simpa using hω 0 t ht, by simpa using hω 1 t ht⟩

/-- For almost every sequence of coefficients the sum is analytic on `{t | |t| < R}`. -/
private theorem ae_map_analyticOnNhd (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k)) :
    ∀ᵐ x ∂P.map fun ω k ↦ a k ω,
      AnalyticOnNhd ℝ (fun t ↦ ∑' k, x k * t ^ k) {t | ENNReal.ofReal |t| < R} := by
  have hy (k : ℕ) : HasLaw (fun x : ℕ → ℝ ↦ x k) (gaussianReal 0 (c k))
      (P.map fun ω k ↦ a k ω) :=
    ⟨(measurable_pi_apply k).aemeasurable, by
      rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply k).aemeasurable
        (.of_eval fun k ↦ (ha k).aemeasurable)]
      exact (ha k).map_eq⟩
  have hsq (k : ℕ) : ∫ x : ℕ → ℝ, x k ^ 2 ∂P.map (fun ω k ↦ a k ω) = c k := by
    simpa using (hy k).integral_sq_gaussianReal
  exact ae_analyticOnNhd_tsum_mul_pow (fun k ↦ (hy k).hasGaussianLaw.memLp_two)
    (by simpa only [hsq] using hc)

/-- The value and the derivative at `t` are jointly Gaussian and centred: they are series in the
same jointly Gaussian variables. -/
private theorem hasGaussianLaw_valueDeriv (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P)
    (hind : iIndepFun a P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k))
    {t : ℝ} (ht : ENNReal.ofReal |t| < R) :
    HasGaussianLaw
        (fun ω ↦ (∑' k, a k ω * t ^ k, deriv (fun s ↦ ∑' k, a k ω * s ^ k) t)) P ∧
      ∫ ω, ∑' k, a k ω * t ^ k ∂P = 0 ∧
      ∫ ω, deriv (fun s ↦ ∑' k, a k ω * s ^ k) t ∂P = 0 := by
  have hsum := ae_hasSum_and_hasSum_deriv ha hc
  refine ⟨?_, integral_tsum_mul_eq_zero ha hind _, ?_⟩
  · have h := (hind.isGaussianProcess_of_hasGaussianLaw fun k ↦ (ha k).hasGaussianLaw).tsum_mul
      (b := fun (i : Bool) k ↦ if i then t ^ k else k * t ^ (k - 1)) fun i ↦ by
        filter_upwards [hsum] with ω hω
        cases i
        · simpa using (hω t ht).2.summable
        · simpa using (hω t ht).1.summable
    refine (h.hasGaussianLaw_prodMk (s := true) (t := false)).congr ?_
    filter_upwards [hsum] with ω hω
    simp [(hω t ht).2.tsum_eq]
  · rw [← integral_congr_ae (hsum.mono fun ω hω ↦ (hω t ht).2.tsum_eq)]
    exact integral_tsum_mul_eq_zero ha hind _

/-! ### The series without its constant coefficient

It is the series with coefficients `update a 0 0`, which are again independent and centred
Gaussian, of variances `update c 0 0`. -/

private theorem hasLaw_update_zero (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P)
    [IsProbabilityMeasure P] (k : ℕ) :
    HasLaw (update a 0 0 k) (gaussianReal 0 (update c 0 0 k)) P := by
  rcases eq_or_ne k 0 with rfl | hk
  · have h : HasLaw (0 : Ω → ℝ) (Measure.dirac 0) P :=
      ⟨aemeasurable_const, by simp [Pi.zero_def, Measure.map_const]⟩
    simpa using h
  · simpa [hk] using ha k

private theorem iIndepFun_update_zero (hind : iIndepFun a P) : iIndepFun (update a 0 0) P := by
  have h := hind.comp (fun k x ↦ if k = 0 then (0 : ℝ) else x) fun k ↦ by
    split_ifs <;> fun_prop
  convert h using 1
  ext k ω
  rcases eq_or_ne k 0 with rfl | hk <;> simp [*]

/-- The constant coefficient is independent of the sequence of the other ones. -/
private theorem indepFun_update_zero (ha : ∀ k, AEMeasurable (a k) P) (hind : iIndepFun a P) :
    IndepFun (fun ω k ↦ update a 0 0 k ω) (a 0) P := by
  refine ((hind.indepFun_compl_singleton ha 0).comp
    (φ := fun z k ↦ if hk : k ≠ 0 then z ⟨k, hk⟩ else (0 : ℝ))
    (.of_eval fun k ↦ by split_ifs <;> fun_prop) measurable_id).congr (.of_forall fun ω ↦ ?_) .rfl
  ext k
  rcases eq_or_ne k 0 with rfl | hk <;> simp [*]

private theorem summable_update_zero
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k))
    (r : ℝ≥0) (hr : (r : ℝ≥0∞) < R) :
    Summable fun k ↦ ((update c 0 0 k : ℝ≥0) : ℝ) * (r : ℝ) ^ (2 * k) :=
  (hc r hr).of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk <;> simp [*]

/-- Almost surely, the constant coefficient splits off the sum. -/
private theorem ae_tsum_eq_add_tsum_update_zero
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, ENNReal.ofReal |t| < R →
      ∑' k, a k ω * t ^ k = a 0 ω + ∑' k, update a 0 0 k ω * t ^ k := by
  filter_upwards [ae_hasSum_and_hasSum_deriv ha hc] with ω hω t ht
  rw [(hω t ht).1.summable.tsum_eq_add_tsum_ite 0, pow_zero, mul_one]
  refine congrArg _ (tsum_congr fun k ↦ ?_)
  rcases eq_or_ne k 0 with rfl | hk <;> simp [*]

/-- Removing the constant coefficient lowers the variance of the value by `c 0`, and changes neither
the variance of the derivative nor its covariance with the value. -/
private theorem covariance_valueDeriv_update_zero
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P) (hind : iIndepFun a P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k))
    {t : ℝ} (ht : ENNReal.ofReal |t| < R) :
    (c 0 : ℝ) + cov[fun ω ↦ ∑' k, update a 0 0 k ω * t ^ k,
        fun ω ↦ ∑' k, update a 0 0 k ω * t ^ k; P] =
      cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P] ∧
    cov[fun ω ↦ ∑' k, update a 0 0 k ω * t ^ k,
        fun ω ↦ deriv (fun s ↦ ∑' k, update a 0 0 k ω * s ^ k) t; P] =
      cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ deriv (fun s ↦ ∑' k, a k ω * s ^ k) t; P] ∧
    cov[fun ω ↦ deriv (fun s ↦ ∑' k, update a 0 0 k ω * s ^ k) t,
        fun ω ↦ deriv (fun s ↦ ∑' k, update a 0 0 k ω * s ^ k) t; P] =
      cov[fun ω ↦ deriv (fun s ↦ ∑' k, a k ω * s ^ k) t,
        fun ω ↦ deriv (fun s ↦ ∑' k, a k ω * s ^ k) t; P] := by
  have := hind.isProbabilityMeasure
  obtain ⟨h00, h01, h11⟩ := hasSum_covariance_valueDeriv_randomPowerSeries ha hind hc ht ht
  obtain ⟨h00', h01', h11'⟩ := hasSum_covariance_valueDeriv_randomPowerSeries
    (hasLaw_update_zero ha) (iIndepFun_update_zero hind) (summable_update_zero hc) ht ht
  -- Only the series of `Var F(t)` has a nonzero term of index `0`.
  refine ⟨((hasSum_ite_eq 0 (c 0 : ℝ)).add h00').unique (h00.congr_fun fun k ↦ ?_),
    h01'.unique (h01.congr_fun fun k ↦ ?_), h11'.unique (h11.congr_fun fun k ↦ ?_)⟩ <;>
    rcases eq_or_ne k 0 with rfl | hk <;> simp [*]

/-! ### The mean number of zeros -/

/-- **The mean number of zeros of a Gaussian random power series.** Let `a k` be independent with
laws `N(0, c k)`, where `c 0 ≠ 0`, let `R ∈ [0, ∞]` be such that `∑ k, c k r ^ (2 k) < ∞` for every
`r < R`, and let `F(x) = ∑' k, a k x ^ k`. Then the mean number of zeros of `F` in a Borel set `B`
of points `t` with `|t| < R` is the integral over `B` of the Edelman–Kostlan intensity
`(Var F(t) Var F'(t) - cov(F(t), F'(t))²) ^ (1/2) / (π Var F(t))`. Both sides may be infinite. -/
theorem lintegral_encard_zeros_randomPowerSeries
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
  have := hind.isProbabilityMeasure
  have hb := hasLaw_update_zero ha
  have hbind := iIndepFun_update_zero hind
  have hd := summable_update_zero hc
  have hset : ∀ᵐ ω ∂P, ({t ∈ B | ∑' k, a k ω * t ^ k = 0}.encard : ℝ≥0∞) =
      {t ∈ B | a 0 ω + ∑' k, update a 0 0 k ω * t ^ k = 0}.encard := by
    filter_upwards [ae_tsum_eq_add_tsum_update_zero ha hc] with ω hω
    congr 2
    ext t
    exact and_congr_right fun ht ↦ by rw [hω t (hBR t ht)]
  rw [lintegral_congr_ae hset,
    lintegral_encard_zeros_add_eq_of_hasLaw_gaussianReal (X := fun ω k ↦ update a 0 0 k ω)
      (G := fun t x ↦ ∑' k, x k * t ^ k) hc0 (ha 0) (.of_eval fun k ↦ (hb k).aemeasurable)
      (indepFun_update_zero (fun k ↦ (ha k).aemeasurable) hind) (by fun_prop) hB
      ((ae_map_analyticOnNhd hb hd).mono fun x hx t ht ↦ (hx t (hBR t ht)).differentiableAt)
      (fun t ht ↦ (hasGaussianLaw_valueDeriv hb hbind hd (hBR t ht)).1)
      (fun t ht ↦ (hasGaussianLaw_valueDeriv hb hbind hd (hBR t ht)).2.1)
      fun t ht ↦ (hasGaussianLaw_valueDeriv hb hbind hd (hBR t ht)).2.2]
  refine setLIntegral_congr_fun hB fun t ht ↦ ?_
  have hG := (hasGaussianLaw_valueDeriv hb hbind hd (hBR t ht)).1
  obtain ⟨h00, h01, h11⟩ := covariance_valueDeriv_update_zero ha hind hc (hBR t ht)
  dsimp only
  rw [← covariance_self hG.fst.aemeasurable, ← covariance_self hG.snd.aemeasurable, h00, h01, h11]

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
  rw [lintegral_encard_zeros_randomPowerSeries ha hind (by simp) hc hB fun _ _ ↦
    ENNReal.ofReal_lt_top]
  simp only [zeroIntensity_randomPowerSeries_of_variance_inv_factorial ha hind]
  rw [setLIntegral_const, mul_comm]

end TauCeti.Probability

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm.Endpoints
public import TauCeti.Probability.RandomSums.CoefficientLaw.Ball
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.Probability.Moments.Variance

/-!
# Localization estimates for random sums

For independent coefficients with a square-integrable law, the variance of the norm of the
random sum is the difference of the squares of its second and first random norms
(`MeasureTheory.Measure.integral_norm_sum_smul_sub_sq`).

For a unit law, a box of radius `π / K` around a prescribed tuple of unit coefficients has
probability at least `K ^ (-N)`. Localizing the mean deficit or the variance to this box gives:

* `MeasureTheory.Measure.one_sub_mul_sum_norm_le_norm_sum_smul`: a mean square at least
  `(1 - δ) (∑ ‖xᵢ‖)²` forces every unit-coefficient sum to have norm at least
  `(1 - K ^ N δ - π / K) ∑ ‖xᵢ‖`.
* `MeasureTheory.Measure.norm_sum_smul_le_one_add_mul_lawNorm_one`: a mean square at most
  `1 + t²` times the square of the mean `H₁` bounds every unit-coefficient sum by
  `(1 + K ^ N t) H₁ + (π / K) ∑ ‖xᵢ‖`.

These estimates turn nearly extremal moment bounds into deterministic bounds on every
unit-coefficient sum.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Lemmas 7.3.21–7.3.22, pp. 103–108.
-/

public section

open MeasureTheory Real
open scoped ENNReal

namespace MeasureTheory.Measure

section Variance

variable {𝕜 E ι : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι] {ν : Measure 𝕜}

/-- The variance of the norm of a random sum with independent square-integrable coefficients is
`H₂² - H₁²`, where `Hₛ = (lawNorm ν s x).toReal` is the `Lˢ` norm of the random sum. -/
theorem integral_norm_sum_smul_sub_sq [IsProbabilityMeasure ν] (hν : MemLp id 2 ν)
    (x : ι → E) :
    ∫ u, (‖∑ i, u i • x i‖ - (lawNorm ν 1 x).toReal) ^ 2 ∂Measure.pi (fun _ : ι ↦ ν) =
      (lawNorm ν 2 x).toReal ^ 2 - (lawNorm ν 1 x).toReal ^ 2 := by
  have hmem := hν.sum_smul_pi x
  have hH₁ : (lawNorm ν 1 x).toReal =
      ∫ u, ‖∑ i, u i • x i‖ ∂Measure.pi (fun _ : ι ↦ ν) := by
    rw [lawNorm_def, toReal_eLpNorm, lpNorm_one_eq_integral_norm hmem.aestronglyMeasurable]
  rw [hH₁, ← ProbabilityTheory.variance_eq_integral hmem.norm.aemeasurable,
    ProbabilityTheory.variance_eq_sub hmem.norm]
  rw [lawNorm_def, ← integral_norm_sq_eq_toReal_eLpNorm_sq hmem.aestronglyMeasurable]
  simp only [Pi.pow_apply]

end Variance

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]
  [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ν : Measure 𝕜}

omit [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- Taking square roots in `A² - (T + r A)² ≤ η A²` gives `(1 - η - r) A ≤ T`. -/
private theorem one_sub_sub_mul_le_of_sq_sub_le {A T r η : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hr : 0 ≤ r) (hη : 0 ≤ η) (h : A ^ 2 - (T + r * A) ^ 2 ≤ η * A ^ 2) :
    (1 - η - r) * A ≤ T := by
  by_contra hcon
  have hlt : T + r * A < (1 - η) * A := by linarith [not_le.1 hcon]
  have h1η : 0 < 1 - η := by
    by_contra h'
    nlinarith [mul_nonneg hA (sub_nonneg.2 (not_lt.1 h')), mul_nonneg hr hA]
  nlinarith [mul_self_lt_mul_self (add_nonneg hT (mul_nonneg hr hA)) hlt,
    mul_nonneg hη (sq_nonneg A), mul_nonneg (mul_nonneg hη h1η.le) (sq_nonneg A)]

/-- If the random sum with independent coefficients of a unit law has mean square at least
`(1 - δ) (∑ ‖xᵢ‖)²`, then every sum with deterministic unit coefficients has norm at least
`(1 - K ^ N δ - π / K) ∑ ‖xᵢ‖`, where `N` is the number of vectors and `K ≥ 1` is arbitrary. -/
theorem one_sub_mul_sum_norm_le_norm_sum_smul [IsProbabilityMeasure ν] (hν : IsUnitLaw ν)
    {x : ι → E} {θ : ι → 𝕜} (hθ : ∀ i, ‖θ i‖ = 1) {K : ℕ} (hK : K ≠ 0) {δ : ℝ}
    (hH : (1 - δ) * (∑ i, ‖x i‖) ^ 2 ≤ (lawNorm ν 2 x).toReal ^ 2) :
    (1 - (K : ℝ) ^ Fintype.card ι * δ - π / K) * ∑ i, ‖x i‖ ≤ ‖∑ i, θ i • x i‖ := by
  classical
  set A := ∑ i, ‖x i‖
  set T := ‖∑ i, θ i • x i‖
  set r : ℝ := π / K
  set μ := Measure.pi fun _ : ι ↦ ν
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have hr : 0 ≤ r := by positivity
  have hT : 0 ≤ T := norm_nonneg _
  have hunit : ∀ᵐ u ∂μ, ∀ i, ‖u i‖ = 1 :=
    Measure.ae_pi_of_ae fun _ ↦ hν.ae_norm_eq_one
  have hi : Integrable (fun u ↦ A ^ 2 - ‖∑ i, u i • x i‖ ^ 2) μ :=
    (integrable_const _).sub ((hν.memLp_id 2).sum_smul_pi x).norm.integrable_sq
  have hnonneg : ∀ᵐ u ∂μ, 0 ≤ A ^ 2 - ‖∑ i, u i • x i‖ ^ 2 := by
    filter_upwards [hunit] with u hu
    exact sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ ↦ by rw [norm_smul, hu i, one_mul])) 2)
  have hint : (∫ u, A ^ 2 - ‖∑ i, u i • x i‖ ^ 2 ∂μ) =
      A ^ 2 - (lawNorm ν 2 x).toReal ^ 2 := by
    rw [integral_sub (integrable_const _) ((hν.memLp_id 2).sum_smul_pi x).norm.integrable_sq,
      integral_const, probReal_univ, one_smul, lawNorm_def,
      ← integral_norm_sq_eq_toReal_eLpNorm_sq ((hν.memLp_id 2).sum_smul_pi x).aestronglyMeasurable]
  by_cases hA0 : A = 0
  · simpa only [hA0, mul_zero] using hT
  have hδ : 0 ≤ δ := by
    have := integral_nonneg_of_ae hnonneg
    rw [hint] at this
    by_contra hn
    have := mul_neg_of_neg_of_pos (lt_of_not_ge hn) (sq_pos_of_ne_zero hA0)
    nlinarith [hH]
  have hη : 0 ≤ (K : ℝ) ^ Fintype.card ι * δ := by positivity
  have hdef : A ^ 2 - (T + r * A) ^ 2 ≤ (K : ℝ) ^ Fintype.card ι * δ * A ^ 2 := by
    rcases le_or_gt (A ^ 2 - (T + r * A) ^ 2) 0 with hcase | hcase
    · nlinarith [mul_nonneg hη (sq_nonneg A)]
    · have hlocal := hν.le_pow_mul_integral_of_le_on_pi_closedBall hθ hK hcase.le hi hnonneg
        (fun u hu ↦ sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _)
          (TauCeti.norm_sum_smul_le_add_of_norm_sub_le (s := Finset.univ)
            (fun i _ ↦ hu i) x) 2) _)
      rw [hint] at hlocal
      have hK0 : (0 : ℝ) ≤ (K : ℝ) ^ Fintype.card ι := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hH hK0]
  exact one_sub_sub_mul_le_of_sq_sub_le hA hT hr hη hdef

/-- If the random sum with independent coefficients of a unit law has mean square at most
`1 + t²` times the square of its mean, then every sum with deterministic unit coefficients has
norm at most `(1 + K ^ N t)` times that mean plus `(π / K) ∑ ‖xᵢ‖`, where `N` is the number of
vectors and `K ≥ 1` is arbitrary. -/
theorem norm_sum_smul_le_one_add_mul_lawNorm_one [IsProbabilityMeasure ν] (hν : IsUnitLaw ν)
    {x : ι → E} {θ : ι → 𝕜} (hθ : ∀ i, ‖θ i‖ = 1) {K : ℕ} (hK : K ≠ 0) {t : ℝ} (ht : 0 ≤ t)
    (hH : (lawNorm ν 2 x).toReal ^ 2 ≤ (1 + t ^ 2) * (lawNorm ν 1 x).toReal ^ 2) :
    ‖∑ i, θ i • x i‖ ≤
      (1 + (K : ℝ) ^ Fintype.card ι * t) * (lawNorm ν 1 x).toReal + π / K * ∑ i, ‖x i‖ := by
  classical
  set A := ∑ i, ‖x i‖
  set r : ℝ := π / K
  set μ := Measure.pi fun _ : ι ↦ ν
  have hmem := (hν.memLp_id 2).sum_smul_pi x
  have hvar := integral_norm_sum_smul_sub_sq (hν.memLp_id 2) x
  set H₁ := (lawNorm ν 1 x).toReal
  set D := ‖∑ i, θ i • x i‖ - r * A - H₁
  have hsq : Integrable (fun u ↦ (‖∑ i, u i • x i‖ - H₁) ^ 2) μ := by
    exact (hmem.norm.sub (memLp_const H₁)).integrable_sq
  have hH₁0 : 0 ≤ H₁ := ENNReal.toReal_nonneg
  have hKpos : (1 : ℝ) ≤ (K : ℝ) ^ Fintype.card ι :=
    one_le_pow₀ (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hK))
  rcases le_or_gt D 0 with hD | hD
  · nlinarith [mul_nonneg (mul_nonneg (zero_le_one.trans hKpos) ht) hH₁0]
  -- On the box the norm exceeds its mean by at least `D`.
  have hpt (u : ι → 𝕜) (hu : ∀ i, ‖u i - θ i‖ ≤ π / K) :
      D ^ 2 ≤ (‖∑ i, u i • x i‖ - H₁) ^ 2 := by
    have := TauCeti.norm_sum_smul_le_add_of_norm_sub_le (s := Finset.univ) (u := θ) (θ := u)
      (fun i _ ↦ by simpa only [norm_sub_rev] using hu i) x
    exact pow_le_pow_left₀ hD.le (by linarith) 2
  have h1 := hν.le_pow_mul_integral_of_le_on_pi_closedBall hθ hK (sq_nonneg D) hsq
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hpt
  rw [hvar] at h1
  -- Hence `D ≤ K ^ N t H₁`.
  have h2 : D ^ 2 ≤ ((K : ℝ) ^ Fintype.card ι * t * H₁) ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left hH
      (zero_le_one.trans hKpos)
    have h4 : t ^ 2 * H₁ ^ 2 * (K : ℝ) ^ Fintype.card ι ≤
        t ^ 2 * H₁ ^ 2 * ((K : ℝ) ^ Fintype.card ι) ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith
    nlinarith
  have h5 := (pow_le_pow_iff_left₀ hD.le (by positivity) two_ne_zero).1 h2
  linarith

end MeasureTheory.Measure

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.PointProcess.Finite.Poisson.ConfigLaw
import TauCeti.Analysis.SpecialFunctions.Exp.ImaginaryTaylor
import TauCeti.Probability.PointProcess.Finite.Poisson.Campbell
import TauCeti.Probability.PointProcess.Finite.Poisson.CharacteristicFunctional

/-!
# The central limit theorem for Poisson integrals

The Poisson integral of `g : S → E` against a finite configuration `x` is the centred sum
`poissonIntegral Λ W g x = ∑_{u ∈ x} g(u) - ∫_W g dΛ`. Under the Poisson law `poissonConfigLaw Λ W`
of a finite intensity without atoms on the window it has mean zero, and its characteristic function
is `exp (∫_W (e^{i⟨t, g⟩} - 1 - i⟨t, g⟩) dΛ)`.

For a triangular scheme of intensities `Λ n`, windows `W n` and functions `f n` with identity
covariance, `∫_{W n} ⟨v, f n⟩² dΛ n = ‖v‖²`, the Lindeberg condition
`∫_{W n ∩ {‖f n‖ > ε}} ‖f n‖² dΛ n → 0` gives convergence in distribution of the Poisson integrals
to the standard Gaussian. The proof compares the exponent of the characteristic function with
`-‖t‖²/2`, using `|e^{iθ} - 1 - iθ + θ²/2| ≤ min(|θ|³/6, θ²)` below and above the level `ε`.

## Main results

* `TauCeti.poissonIntegral`: the centred Poisson integral of a configuration.
* `TauCeti.integral_poissonIntegral`: the Poisson integral has mean zero.
* `TauCeti.charFun_map_poissonIntegral`: its characteristic function.
* `TauCeti.tendstoInDistribution_poissonIntegral_stdGaussian`: the Lindeberg central limit theorem
  in a finite-dimensional real inner product space.
* `TauCeti.tendstoInDistribution_poissonIntegral`: the same statement in `EuclideanSpace ℝ ι`, with
  limit `multivariateGaussian 0 1`.

## References

* Yu. A. Kutoyants, *Statistical Inference for Spatial Poisson Processes*, Lecture Notes in
  Statistics 134, Springer, 1998, Theorem 1.2 and the Lindeberg condition (1.21), p. 26.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal RealInnerProductSpace TauCeti.FiniteConfiguration

namespace TauCeti

variable {S E : Type*} [MeasurableSpace S] [NormedAddCommGroup E]

section Definition

variable [NormedSpace ℝ E]

/-- The Poisson integral `∑_{u ∈ x} g(u) - ∫_W g dΛ` of `g` against the configuration `x`,
centred by the integral of `g` over the window. -/
noncomputable def poissonIntegral (Λ : Measure S) (W : Set S) (g : S → E) (x : Finset S) : E :=
  ∑ u ∈ x, g u - ∫ u in W, g u ∂Λ

/-- The defining formula of `TauCeti.poissonIntegral`. -/
theorem poissonIntegral_def (Λ : Measure S) (W : Set S) (g : S → E) (x : Finset S) :
    poissonIntegral Λ W g x = ∑ u ∈ x, g u - ∫ u in W, g u ∂Λ :=
  (rfl)

/-- The Poisson integral of a measurable function is measurable. -/
theorem measurable_poissonIntegral [MeasurableEq S] [MeasurableSpace E] [MeasurableAdd₂ E]
    [MeasurableSub E] {Λ : Measure S} {W : Set S} {g : S → E} (hg : Measurable g) :
    Measurable (poissonIntegral Λ W g) :=
  (measurable_sum_config hg).sub_const _

/-- **Mean zero.** On a window where the intensity is diffuse the Poisson integral has mean zero:
Campbell's formula gives `∫_W g dΛ` for the mean of the sum. On a window of infinite mass the
Poisson law is zero. -/
theorem integral_poissonIntegral [MeasurableEq S] {Λ : Measure S} {W : Set S}
    [NullSingletonClass (Λ.restrict W)] (g : S → E) :
    ∫ x, poissonIntegral Λ W g x ∂poissonConfigLaw Λ W = 0 := by
  by_cases hW : Λ W = ∞
  · simp [poissonConfigLaw_eq_zero_of_measure_eq_top Λ hW]
  have := isProbabilityMeasure_poissonConfigLaw Λ hW
  simp only [poissonIntegral_def]
  by_cases hE : CompleteSpace E
  swap
  · exact integral_of_not_completeSpace hE
  by_cases hg : IntegrableOn g W Λ
  · rw [integral_sub ((integrable_sum_poissonConfigLaw_iff hW).2 hg) (integrable_const _),
      integral_sum_poissonConfigLaw hW, integral_const, probReal_univ, one_smul, sub_self]
  · simp [integral_undef hg, integral_sum_poissonConfigLaw hW]

end Definition

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Characteristic function of a Poisson integral.** On a window of finite diffuse intensity,
for `g` measurable and integrable on the window, the law of the Poisson integral has
characteristic function `exp (∫_W (e^{i⟨t, g⟩} - 1 - i⟨t, g⟩) dΛ)`. -/
theorem charFun_map_poissonIntegral [MeasurableEq S] {Λ : Measure S} {W : Set S}
    [NullSingletonClass (Λ.restrict W)] (hW : Λ W ≠ ∞) {g : S → E} (hg : Measurable g)
    (hi : IntegrableOn g W Λ) (t : E) :
    charFun ((poissonConfigLaw Λ W).map (poissonIntegral Λ W g)) t =
      Complex.exp (∫ u in W, (Complex.exp (⟪t, g u⟫ * Complex.I) - 1 -
        ⟪t, g u⟫ * Complex.I) ∂Λ) := by
  have : IsFiniteMeasure (Λ.restrict W) := isFiniteMeasure_restrict.2 hW
  have hexp : IntegrableOn (fun u ↦ Complex.exp (⟪t, g u⟫ * Complex.I)) W Λ :=
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun u ↦ by simp [Complex.norm_exp_ofReal_mul_I])
  have hθ : IntegrableOn (fun u ↦ (⟪t, g u⟫ : ℂ) * Complex.I) W Λ :=
    ((hi.const_inner t).ofReal).mul_const _
  have hpt (x : Finset S) : Complex.exp (⟪poissonIntegral Λ W g x, t⟫ * Complex.I) =
      (∏ u ∈ x, Complex.exp (⟪t, g u⟫ * Complex.I)) *
        Complex.exp (-(⟪t, ∫ u in W, g u ∂Λ⟫ * Complex.I)) := by
    rw [real_inner_comm, poissonIntegral_def, inner_sub_right, inner_sum, Complex.ofReal_sub,
      Complex.ofReal_sum, sub_mul, sum_mul, sub_eq_add_neg, Complex.exp_add, Complex.exp_sum]
  rw [charFun_apply, integral_map (measurable_poissonIntegral hg).aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  simp_rw [hpt, integral_mul_const, integral_prod_poissonConfigLaw hW hexp, ← Complex.exp_add]
  congr 1
  rw [integral_sub (f := fun u ↦ Complex.exp (⟪t, g u⟫ * Complex.I) - 1)
    (hexp.sub (integrable_const _)) hθ, integral_mul_const, integral_complex_ofReal,
    integral_inner hi, sub_eq_add_neg]

/-- The identity covariance puts `g` in `L²`: the squared norm is the sum of the squared
coordinates in an orthonormal basis, each with integral `1`. -/
private theorem memLp_two_of_integral_inner_sq {ν : Measure S} {g : S → E} (hg : Measurable g)
    (hcov : ∀ v : E, ∫ u, ⟪v, g u⟫ ^ 2 ∂ν = ‖v‖ ^ 2) : MemLp g 2 ν := by
  let b := stdOrthonormalBasis ℝ E
  rw [memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable]
  simp_rw [← b.sum_sq_inner_right]
  refine integrable_finsetSum _ fun i _ ↦ Integrable.of_integral_ne_zero ?_
  simp [hcov, b.orthonormal.1 i]

/-- The pointwise Lindeberg bound: `|e^{iθ} - 1 - iθ + θ²/2|` is at most `ε c θ²/6` when
`|θ| ≤ c y` with `y ≤ ε`, and at most `c² y²` when `y > ε`. -/
private theorem norm_exp_mul_I_sub_le_lindeberg {θ c y ε : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hθ : |θ| ≤ c * y) :
    ‖Complex.exp (θ * Complex.I) - (1 + θ * Complex.I - θ ^ 2 / 2)‖ ≤
      ε * c * θ ^ 2 / 6 + c ^ 2 * if ε < y then y ^ 2 else 0 := by
  split_ifs with h
  · have h2 : θ ^ 2 ≤ (c * y) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg θ) hθ 2
    have : 0 ≤ ε * c * θ ^ 2 / 6 := by positivity
    linarith [norm_exp_ofReal_mul_I_sub_le_sq θ]
  · have h' : |θ| ≤ ε * c := by
      rw [mul_comm ε]
      exact hθ.trans (mul_le_mul_of_nonneg_left (not_lt.1 h) hc)
    calc _ ≤ |θ| ^ 3 / 6 := norm_exp_ofReal_mul_I_sub_le_cube θ
      _ = |θ| * θ ^ 2 / 6 := by rw [pow_succ', sq_abs]
      _ ≤ ε * c * θ ^ 2 / 6 := by gcongr
      _ = _ := by ring

omit [FiniteDimensional ℝ E] in
/-- The exponent of the characteristic function is the Taylor remainder minus half the variance. -/
private theorem integral_exp_sub_eq {ν : Measure S} {g : S → E} (hg : Measurable g)
    (hg2 : MemLp g 2 ν) (t : E) :
    ∫ u, (Complex.exp (⟪t, g u⟫ * Complex.I) - 1 - ⟪t, g u⟫ * Complex.I) ∂ν =
      (∫ u, (Complex.exp (⟪t, g u⟫ * Complex.I) -
        (1 + ⟪t, g u⟫ * Complex.I - (⟪t, g u⟫ : ℂ) ^ 2 / 2)) ∂ν) -
        ((∫ u, ⟪t, g u⟫ ^ 2 ∂ν : ℝ) : ℂ) / 2 := by
  have hθ := (hg2.const_inner t).integrable_sq
  have hψ : Integrable (fun u ↦ Complex.exp (⟪t, g u⟫ * Complex.I) -
      (1 + ⟪t, g u⟫ * Complex.I - (⟪t, g u⟫ : ℂ) ^ 2 / 2)) ν :=
    hθ.mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun u ↦ norm_exp_ofReal_mul_I_sub_le_sq _)
  have hsplit : ∫ u, (Complex.exp (⟪t, g u⟫ * Complex.I) - 1 - ⟪t, g u⟫ * Complex.I) ∂ν =
      ∫ u, ((Complex.exp (⟪t, g u⟫ * Complex.I) -
        (1 + ⟪t, g u⟫ * Complex.I - (⟪t, g u⟫ : ℂ) ^ 2 / 2)) - ((⟪t, g u⟫ ^ 2 : ℝ) : ℂ) / 2) ∂ν :=
    integral_congr_ae (ae_of_all _ fun u ↦ by push_cast; ring)
  rw [hsplit, integral_sub hψ (g := fun u ↦ ((⟪t, g u⟫ ^ 2 : ℝ) : ℂ) / 2)
    (by exact hθ.ofReal.div_const 2), integral_div, integral_complex_ofReal]

omit [FiniteDimensional ℝ E] in
/-- The Taylor remainder integrates to at most `ε ‖t‖ ∫ ⟨t, g⟩²/6` plus `‖t‖²` times the
Lindeberg integral at level `ε`. -/
private theorem norm_integral_exp_sub_le {ν : Measure S} {g : S → E} (hg : Measurable g)
    (hg2 : MemLp g 2 ν) (t : E) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖∫ u, (Complex.exp (⟪t, g u⟫ * Complex.I) -
        (1 + ⟪t, g u⟫ * Complex.I - (⟪t, g u⟫ : ℂ) ^ 2 / 2)) ∂ν‖ ≤
      ε * ‖t‖ * (∫ u, ⟪t, g u⟫ ^ 2 ∂ν) / 6 +
        ‖t‖ ^ 2 * ∫ u, {u | ε < ‖g u‖}.indicator (fun u ↦ ‖g u‖ ^ 2) u ∂ν := by
  have hθ := (hg2.const_inner t).integrable_sq
  have hind : Integrable ({u | ε < ‖g u‖}.indicator fun u ↦ ‖g u‖ ^ 2) ν :=
    (hg2.integrable_norm_pow two_ne_zero).indicator (measurableSet_lt measurable_const hg.norm)
  calc _ ≤ ∫ u, (ε * ‖t‖ * ⟪t, g u⟫ ^ 2 / 6 +
        ‖t‖ ^ 2 * {u | ε < ‖g u‖}.indicator (fun u ↦ ‖g u‖ ^ 2) u) ∂ν := by
        refine norm_integral_le_of_norm_le (((hθ.const_mul _).div_const _).add
          (hind.const_mul _)) (ae_of_all _ fun u ↦ ?_)
        simpa only [Set.indicator_apply, Set.mem_ofPred_eq] using
          norm_exp_mul_I_sub_le_lindeberg (norm_nonneg t) hε (abs_real_inner_le_norm t (g u))
    _ = _ := by
        rw [integral_add ((hθ.const_mul _).div_const _) (hind.const_mul _), integral_div,
          integral_const_mul, integral_const_mul]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The Lindeberg integral as a real integral of an indicator. -/
private theorem setIntegral_indicator_norm_sq {ν : Measure S} {g : S → E} (hg : Measurable g)
    (W : Set S) (ε : ℝ) :
    ∫ u in W, {u | ε < ‖g u‖}.indicator (fun u ↦ ‖g u‖ ^ 2) u ∂ν =
      (∫⁻ u in W ∩ {u | ε < ‖g u‖}, ‖g u‖ₑ ^ 2 ∂ν).toReal := by
  have hs : MeasurableSet {u | ε < ‖g u‖} := measurableSet_lt measurable_const hg.norm
  rw [integral_indicator hs, Measure.restrict_restrict hs, Set.inter_comm,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
      (hg.norm.pow_const 2).aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun u ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

omit [FiniteDimensional ℝ E] in
/-- Under the Lindeberg condition the Taylor remainders of the exponents tend to zero. -/
private theorem tendsto_integral_exp_sub {Λ : ℕ → Measure S} {W : ℕ → Set S} {f : ℕ → S → E}
    (hfm : ∀ n, Measurable (f n)) (hf2 : ∀ n, MemLp (f n) 2 ((Λ n).restrict (W n)))
    (hcov : ∀ n (v : E), ∫ u in W n, ⟪v, f n u⟫ ^ 2 ∂Λ n = ‖v‖ ^ 2)
    (hL : ∀ ε > 0, Tendsto (fun n ↦ ∫⁻ u in W n ∩ {u | ε < ‖f n u‖}, ‖f n u‖ₑ ^ 2 ∂Λ n)
      atTop (𝓝 0)) (t : E) :
    Tendsto (fun n ↦ ∫ u in W n, (Complex.exp (⟪t, f n u⟫ * Complex.I) -
      (1 + ⟪t, f n u⟫ * Complex.I - (⟪t, f n u⟫ : ℂ) ^ 2 / 2)) ∂Λ n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun n ↦ ha.trans_le (norm_nonneg _),
    fun a ha ↦ ?_⟩
  -- Choose the level `ε` so that the part below the level is less than `a`.
  set ε := a / (‖t‖ ^ 3 + 1)
  have hε : 0 < ε := by positivity
  have hlt : ε * ‖t‖ * ‖t‖ ^ 2 / 6 < a := by
    have : ε * ‖t‖ * ‖t‖ ^ 2 ≤ a := by
      rw [mul_assoc, show ‖t‖ * ‖t‖ ^ 2 = ‖t‖ ^ 3 by ring, div_mul_eq_mul_div,
        div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hLn : Tendsto (fun n ↦ ‖t‖ ^ 2 * ∫ u in W n,
      {u | ε < ‖f n u‖}.indicator (fun u ↦ ‖f n u‖ ^ 2) u ∂Λ n) atTop (𝓝 0) := by
    simp_rw [setIntegral_indicator_norm_sq (hfm _)]
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hL ε hε)).const_mul
      (‖t‖ ^ 2)
  filter_upwards [hLn.eventually (gt_mem_nhds (sub_pos.2 hlt))] with n hn
  have := norm_integral_exp_sub_le (hfm n) (hf2 n) t hε.le
  rw [hcov n t] at this
  linarith

/-- **Lindeberg central limit theorem for Poisson integrals.** For windows on which the
intensities are diffuse and the Poisson laws are probability measures (so the windows have finite
mass), and measurable `f n` with identity covariance, the Lindeberg condition gives convergence in
distribution of the Poisson integrals to the standard Gaussian. -/
theorem tendstoInDistribution_poissonIntegral_stdGaussian [MeasurableEq S]
    (Λ : ℕ → Measure S) (W : ℕ → Set S) [∀ n, NullSingletonClass ((Λ n).restrict (W n))]
    [∀ n, IsProbabilityMeasure (poissonConfigLaw (Λ n) (W n))] (f : ℕ → S → E)
    (hfm : ∀ n, Measurable (f n))
    (hcov : ∀ n (v : E), ∫ u in W n, ⟪v, f n u⟫ ^ 2 ∂Λ n = ‖v‖ ^ 2)
    (hL : ∀ ε > 0, Tendsto (fun n ↦ ∫⁻ u in W n ∩ {u | ε < ‖f n u‖}, ‖f n u‖ₑ ^ 2 ∂Λ n)
      atTop (𝓝 0)) :
    TendstoInDistribution (fun n ↦ poissonIntegral (Λ n) (W n) (f n)) atTop id
      (fun n ↦ poissonConfigLaw (Λ n) (W n)) (stdGaussian E) := by
  -- The Poisson law is zero on windows of infinite mass, so the windows have finite mass.
  have hW (n : ℕ) : Λ n (W n) ≠ ∞ := fun h ↦ by
    simpa [poissonConfigLaw_eq_zero_of_measure_eq_top _ h] using
      measure_univ (μ := poissonConfigLaw (Λ n) (W n))
  have hf2 (n : ℕ) : MemLp (f n) 2 ((Λ n).restrict (W n)) :=
    memLp_two_of_integral_inner_sq (hfm n) (hcov n)
  have hi (n : ℕ) : IntegrableOn (f n) (W n) (Λ n) :=
    have : IsFiniteMeasure ((Λ n).restrict (W n)) := isFiniteMeasure_restrict.2 (hW n)
    (hf2 n).integrable one_le_two
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ (measurable_poissonIntegral (hfm n)).aemeasurable) aemeasurable_id fun t ↦ ?_
  rw [Measure.map_id, charFun_stdGaussian]
  have hlim := (tendsto_integral_exp_sub hfm hf2 hcov hL t).sub_const (((‖t‖ : ℂ)) ^ 2 / 2)
  rw [zero_sub, ← neg_div] at hlim
  refine ((Complex.continuous_exp.tendsto _).comp hlim).congr fun n ↦ ?_
  rw [Function.comp_apply, charFun_map_poissonIntegral (hW n) (hfm n) (hi n),
    integral_exp_sub_eq (hfm n) (hf2 n) t, hcov n t]
  push_cast
  ring_nf

/-- **Lindeberg central limit theorem for Poisson integrals** in `EuclideanSpace ℝ ι`, with
the standard Gaussian written as `multivariateGaussian 0 1`. -/
theorem tendstoInDistribution_poissonIntegral {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableEq S] (Λ : ℕ → Measure S) (W : ℕ → Set S)
    [∀ n, NullSingletonClass ((Λ n).restrict (W n))]
    [∀ n, IsProbabilityMeasure (poissonConfigLaw (Λ n) (W n))]
    (f : ℕ → S → EuclideanSpace ℝ ι) (hfm : ∀ n, Measurable (f n))
    (hcov : ∀ n (v : EuclideanSpace ℝ ι), ∫ u in W n, ⟪v, f n u⟫ ^ 2 ∂Λ n = ‖v‖ ^ 2)
    (hL : ∀ ε > 0, Tendsto (fun n ↦ ∫⁻ u in W n ∩ {u | ε < ‖f n u‖}, ‖f n u‖ₑ ^ 2 ∂Λ n)
      atTop (𝓝 0)) :
    TendstoInDistribution (fun n ↦ poissonIntegral (Λ n) (W n) (f n)) atTop id
      (fun n ↦ poissonConfigLaw (Λ n) (W n)) (multivariateGaussian 0 1) := by
  simpa only [multivariateGaussian_zero_one] using
    tendstoInDistribution_poissonIntegral_stdGaussian Λ W f hfm hcov hL

end TauCeti

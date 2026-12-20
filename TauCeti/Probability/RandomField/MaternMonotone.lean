/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Analysis.PositiveDefinite.Isotropic
public import TauCeti.Probability.RandomField.MaternSpectral
import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
import TauCeti.Probability.Distributions.Gamma.Beta

/-!
# Complete monotonicity of the Matérn correlation

The Matérn correlation `φ_{ν,θ}` is a mixture of Gaussians in the lag, so `t ↦ φ_{ν,θ}(√t)` is a
Laplace transform and `φ_{ν,θ}` is the radial profile of a positive definite function on `ℝ^d` for
every `d`. In the lag `t` itself it is completely monotone only for small orders:

* for `ν < 1/2` a Gamma variable of shape `ν` is the product of independent variables with the laws
  `Beta(ν, 1/2 - ν)` and `Gamma(1/2)`, so `φ_{ν,θ}` is a mixture of the exponentials
  `φ_{1/2,s}(t) = e^{-t/s}`;
* for `ν > 1/2` the function has the derivative `0` at `0`. A function convex on `[0, ∞)` with this
  property is at least its value `1` at `0` there, while `φ_{ν,θ} < 1` off `0`.

## Main statements

* `TauCeti.maternCorrelation_mem_isotropicClassInf`: `φ_{ν,θ}` is in `Φ_∞` for all `ν, θ > 0`.
* `TauCeti.maternCorrelation_lt_one`: `φ_{ν,θ}(t) < 1` for `t ≠ 0`.
* `TauCeti.maternCorrelation_eq_integral_betaMeasure`: the mixture of exponentials for `ν < 1/2`.
* `TauCeti.hasDerivAt_maternCorrelation_zero`: the derivative at `0` vanishes for `ν > 1/2`.
* `TauCeti.maternCorrelation_completelyMonotone_iff`: for `ν, θ > 0` the Matérn correlation is
  completely monotone exactly when `ν ≤ 1/2`.

## References

* T. Gneiting, *Strictly and non-strictly positive definite functions on spheres*, Bernoulli 19
  (2013), Table 2, p. 1330, and Example 2, p. 1345.

The Gaussian and the exponential mixture follow `MSSS/RandomFields/Matern/Basic.lean`
(`MSSS.maternCorrelation_mem_isotropicClassInf`, `MSSS.maternCorrelation_completelyMonotone_iff`)
of B. Braams, `lean-MSSS` (<https://github.com/bjbraams/lean-MSSS>).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology

namespace TauCeti

variable {ν θ : ℝ}

/-- **The Matérn correlation lies in `Φ_∞`**: it is the radial profile of a positive definite
function on `ℝ^d` for every `d`. -/
theorem maternCorrelation_mem_isotropicClassInf (hν : 0 < ν) (hθ : 0 < θ) :
    maternCorrelation ν θ ∈ isotropicClassInf := by
  have := isProbabilityMeasure_gammaMeasure hν one_pos
  refine mem_isotropicClassInf_of_completelyMonotone_sqrt
    ((isContinuousCompletelyMonotoneOnIoi_integral_exp_neg_mul (μ := gammaMeasure ν 1)
      (r := fun u ↦ (4 * θ ^ 2 * u)⁻¹) (by fun_prop) ?_).congr fun t ht ↦ ?_)
    (maternCorrelation_zero ν θ)
  · filter_upwards [ae_pos_gammaMeasure ν 1] with u hu
    exact inv_nonneg.2 (mul_nonneg (by positivity) hu.le)
  · simp only [maternCorrelation_eq_integral_gammaMeasure hν hθ, sq_sqrt (mem_Ici.1 ht),
      div_eq_mul_inv]

/-! ### Orders at most `1/2` -/

/-- Below the order `1/2` the Matérn correlation is a mixture of exponentials. -/
theorem maternCorrelation_eq_integral_betaMeasure {t : ℝ} (hν : 0 < ν) (hν' : ν < 1 / 2)
    (hθ : 0 < θ) (ht : 0 ≤ t) :
    maternCorrelation ν θ t = ∫ u, exp (-(t * (θ * √u)⁻¹)) ∂betaMeasure ν (1 / 2 - ν) := by
  have hβ : 0 < 1 / 2 - ν := sub_pos.2 hν'
  have := isProbabilityMeasureBeta hν hβ
  have := isProbabilityMeasure_gammaMeasure (a := 1 / 2) (by norm_num) one_pos
  let k (x : ℝ) := exp (-(t ^ 2 / (4 * θ ^ 2 * x)))
  have hk : Measurable k := by fun_prop
  have hprod := map_mul_prod_betaMeasure_gammaMeasure hν hβ one_pos
  rw [add_sub_cancel] at hprod
  have hint : Integrable (fun z : ℝ × ℝ ↦ k (z.1 * z.2))
      ((betaMeasure ν (1 / 2 - ν)).prod (gammaMeasure (1 / 2) 1)) := by
    refine (integrable_const (1 : ℝ)).mono'
      (hk.comp (by fun_prop : Measurable fun z : ℝ × ℝ ↦ z.1 * z.2)).aestronglyMeasurable ?_
    have h₁ := (Measure.quasiMeasurePreserving_fst (μ := betaMeasure ν (1 / 2 - ν))
      (ν := gammaMeasure (1 / 2) 1)).ae (ae_mem_Ioo_betaMeasure ν (1 / 2 - ν))
    have h₂ := (Measure.quasiMeasurePreserving_snd (μ := betaMeasure ν (1 / 2 - ν))
      (ν := gammaMeasure (1 / 2) 1)).ae (ae_pos_gammaMeasure (1 / 2) 1)
    filter_upwards [h₁, h₂] with z hz₁ hz₂
    rw [norm_of_nonneg (exp_pos _).le, exp_le_one_iff, neg_nonpos]
    have := mul_pos hz₁.1 hz₂
    positivity
  rw [maternCorrelation_eq_integral_gammaMeasure hν hθ, ← hprod,
    integral_map (by fun_prop) hk.aestronglyMeasurable, integral_prod _ hint]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_Ioo_betaMeasure ν (1 / 2 - ν)] with u hu
  have hs : 0 < θ * √u := mul_pos hθ (sqrt_pos.2 hu.1)
  rw [← div_eq_mul_inv, ← neg_div, ← maternCorrelation_half hs ht,
    maternCorrelation_eq_integral_gammaMeasure (by norm_num) hs]
  simp only [k, mul_pow, sq_sqrt hu.1.le, mul_assoc]

/-! ### The behaviour at the origin -/

/-- The deficit of the Matérn correlation as an integral against the Gamma law. The integrand is
integrable. -/
private theorem integrable_and_maternCorrelation_sub_one_eq (hν : 0 < ν) (hθ : 0 < θ) (t : ℝ) :
    Integrable (fun u ↦ exp (-(t ^ 2 / (4 * θ ^ 2 * u))) - 1) (gammaMeasure ν 1) ∧
      maternCorrelation ν θ t - 1 =
        ∫ u, (exp (-(t ^ 2 / (4 * θ ^ 2 * u))) - 1) ∂gammaMeasure ν 1 := by
  have := isProbabilityMeasure_gammaMeasure hν one_pos
  have hi : Integrable (fun u ↦ exp (-(t ^ 2 / (4 * θ ^ 2 * u)))) (gammaMeasure ν 1) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_pos_gammaMeasure ν 1] with u hu
    rw [norm_of_nonneg (exp_pos _).le, exp_le_one_iff, neg_nonpos]
    positivity
  refine ⟨hi.sub (integrable_const 1), ?_⟩
  rw [integral_sub hi (integrable_const 1), maternCorrelation_eq_integral_gammaMeasure hν hθ]
  simp

/-- The Matérn correlation is strictly less than `1` off the origin, for every scale `θ`. -/
theorem maternCorrelation_lt_one {t : ℝ} (hν : 0 < ν) (θ : ℝ) (ht : t ≠ 0) :
    maternCorrelation ν θ t < 1 := by
  rcases le_or_gt θ 0 with hθ | hθ
  · exact (maternCorrelation_of_nonpos ν hθ ht).trans_lt one_pos
  have := isProbabilityMeasure_gammaMeasure hν one_pos
  obtain ⟨hi, heq⟩ := integrable_and_maternCorrelation_sub_one_eq hν hθ t
  rw [← sub_neg, heq, ← neg_pos, ← integral_neg]
  have hpos : ∀ᵐ u ∂gammaMeasure ν 1, 0 < -(exp (-(t ^ 2 / (4 * θ ^ 2 * u))) - 1) := by
    filter_upwards [ae_pos_gammaMeasure ν 1] with u hu
    rw [neg_pos, sub_neg, exp_lt_one_iff, neg_lt_zero]
    positivity
  refine (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun u hu ↦ hu.le) hi.neg).2 ?_
  exact one_pos.trans_eq ((prob_compl_eq_zero_iff₀
    hi.neg.aestronglyMeasurable.nullMeasurableSet_support).1 (hpos.mono fun u hu ↦ hu.ne')).symm

/-- **Flatness of the Matérn correlation at the origin.** For `1/2 < ν` the Matérn correlation has
the derivative `0` at `0`. -/
theorem hasDerivAt_maternCorrelation_zero (hν : 1 / 2 < ν) (hθ : 0 < θ) :
    HasDerivAt (maternCorrelation ν θ) 0 0 := by
  have hν0 : 0 < ν := by linarith
  have hint : Integrable (fun u ↦ (2 * θ)⁻¹ * u ^ (-(1 / 2) : ℝ)) (gammaMeasure ν 1) :=
    ((integrable_rpow_gammaMeasure_iff hν0 one_pos _).2 (by linarith)).const_mul _
  rw [hasDerivAt_iff_tendsto_slope]
  simp only [slope_fun_def_field, maternCorrelation_zero, sub_zero,
    (integrable_and_maternCorrelation_sub_one_eq hν0 hθ _).2, ← integral_div]
  have h0 : 𝓝 (0 : ℝ) = 𝓝 (∫ _, (0 : ℝ) ∂gammaMeasure ν 1) := by rw [integral_zero]
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun t ↦
    (by fun_prop : Measurable _).aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_) hint ?_
  · filter_upwards [ae_pos_gammaMeasure ν 1] with u hu
    -- `1 - exp (-y ^ 2) ≤ y` for `y = |t| / (2 * θ * √u)`
    set y := (2 * θ)⁻¹ * u ^ (-(1 / 2) : ℝ) * |t|
    have hy : 0 ≤ y := by positivity
    have hy2 : t ^ 2 / (4 * θ ^ 2 * u) = y ^ 2 := by
      simp only [y, mul_pow, sq_abs, ← rpow_mul_natCast hu.le]
      norm_num [rpow_neg_one]
      field_simp
      norm_num
    rw [hy2, norm_div, norm_eq_abs, norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (exp_le_one_iff.2 (by nlinarith)))]
    refine div_le_of_le_mul₀ (abs_nonneg t) (by positivity) ?_
    have := add_one_le_exp (-y ^ 2)
    have := exp_pos (-y ^ 2)
    rcases le_total y 1 with h | h <;> nlinarith
  · filter_upwards with u
    have h : HasDerivAt (fun t ↦ exp (-(t ^ 2 / (4 * θ ^ 2 * u)))) 0 0 :=
      (((hasDerivAt_pow 2 (0 : ℝ)).div_const (4 * θ ^ 2 * u)).fun_neg.exp).congr_deriv (by simp)
    simpa [slope_fun_def_field] using hasDerivAt_iff_tendsto_slope.1 h

/-! ### The characterization -/

/-- **Complete monotonicity of the Matérn correlation** (Gneiting (2013), Example 2): for
`ν, θ > 0` the Matérn correlation is completely monotone exactly when `ν ≤ 1/2`. -/
theorem maternCorrelation_completelyMonotone_iff (hν : 0 < ν) (hθ : 0 < θ) :
    IsContinuousCompletelyMonotoneOnIoi (maternCorrelation ν θ) ↔ ν ≤ 1 / 2 := by
  refine ⟨fun h ↦ le_of_not_gt fun hν' ↦ ?_, fun h ↦ ?_⟩
  · -- Convexity on `[0, 1]` gives `(φ t - 1) / t ≤ φ 1 - 1`, and the left side tends to `0`.
    refine (maternCorrelation_lt_one hν θ one_ne_zero).not_ge ?_
    have hlim := (hasDerivAt_iff_tendsto_slope.1
      (hasDerivAt_maternCorrelation_zero hν' hθ)).mono_left (nhdsGT_le_nhdsNE 0)
    refine sub_nonneg.1 (le_of_tendsto hlim ?_)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hc := h.convexOn.2 self_mem_Ici (mem_Ici.2 zero_le_one) (sub_nonneg.2 ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, maternCorrelation_zero] at hc
    rw [slope_def_field, maternCorrelation_zero, sub_zero, div_le_iff₀ ht.1]
    linarith
  · rcases h.eq_or_lt with rfl | h
    · refine (IsContinuousCompletelyMonotoneOnIoi.of_isCompletelyMonotone
        (isCompletelyMonotone_exp_neg_mul (inv_pos.2 hθ).le)).congr fun t ht ↦ ?_
      rw [maternCorrelation_half hθ ht]
      congr 1
      ring
    · have := isProbabilityMeasureBeta hν (sub_pos.2 h)
      exact (isContinuousCompletelyMonotoneOnIoi_integral_exp_neg_mul
        (μ := betaMeasure ν (1 / 2 - ν)) (r := fun u ↦ (θ * √u)⁻¹) (by fun_prop)
        (ae_of_all _ fun u ↦ by positivity)).congr
          fun t ht ↦ maternCorrelation_eq_integral_betaMeasure hν h hθ ht

end TauCeti

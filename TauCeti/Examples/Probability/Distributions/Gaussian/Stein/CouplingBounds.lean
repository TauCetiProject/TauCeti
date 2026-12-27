/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.UniformOn
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.DecimalBounds
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Real
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Binomial.Complement
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.DecimalBounds
import TauCeti.Probability.Distributions.Gaussian.IntegratedCdf
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Distributions.PoissonBinomial.SizeBias

/-!
# Checks for the bounds from exchangeable pairs and size-bias couplings

Two bounds on the `1`-Wasserstein distance `W₁` to the standard normal law are compared with exact
distances, and the need for one hypothesis of each is shown. They are
`TauCeti.Probability.wassersteinEDist_le_of_steinPair`, for an exchangeable pair `(W, W′)` with
`E[W′ | W] = (1 - a) W`, and `TauCeti.Probability.wassersteinEDist_le_of_sizeBias`, for a variable
`X` coupled with a variable `Xˢ` that has its size-biased law.

* **One random sign.** The distance is `0.5354`. The bound from the pair that replaces the sign by
  an independent copy is `4/3`.
* **Four fair coins.** The distance from the law of the number of heads minus `2` is `0.2571`. The
  bound from the size-bias coupling is `√(2/π) / 2 + 1 = 1.3989…`.
* **Integrability of `W`.** For `W′ = W` without a first moment, `E[W′ | W] = (1 - a) W` holds with
  `a = 1`, since the conditional expectation of a non-integrable function is `0` by convention. The
  bound would be `√(2/π)`, but the distance is infinite.
* **The sign of `X`.** The reference states the size-bias bound for `X ≥ 0`, with the mean `μ` of
  `X` as a factor. For minus the number of heads in four fair tosses the size-bias identity holds
  with `μ = -2`, and that expression is `-(√(2/π) / 2 + 1) < 0`, so it is no bound. The bound
  `TauCeti.Probability.wassersteinEDist_le_of_sizeBias` has the factor `|μ|` and needs no sign
  condition.

The distances are areas between distribution functions, written in terms of the distribution
function `Φ` and the density `φ` of the standard normal law. Each decimal value `v` is checked as
`|x - v| < 5 · 10⁻⁵`.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210-293, Theorem 3.7
  (exchangeable pairs), Theorem 3.13 (size-bias couplings) and Corollary 3.15 (sums of independent
  indicators).
-/

open Finset MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability

public section

namespace TauCeti.Examples.SteinCouplingBounds

/-! ### Decimal bounds -/

/-- `Φ(-1.53413) < 1/16 < Φ(-1.534115)`. -/
private theorem cdf_lt_one_sixteenth_lt_cdf :
    cdf (gaussianReal 0 1) (-1.53413) < 1 / 16 ∧
      1 / 16 < cdf (gaussianReal 0 1) (-1.534115) := by
  have hlo := mul_sum_range_two_mul_le_cdf_gaussianReal_sub_half (r := 1.53413) (by norm_num)
    (by norm_num) 8
  have hhi := cdf_gaussianReal_sub_half_le_mul_sum_range_two_mul_add_one (r := 1.534115)
    (by norm_num) (by norm_num) 8
  have h1 := inv_sqrt_two_mul_pi_gt_d8
  have h2 := inv_sqrt_two_mul_pi_lt_d8
  rw [cdf_gaussianReal_zero_one_neg, cdf_gaussianReal_zero_one_neg]
  rw [div_eq_mul_inv _ √(2 * π)] at hlo hhi
  generalize (√(2 * π))⁻¹ = s at hlo hhi h1 h2
  norm_num [sum_range_succ, Nat.factorial] at hlo hhi h1 h2 ⊢
  constructor <;> linarith

/-- `Φ(-0.48879) < 5/16 < Φ(-0.48877)`. -/
private theorem cdf_lt_five_sixteenths_lt_cdf :
    cdf (gaussianReal 0 1) (-0.48879) < 5 / 16 ∧
      5 / 16 < cdf (gaussianReal 0 1) (-0.48877) := by
  have hlo := mul_sum_range_two_mul_le_cdf_gaussianReal_sub_half (r := 0.48879) (by norm_num)
    (by norm_num) 8
  have hhi := cdf_gaussianReal_sub_half_le_mul_sum_range_two_mul_add_one (r := 0.48877)
    (by norm_num) (by norm_num) 8
  have h1 := inv_sqrt_two_mul_pi_gt_d8
  have h2 := inv_sqrt_two_mul_pi_lt_d8
  rw [cdf_gaussianReal_zero_one_neg, cdf_gaussianReal_zero_one_neg]
  rw [div_eq_mul_inv _ √(2 * π)] at hlo hhi
  generalize (√(2 * π))⁻¹ = s at hlo hhi h1 h2
  norm_num [sum_range_succ, Nat.factorial] at hlo hhi h1 h2 ⊢
  constructor <;> linarith

/-- The density as a multiple of the square of `e^{-x²/4}`, whose exponent is small enough for the
polynomial bounds on the exponential function. -/
private theorem gaussianPDFReal_eq_mul_exp_sq (x : ℝ) :
    gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * rexp (-(x ^ 2 / 4)) ^ 2 := by
  rw [gaussianPDFReal_zero_one, ← exp_natCast_mul]
  congr 2
  push_cast
  ring

/-- `0.122980 < φ(-1.53413)` and `φ(-1.534115) < 0.122986`. -/
private theorem gaussianPDFReal_bounds :
    0.122980 < gaussianPDFReal 0 1 (-1.53413) ∧
      gaussianPDFReal 0 1 (-1.534115) < 0.122986 := by
  have h1 := inv_sqrt_two_mul_pi_gt_d8
  have h2 := inv_sqrt_two_mul_pi_lt_d8
  have e1 := Real.exp_bound (x := -((-1.53413) ^ 2 / 4)) (by norm_num) (n := 8) (by norm_num)
  have e2 := Real.exp_bound (x := -((-1.534115) ^ 2 / 4)) (by norm_num) (n := 8) (by norm_num)
  rw [gaussianPDFReal_eq_mul_exp_sq, gaussianPDFReal_eq_mul_exp_sq]
  rw [abs_le] at e1 e2
  generalize rexp (-((-1.53413) ^ 2 / 4)) = a at e1 ⊢
  generalize rexp (-((-1.534115) ^ 2 / 4)) = b at e2 ⊢
  generalize (√(2 * π))⁻¹ = s at h1 h2 ⊢
  norm_num [sum_range_succ, Nat.factorial, abs_of_nonneg, abs_of_neg] at e1 e2
  have ha : 0.555219 < a := by norm_num; linarith [e1.1]
  have hb0 : 0 ≤ b := by linarith [e2.1]
  have hb : b < 0.555229 := by norm_num; linarith [e2.2]
  constructor
  · calc (0.122980 : ℝ) < 0.39894228 * 0.555219 ^ 2 := by norm_num
      _ ≤ s * a ^ 2 := by gcongr
  · calc s * b ^ 2 ≤ 0.39894229 * 0.555229 ^ 2 := by gcongr
      _ < 0.122986 := by norm_num

/-- At the point `q = -1.53412…` with `Φ(q) = 1/16` the density is `0.12298…`. -/
private theorem gaussianPDFReal_mem_of_cdf_eq_one_sixteenth {q : ℝ}
    (hq : cdf (gaussianReal 0 1) q = 1 / 16) :
    gaussianPDFReal 0 1 q ∈ Set.Ioo 0.122980 0.122986 := by
  have hmono := strictMono_cdf_gaussianReal 0 one_ne_zero
  have h1 := hmono.lt_iff_lt.1 (hq ▸ cdf_lt_one_sixteenth_lt_cdf.1)
  have h2 := hmono.lt_iff_lt.1 (hq ▸ cdf_lt_one_sixteenth_lt_cdf.2)
  exact ⟨gaussianPDFReal_bounds.1.trans_le (gaussianPDFReal_le_of_sq_le (by nlinarith)),
    (gaussianPDFReal_le_of_sq_le (by nlinarith)).trans_lt gaussianPDFReal_bounds.2⟩

/-- At the point `q = -0.48877…` with `Φ(q) = 5/16` the density is `0.35402…`. -/
private theorem gaussianPDFReal_mem_of_cdf_eq_five_sixteenths {q : ℝ}
    (hq : cdf (gaussianReal 0 1) q = 5 / 16) :
    gaussianPDFReal 0 1 q ∈ Set.Ioo 0.354020 0.354026 := by
  have hmono := strictMono_cdf_gaussianReal 0 one_ne_zero
  have h1 := hmono.lt_iff_lt.1 (hq ▸ cdf_lt_five_sixteenths_lt_cdf.1)
  have h2 := hmono.lt_iff_lt.1 (hq ▸ cdf_lt_five_sixteenths_lt_cdf.2)
  have b1 := (gaussianPDFReal_zero_one_bounds (x := -0.48879) (by norm_num)).1
  have b2 := (gaussianPDFReal_zero_one_bounds (x := -0.48877) (by norm_num)).2
  norm_num [sum_range_succ, Nat.factorial] at b1 b2
  have c1 : gaussianPDFReal 0 1 (-0.48879) ≤ gaussianPDFReal 0 1 q :=
    gaussianPDFReal_le_of_sq_le (by nlinarith)
  have c2 : gaussianPDFReal 0 1 q ≤ gaussianPDFReal 0 1 (-0.48877) :=
    gaussianPDFReal_le_of_sq_le (by nlinarith)
  norm_num at c1 c2 ⊢
  constructor <;> linarith

/-- `φ(0) = (2π)^{-1/2} = 0.39894228…`. -/
private theorem gaussianPDFReal_zero_mem :
    gaussianPDFReal 0 1 0 ∈ Set.Ioo 0.39894228 0.39894229 := by
  have h : gaussianPDFReal 0 1 0 = (√(2 * π))⁻¹ := by simp
  rw [h]
  exact ⟨inv_sqrt_two_mul_pi_gt_d8, inv_sqrt_two_mul_pi_lt_d8⟩

/-! ### Exact distances -/

/-- **One random sign.** The `1`-Wasserstein distance from the law of a random sign to the standard
normal law is `0.5354`, to four decimal places. The bound of the exchangeable pair is `4/3`. -/
theorem abs_toReal_wassersteinEDist_rademacherMeasure_sub_lt :
    |(wassersteinEDist 1 rademacherMeasure (gaussianReal 0 1)).toReal - 0.5354| < 5e-5 := by
  obtain ⟨h1, h1'⟩ := cdf_gaussianReal_zero_one_one_mem_Ioo
  obtain ⟨h2, h2'⟩ := gaussianPDFReal_zero_one_one_mem_Ioo
  obtain ⟨h3, h3'⟩ := gaussianPDFReal_zero_mem
  rw [wassersteinEDist_rademacherMeasure_gaussianReal_zero_one, ENNReal.toReal_ofReal (by linarith),
    abs_sub_lt_iff]
  constructor <;> linarith

/-- The centred number of heads in four fair coin tosses. -/
private noncomputable def coinLaw : Measure ℝ := Bin(ℝ, 4, unitInterval.half).map (· - 2)

private instance : IsProbabilityMeasure coinLaw :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- Counting tails instead of heads reverses the sign of the centred number of heads. -/
private theorem map_two_sub_binomial : Bin(ℝ, 4, unitInterval.half).map (2 - ·) = coinLaw := by
  have h := map_sub_map_cast_binomial (R := ℝ) 4 unitInterval.half
  rw [unitInterval.symm_half] at h
  rw [coinLaw, ← h, Measure.map_map (g := (· - (2 : ℝ))) (by fun_prop) (by fun_prop), h]
  refine Measure.map_congr (.of_forall fun x ↦ ?_)
  simp only [Function.comp_apply]
  push_cast
  ring

private instance : coinLaw.IsNegInvariant := by
  refine ⟨?_⟩
  conv_rhs => rw [← map_two_sub_binomial]
  rw [Measure.neg_def, coinLaw, Measure.map_map (g := Neg.neg) (by fun_prop) (by fun_prop)]
  exact Measure.map_congr (.of_forall fun x ↦ neg_sub x 2)

/-- The distribution function of the centred number of heads in four fair coin tosses. -/
private theorem cdf_coinLaw_eq {x : ℝ} {n : ℕ} (h : ∀ k : ℕ, (k : ℝ) - 2 ≤ x ↔ k < n) :
    cdf coinLaw x = ∑ k ∈ range n, (Nat.choose 4 k : ℝ) / 16 := by
  have hpre : (fun k : ℕ ↦ (k : ℝ)) ⁻¹' ((· - 2) ⁻¹' Set.Iic x) = (Finset.range n : Set ℕ) := by
    ext k
    simpa using h k
  rw [cdf_eq_real, coinLaw, map_measureReal_apply (by fun_prop) measurableSet_Iic,
    map_measureReal_apply .of_discrete (measurableSet_Iic.preimage (by fun_prop)), hpre,
    ← sum_measureReal_singleton]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [binomial_half_real_singleton]
  norm_num

/-- The area between a constant level `Φ(q)` and `Φ` over `[a, b)`, when the distribution function
`F` takes the value `Φ(q)` there. -/
private theorem integral_Ico_abs_sub {F : ℝ → ℝ} {a q b : ℝ} (haq : a ≤ q) (hqb : q ≤ b)
    (hF : ∀ x ∈ Set.Ico a b, F x = cdf (gaussianReal 0 1) q) :
    IntegrableOn (fun x ↦ F x - cdf (gaussianReal 0 1) x) (Set.Ico a b) ∧
      ∫ x in Set.Ico a b, ‖F x - cdf (gaussianReal 0 1) x‖ =
        (a * cdf (gaussianReal 0 1) a + gaussianPDFReal 0 1 a) +
          (b * cdf (gaussianReal 0 1) b + gaussianPDFReal 0 1 b) -
          2 * gaussianPDFReal 0 1 q - (a + b) * cdf (gaussianReal 0 1) q := by
  constructor
  · refine IntegrableOn.congr_fun (f := fun x ↦ cdf (gaussianReal 0 1) q -
      cdf (gaussianReal 0 1) x) ?_ (fun x hx ↦ by simp only [hF x hx]) measurableSet_Ico
    exact (integrableOn_const (by simp)).sub
      ((integrableOn_Iic_cdf_gaussianReal b).mono_set fun x hx ↦ hx.2.le)
  · rw [← intervalIntegral_abs_cdf_gaussianReal_sub_cdf haq hqb,
      intervalIntegral.integral_of_le (haq.trans hqb), integral_Ioc_eq_integral_Ioo,
      ← integral_Ico_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
    simp only [hF x hx, Real.norm_eq_abs, abs_sub_comm]

/-- The distance from the centred number of heads in four fair tosses to the standard normal law,
in terms of the points `q` and `r` where `Φ` takes the values `1/16` and `5/16`. -/
private theorem wassersteinEDist_coinLaw {q r : ℝ} (hq : cdf (gaussianReal 0 1) q = 1 / 16)
    (hr : cdf (gaussianReal 0 1) r = 5 / 16) (hq₁ : -2 ≤ q) (hq₂ : q ≤ -1) (hr₁ : -1 ≤ r)
    (hr₂ : r ≤ 0) :
    wassersteinEDist 1 coinLaw (gaussianReal 0 1) =
      ENNReal.ofReal (4 * (gaussianPDFReal 0 1 2 - 2 * (1 - cdf (gaussianReal 0 1) 2)) +
        4 * (gaussianPDFReal 0 1 1 - (1 - cdf (gaussianReal 0 1) 1)) + 2 * gaussianPDFReal 0 1 0 +
          1 - 4 * gaussianPDFReal 0 1 q - 4 * gaussianPDFReal 0 1 r) := by
  -- the number of heads is at most `x + 2` with probability `0`, `1/16` and `5/16`
  have h0 (x : ℝ) (hx : x ∈ Set.Iio (-2 : ℝ)) : cdf coinLaw x = 0 := by
    rw [cdf_coinLaw_eq (n := 0) fun k ↦ ?_, Finset.sum_range_zero]
    simp only [not_lt_zero, iff_false, not_le]
    linarith [Set.mem_Iio.1 hx, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h1 (x : ℝ) (hx : x ∈ Set.Ico (-2 : ℝ) (-1)) :
      cdf coinLaw x = cdf (gaussianReal 0 1) q := by
    rw [hq, cdf_coinLaw_eq (n := 1) fun k ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩]
    · norm_num
    · exact_mod_cast (by linarith [hx.2] : (k : ℝ) < 1)
    · obtain rfl : k = 0 := by omega
      simpa using hx.1
  have h2 (x : ℝ) (hx : x ∈ Set.Ico (-1 : ℝ) 0) : cdf coinLaw x = cdf (gaussianReal 0 1) r := by
    rw [hr, cdf_coinLaw_eq (n := 2) fun k ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩]
    · norm_num [Finset.sum_range_succ]
    · exact_mod_cast (by linarith [hx.2] : (k : ℝ) < 2)
    · have : (k : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ h
      linarith [hx.1]
  have i0 : IntegrableOn (fun x ↦ cdf coinLaw x - cdf (gaussianReal 0 1) x) (Set.Iio (-2)) :=
    ((integrableOn_Iic_cdf_gaussianReal (-2)).mono_set Set.Iio_subset_Iic_self).neg.congr_fun
      (fun x hx ↦ by simp [h0 x hx]) measurableSet_Iio
  have v0 : ∫ x in Set.Iio (-2), ‖cdf coinLaw x - cdf (gaussianReal 0 1) x‖ =
      -2 * cdf (gaussianReal 0 1) (-2) + gaussianPDFReal 0 1 (-2) := by
    rw [← integral_Iic_cdf_gaussianReal, integral_Iic_eq_integral_Iio]
    refine setIntegral_congr_fun measurableSet_Iio fun x hx ↦ ?_
    simp [h0 x hx, abs_of_nonneg (cdf_nonneg (gaussianReal 0 1) x)]
  obtain ⟨i1, v1⟩ := integral_Ico_abs_sub hq₁ hq₂ h1
  obtain ⟨i2, v2⟩ := integral_Ico_abs_sub hr₁ hr₂ h2
  have hU : Set.Iio (0 : ℝ) = (Set.Iio (-2) ∪ Set.Ico (-2) (-1)) ∪ Set.Ico (-1) 0 := by
    rw [Set.Iio_union_Ico_eq_Iio (by norm_num), Set.Iio_union_Ico_eq_Iio (by norm_num)]
  have hd1 : Disjoint (Set.Iio (-2 : ℝ)) (Set.Ico (-2) (-1)) :=
    Set.disjoint_left.2 fun x hx hx' ↦ not_le.2 hx hx'.1
  have hd2 : Disjoint (Set.Iio (-2 : ℝ) ∪ Set.Ico (-2) (-1)) (Set.Ico (-1) 0) := by
    rw [Set.Iio_union_Ico_eq_Iio (by norm_num)]
    exact Set.disjoint_left.2 fun x hx hx' ↦ not_le.2 hx hx'.1
  rw [wassersteinEDist_one_eq_two_mul_setLIntegral_Iic, ← restrict_Iio_eq_restrict_Iic, hU,
    ← ofReal_integral_norm_eq_lintegral_eNorm ((i0.union i1).union i2),
    setIntegral_union hd2 measurableSet_Ico (i0.union i1).norm i2.norm,
    setIntegral_union hd1 measurableSet_Ico i0.norm i1.norm, v0, v1, v2, hq, hr,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  simp only [cdf_gaussianReal_zero_one_neg, gaussianPDFReal_zero_neg]
  ring

/-- **Four fair coins.** The `1`-Wasserstein distance from the law of the centred number of heads in
four fair coin tosses, which has variance `1`, to the standard normal law is `0.2571`, to four
decimal places. The bound of the size-bias coupling is `√(2/π) / 2 + 1 = 1.3989…`. -/
theorem abs_toReal_wassersteinEDist_binomial_four_half_sub_lt :
    |(wassersteinEDist 1 (Bin(ℝ, 4, unitInterval.half).map (· - 2))
      (gaussianReal 0 1)).toReal - 0.2571| < 5e-5 := by
  have hcont : Continuous (cdf (gaussianReal 0 1)) :=
    (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous
  obtain ⟨q, hq, hΦq⟩ := intermediate_value_Icc (by norm_num) hcont.continuousOn
    ⟨cdf_lt_one_sixteenth_lt_cdf.1.le, cdf_lt_one_sixteenth_lt_cdf.2.le⟩
  obtain ⟨r, hr, hΦr⟩ := intermediate_value_Icc (by norm_num) hcont.continuousOn
    ⟨cdf_lt_five_sixteenths_lt_cdf.1.le, cdf_lt_five_sixteenths_lt_cdf.2.le⟩
  obtain ⟨h1, h1'⟩ := cdf_gaussianReal_zero_one_one_mem_Ioo
  obtain ⟨h2, h2'⟩ := cdf_gaussianReal_zero_one_two_mem_Ioo
  obtain ⟨h3, h3'⟩ := gaussianPDFReal_zero_one_one_mem_Ioo
  obtain ⟨h4, h4'⟩ := gaussianPDFReal_zero_one_two_mem_Ioo
  obtain ⟨h5, h5'⟩ := gaussianPDFReal_zero_mem
  obtain ⟨h6, h6'⟩ := gaussianPDFReal_mem_of_cdf_eq_one_sixteenth hΦq
  obtain ⟨h7, h7'⟩ := gaussianPDFReal_mem_of_cdf_eq_five_sixteenths hΦr
  rw [← coinLaw, wassersteinEDist_coinLaw hΦq hΦr (by linarith [hq.1]) (by linarith [hq.2])
    (by linarith [hr.1]) (by linarith [hr.2]), ENNReal.toReal_ofReal (by linarith), abs_sub_lt_iff]
  constructor <;> linarith

/-! ### The hypotheses of the two bounds -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Integrability is needed for exchangeable pairs.** For a variable `W` without a first moment
and `W′ = W`, the condition `E[W′ | W] = (1 - a) W` holds with `a = 1`, because the conditional
expectation of a non-integrable function is `0` by convention. The right side of the bound for
exchangeable pairs is then `√(2/π)`, while the distance is infinite. -/
theorem steinPair_of_not_integrable [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : Measurable W)
    (hint : ¬ Integrable W P) :
    P[W | MeasurableSpace.comap W inferInstance] =ᵐ[P] (fun ω ↦ (1 - 1) * W ω) ∧
      √(2 / π) * ∫ ω, |1 - P[fun ω ↦ (W ω - W ω) ^ 2 | MeasurableSpace.comap W inferInstance] ω /
          (2 * 1)| ∂P + (∫ ω, |W ω - W ω| ^ 3 ∂P) / (3 * 1) = √(2 / π) ∧
      wassersteinEDist 1 (P.map W) (gaussianReal 0 1) = ⊤ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [condExp_of_not_integrable hint]
    exact .of_forall fun ω ↦ by simp
  · simp [← Pi.zero_def]
  · by_contra h
    exact hint ((wassersteinEDist_one_map_gaussianReal_ne_top_iff hW.aemeasurable 0 1).1 h)

/-- The standard Cauchy law has no first moment, so it satisfies the hypotheses of
`steinPair_of_not_integrable`. -/
example : wassersteinEDist 1 ((cauchyMeasure 0 1).map id) (gaussianReal 0 1) = ⊤ :=
  (steinPair_of_not_integrable measurable_id
    (not_integrable_id_cauchyMeasure 0 one_ne_zero)).2.2

/-- The number of heads in four independent fair tosses has the law `Bin(4, 1/2)` on `ℝ`. -/
private lemma hasLaw_sum_natCast {B : Fin 4 → Ω → ℕ} (hindep : iIndepFun B P)
    (hB : ∀ i, HasLaw (B i) Ber((1 : ℕ), 0, unitInterval.half) P) :
    HasLaw (fun ω ↦ ∑ i, (B i ω : ℝ)) Bin(ℝ, 4, unitInterval.half) P := by
  have h1 : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, 4, unitInterval.half) Bin(4, unitInterval.half) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have h2 : HasLaw (fun ω ↦ ∑ i, B i ω) Bin(4, unitInterval.half) P := by
    simpa only [Fintype.card_fin] using iIndepFun.hasLaw_sum_bernoulli hindep hB
  simpa only [Function.comp_def, Nat.cast_sum] using h1.comp h2

/-- If `-X` is the number of heads in four fair coin tosses, then no number `c ≤ 0` bounds the
distance from the law of `X + 2` to the standard normal law. -/
private lemma not_wassersteinEDist_le_of_nonpos {X : Ω → ℝ}
    (hX : HasLaw (fun ω ↦ -X ω) Bin(ℝ, 4, unitInterval.half) P) {c : ℝ} (hc : c ≤ 0) :
    ¬ wassersteinEDist 1 (P.map fun ω ↦ (X ω - -2) / 1) (gaussianReal 0 1) ≤ ENNReal.ofReal c := by
  have hlaw : P.map (fun ω ↦ (X ω - -2) / 1) = Bin(ℝ, 4, unitInterval.half).map (· - 2) := by
    rw [← coinLaw, ← map_two_sub_binomial, ← hX.map_eq,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX.aemeasurable]
    refine Measure.map_congr (.of_forall fun ω ↦ ?_)
    simp only [Function.comp_apply]
    ring
  intro h
  rw [hlaw, ENNReal.ofReal_of_nonpos hc, nonpos_iff_eq_zero] at h
  have h' := abs_toReal_wassersteinEDist_binomial_four_half_sub_lt
  rw [h] at h'
  norm_num at h'

/-- A real function and its negative generate the same σ-algebra. -/
private lemma comap_fun_neg {α : Type*} (f : α → ℝ) :
    MeasurableSpace.comap (fun x ↦ -f x) inferInstance = MeasurableSpace.comap f inferInstance := by
  rw [show (fun x ↦ -f x) = Neg.neg ∘ f from rfl, ← MeasurableSpace.comap_comp]
  exact congrArg _ (MeasurableEquiv.neg ℝ).measurableEmbedding.comap_eq

/-- **The sign condition is needed for size-bias couplings with a signed mean.** Let `S` be the
number of heads in four fair coin tosses, let `I` be a uniform index independent of the tosses, and
let `X = -S` and `Xˢ = -(S - B_I + 1)`. The pair satisfies the size-bias identity with mean
`μ = -2`, and `Var X = s² = 1`. The right side
`μ s⁻² √(2/π) √(Var E[Xˢ - X | X]) + μ s⁻³ E(Xˢ - X)²` of the bound for `X ≥ 0` is then negative,
so it does not bound the distance from the law of `(X - μ) / s` to the standard normal law. -/
theorem not_wassersteinEDist_le_neg_sizeBias {B : Fin 4 → Ω → ℕ} (hindep : iIndepFun B P)
    (hBm : ∀ i, Measurable (B i)) (hB : ∀ i, HasLaw (B i) Ber((1 : ℕ), 0, unitInterval.half) P) :
    let Q := P.prod (uniformOn (Set.univ : Set (Fin 4)))
    let X : Ω × Fin 4 → ℝ := fun z ↦ -∑ i, (B i z.1 : ℝ)
    let Xs : Ω × Fin 4 → ℝ := fun z ↦ -(∑ i, (B i z.1 : ℝ) - B z.2 z.1 + 1)
    let rhs : ℝ := Q[X] / 1 ^ 2 * √(2 / π) *
        √(Var[Q[fun z ↦ Xs z - X z | MeasurableSpace.comap X inferInstance]; Q]) +
      Q[X] / 1 ^ 3 * ∫ z, (Xs z - X z) ^ 2 ∂Q
    Q[X] = -2 ∧ Var[X; Q] = 1 ^ 2 ∧
      (∀ f : ℝ → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
        ∫ z, X z * f (X z) ∂Q = Q[X] * ∫ z, f (Xs z) ∂Q) ∧
      rhs = -(√(2 / π) / 2 + 1) ∧
      ¬ wassersteinEDist 1 (Q.map fun z ↦ (X z - Q[X]) / 1) (gaussianReal 0 1) ≤
        ENNReal.ofReal rhs := by
  intro Q X Xs rhs
  have := hindep.isProbabilityMeasure
  -- the real-valued indicators of the heads, and their sum `S`
  have hindep' : iIndepFun (fun i ω ↦ (B i ω : ℝ)) P :=
    hindep.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) fun _ ↦ .of_discrete
  have hB' (i : Fin 4) : HasLaw (fun ω ↦ (B i ω : ℝ)) Ber(1, 0, unitInterval.half) P :=
    (hasLaw_natCast_bernoulliMeasure _).comp (hB i)
  have hBm' (i : Fin 4) : Measurable fun ω ↦ (B i ω : ℝ) := measurable_from_nat.comp (hBm i)
  have hS : HasLaw (fun z : Ω × Fin 4 ↦ ∑ i, (B i z.1 : ℝ)) Bin(ℝ, 4, unitInterval.half) Q :=
    (hasLaw_sum_natCast hindep hB).comp measurePreserving_fst.hasLaw
  have hsum : ∫ z, ∑ i, (B i z.1 : ℝ) ∂Q = 2 := by
    rw [integral_of_hasLaw_binomial hS]
    norm_num
  have hmean : Q[X] = -2 := by rw [integral_neg, hsum]
  have hvar : Var[X; Q] = 1 ^ 2 := by
    rw [variance_fun_neg, variance_of_hasLaw_binomial hS]
    norm_num
  have hdiff : (fun z ↦ Xs z - X z) = -fun z ↦ 1 - (B z.2 z.1 : ℝ) := by
    ext z
    simp only [Xs, X, Pi.neg_apply]
    ring
  have hV : Var[Q[fun z ↦ Xs z - X z | MeasurableSpace.comap X inferInstance]; Q] =
      (1 / 4) ^ 2 := by
    rw [hdiff, comap_fun_neg, variance_congr (condExp_neg _ _), variance_neg,
      hindep'.variance_condExp_one_sub_eval_uniformOn_univ hBm' hB']
    norm_num
  have hM : ∫ z, (Xs z - X z) ^ 2 ∂Q = 1 / 2 := by
    simp only [congrFun hdiff, Pi.neg_apply, neg_sq]
    rw [integral_one_sub_eval_sq_prod_uniformOn_univ hB']
    norm_num
  have hrhs : rhs = -(√(2 / π) / 2 + 1) := by
    simp only [rhs, hmean, hV, hM]
    rw [Real.sqrt_sq (by norm_num)]
    ring
  refine ⟨hmean, hvar, fun f hf ⟨C, hC⟩ ↦ ?_, hrhs, ?_⟩
  · have h := hindep'.integral_sum_mul_comp_sum_prod_uniformOn_univ hB'
      (f := fun x ↦ f (-x)) (by fun_prop) fun x ↦ hC (-x)
    rw [hmean]
    rw [hsum] at h
    simp only [X, Xs, neg_mul, integral_neg]
    rw [h]
  · rw [hmean, hrhs]
    exact not_wassersteinEDist_le_of_nonpos (by simpa only [X, neg_neg] using hS)
      (by linarith [Real.sqrt_nonneg (2 / π)])

end TauCeti.Examples.SteinCouplingBounds

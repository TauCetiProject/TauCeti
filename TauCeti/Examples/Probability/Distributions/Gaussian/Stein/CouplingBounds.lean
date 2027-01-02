/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.DecimalBounds
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Real
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Binomial.Complement
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Gaussian.DecimalBounds
import TauCeti.Probability.Distributions.Gaussian.IntegratedCdf
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Exact distances for the bounds from exchangeable pairs and size-bias couplings

Two bounds on the `1`-Wasserstein distance `W₁` to the standard normal law are compared with exact
distances. They are `TauCeti.Probability.wassersteinEDist_le_of_steinPair`, for an exchangeable pair
`(W, W′)` with `E[W′ | W] = (1 - a) W`, and `TauCeti.Probability.wassersteinEDist_le_of_sizeBias`,
for a variable `X` coupled with a variable `Xˢ` that has its size-biased law. A counterexample shows
that the first bound needs the integrability of `W`.

* **One random sign.** The distance is `0.5354`. The bound from the pair that replaces the sign by
  an independent copy is `4/3`.
* **Four fair coins.** The distance from the law of the number of heads minus `2` is `0.2571`. The
  coupling that forces one uniformly chosen coin to show heads gives the bound
  `√(2/π) / 2 + 1 = 1.3989…`, the case `n = 4`, `p = 1/2` of
  `TauCeti.Probability.wassersteinEDist_map_sum_bernoulli_const_le_sqrt_add`.
* **Integrability of `W`.** For `W′ = W` without a first moment, `E[W′ | W] = (1 - a) W` holds with
  `a = 1`, since the conditional expectation of a non-integrable function is `0` by convention. The
  bound would be `√(2/π)`, but the distance is infinite.

The distances are areas between distribution functions, written in terms of the distribution
function `Φ` and the density `φ` of the standard normal law. Each decimal value `v` is checked as
`|x - v| < 5 · 10⁻⁵`.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210-293, Theorem 3.7
  (exchangeable pairs), Theorem 3.13 (size-bias couplings) and Corollary 3.15 (sums of independent
  indicators).
-/

open Finset MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped NNReal

public section

namespace TauCeti.Examples.SteinCouplingBounds

/-! ### Decimal bounds -/

/-- `Φ(-1.53413) < 1/16 < Φ(-1.534115)`. -/
private theorem cdf_lt_one_sixteenth_lt_cdf :
    cdf (gaussianReal 0 1) (-1.53413) < 1 / 16 ∧
      1 / 16 < cdf (gaussianReal 0 1) (-1.534115) := by
  have hlo := le_cdf_gaussianReal_of_le_sum_range (r := 1.53413) (c := 0.937501) 8 (by norm_num)
    (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hhi := cdf_gaussianReal_le_of_sum_range_le (r := 1.534115) (c := 0.9374995) 8 (by norm_num)
    (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  rw [cdf_gaussianReal_zero_one_neg, cdf_gaussianReal_zero_one_neg]
  constructor <;> linarith

/-- `Φ(-0.48879) < 5/16 < Φ(-0.48877)`. -/
private theorem cdf_lt_five_sixteenths_lt_cdf :
    cdf (gaussianReal 0 1) (-0.48879) < 5 / 16 ∧
      5 / 16 < cdf (gaussianReal 0 1) (-0.48877) := by
  have hlo := le_cdf_gaussianReal_of_le_sum_range (r := 0.48879) (c := 0.687504) 5 (by norm_num)
    (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hhi := cdf_gaussianReal_le_of_sum_range_le (r := 0.48877) (c := 0.687498) 5 (by norm_num)
    (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  rw [cdf_gaussianReal_zero_one_neg, cdf_gaussianReal_zero_one_neg]
  constructor <;> linarith

/-- The point where `Φ` is `1/16` is between `-1.53413` and `-1.534115`. -/
private theorem mem_Icc_of_cdf_eq_one_sixteenth {q : ℝ}
    (hq : cdf (gaussianReal 0 1) q = 1 / 16) : q ∈ Set.Icc (-1.53413) (-1.534115) := by
  have hmono := strictMono_cdf_gaussianReal 0 one_ne_zero
  obtain ⟨h1, h2⟩ := cdf_lt_one_sixteenth_lt_cdf
  rw [← hq] at h1 h2
  exact ⟨(hmono.lt_iff_lt.1 h1).le, (hmono.lt_iff_lt.1 h2).le⟩

/-- The point where `Φ` is `5/16` is between `-0.48879` and `-0.48877`. -/
private theorem mem_Icc_of_cdf_eq_five_sixteenths {r : ℝ}
    (hr : cdf (gaussianReal 0 1) r = 5 / 16) : r ∈ Set.Icc (-0.48879) (-0.48877) := by
  have hmono := strictMono_cdf_gaussianReal 0 one_ne_zero
  obtain ⟨h1, h2⟩ := cdf_lt_five_sixteenths_lt_cdf
  rw [← hr] at h1 h2
  exact ⟨(hmono.lt_iff_lt.1 h1).le, (hmono.lt_iff_lt.1 h2).le⟩

/-- `0.122980 < φ(-1.53413)` and `φ(-1.534115) < 0.122986`. -/
private theorem gaussianPDFReal_bounds :
    0.122980 < gaussianPDFReal 0 1 (-1.53413) ∧
      gaussianPDFReal 0 1 (-1.534115) < 0.122986 := by
  have h1 := inv_sqrt_two_mul_pi_gt_d8
  have h2 := inv_sqrt_two_mul_pi_lt_d8
  have e1 := Real.exp_bound (x := -((-1.53413) ^ 2 / 4)) (by norm_num) (n := 8) (by norm_num)
  have e2 := Real.exp_bound (x := -((-1.534115) ^ 2 / 4)) (by norm_num) (n := 8) (by norm_num)
  -- `Real.exp_bound` needs an argument of modulus at most `1`, so halve the exponent
  have hsq (x : ℝ) : rexp (-(x ^ 2 / 2)) = rexp (-(x ^ 2 / 4)) ^ 2 := by
    rw [← exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one, hsq, hsq]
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

/-- On `[-1.53413, -1.534115]`, which contains the point where `Φ` is `1/16`, the density is
`0.12298…`. -/
private theorem gaussianPDFReal_mem_Ioo_of_mem_Icc_one_sixteenth {q : ℝ}
    (hq : q ∈ Set.Icc (-1.53413) (-1.534115)) :
    gaussianPDFReal 0 1 q ∈ Set.Ioo 0.122980 0.122986 := by
  obtain ⟨h1, h2⟩ := hq
  exact ⟨gaussianPDFReal_bounds.1.trans_le (gaussianPDFReal_le_of_sq_le (by nlinarith)),
    (gaussianPDFReal_le_of_sq_le (by nlinarith)).trans_lt gaussianPDFReal_bounds.2⟩

/-- On `[-0.48879, -0.48877]`, which contains the point where `Φ` is `5/16`, the density is
`0.35402…`. -/
private theorem gaussianPDFReal_mem_Ioo_of_mem_Icc_five_sixteenths {q : ℝ}
    (hq : q ∈ Set.Icc (-0.48879) (-0.48877)) :
    gaussianPDFReal 0 1 q ∈ Set.Ioo 0.354020 0.354026 := by
  obtain ⟨h1, h2⟩ := hq
  have b1 := (gaussianPDFReal_zero_one_bounds (x := -0.48879) (by norm_num)).1
  have b2 := (gaussianPDFReal_zero_one_bounds (x := -0.48877) (by norm_num)).2
  norm_num [sum_range_succ, Nat.factorial] at b1 b2
  have c1 : gaussianPDFReal 0 1 (-0.48879) ≤ gaussianPDFReal 0 1 q :=
    gaussianPDFReal_le_of_sq_le (by nlinarith)
  have c2 : gaussianPDFReal 0 1 q ≤ gaussianPDFReal 0 1 (-0.48877) :=
    gaussianPDFReal_le_of_sq_le (by nlinarith)
  norm_num at c1 c2 ⊢
  constructor <;> linarith

/-! ### Exact distances -/

/-- **One random sign.** The `1`-Wasserstein distance from the law of a random sign to the standard
normal law is `0.5354`, to four decimal places. The exchangeable pair that replaces the sign by an
independent copy gives the bound `4/3`. -/
theorem abs_toReal_wassersteinEDist_rademacherMeasure_sub_lt :
    |(wassersteinEDist 1 rademacherMeasure (gaussianReal 0 1)).toReal - 0.5354| < 5e-5 := by
  obtain ⟨h1, h1'⟩ := cdf_gaussianReal_zero_one_one_mem_Ioo
  obtain ⟨h2, h2'⟩ := gaussianPDFReal_zero_one_one_mem_Ioo
  obtain ⟨h3, h3'⟩ := gaussianPDFReal_zero_one_zero_mem_Ioo
  rw [wassersteinEDist_rademacherMeasure_gaussianReal_eq_cdf, NNReal.coe_one,
    ENNReal.toReal_ofReal (by linarith), abs_sub_lt_iff]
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

/-- The distance from the centred number of heads in four fair tosses to the standard normal law,
in terms of the points `q` and `r` where `Φ` takes the values `1/16` and `5/16`. -/
private theorem wassersteinEDist_coinLaw {q r : ℝ} (hq : cdf (gaussianReal 0 1) q = 1 / 16)
    (hr : cdf (gaussianReal 0 1) r = 5 / 16) :
    wassersteinEDist 1 coinLaw (gaussianReal 0 1) =
      ENNReal.ofReal (4 * (gaussianPDFReal 0 1 2 - 2 * (1 - cdf (gaussianReal 0 1) 2)) +
        4 * (gaussianPDFReal 0 1 1 - (1 - cdf (gaussianReal 0 1) 1)) + 2 * gaussianPDFReal 0 1 0 +
          1 - 4 * gaussianPDFReal 0 1 q - 4 * gaussianPDFReal 0 1 r) := by
  obtain ⟨hq₁, hq₂⟩ := mem_Icc_of_cdf_eq_one_sixteenth hq
  obtain ⟨hr₁, hr₂⟩ := mem_Icc_of_cdf_eq_five_sixteenths hr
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
    ((integrableOn_Iic_cdf_gaussianReal 0 1 (-2)).mono_set Set.Iio_subset_Iic_self).neg.congr_fun
      (fun x hx ↦ by simp [h0 x hx]) measurableSet_Iio
  have v0 : ∫ x in Set.Iio (-2), ‖cdf coinLaw x - cdf (gaussianReal 0 1) x‖ =
      (-2 - 0) * cdf (gaussianReal 0 1) (-2) + (1 : ℝ≥0) * gaussianPDFReal 0 1 (-2) := by
    rw [← integral_Iic_cdf_gaussianReal, integral_Iic_eq_integral_Iio]
    refine setIntegral_congr_fun measurableSet_Iio fun x hx ↦ ?_
    simp [h0 x hx, abs_of_nonneg (cdf_nonneg (gaussianReal 0 1) x)]
  have hi : IntegrableOn (fun x ↦ cdf coinLaw x - cdf (gaussianReal 0 1) x) (Set.Iio 0) := by
    rw [← Set.Iio_union_Ico_eq_Iio (show (-2 : ℝ) ≤ 0 by norm_num)]
    exact i0.union (((monotone_cdf _).locallyIntegrable.sub (monotone_cdf _).locallyIntegrable)
      |>.integrableOn_isCompact isCompact_Icc |>.mono_set Set.Ico_subset_Icc_self)
  -- split the half-line at `-1` and at `-2`
  have s1 := intervalIntegral.integral_Iio_sub_Iio hi.norm (show (-1 : ℝ) ≤ 0 by norm_num)
  have s2 := intervalIntegral.integral_Iio_sub_Iio
    (hi.mono_set (Set.Iio_subset_Iio (by norm_num))).norm (show (-2 : ℝ) ≤ -1 by norm_num)
  simp only [Real.norm_eq_abs] at v0 s1 s2
  rw [setIntegral_Ico_abs_sub_cdf_gaussianReal (by linarith) (by linarith) (.of_forall h2), hr]
    at s1
  rw [setIntegral_Ico_abs_sub_cdf_gaussianReal (by linarith) (by linarith) (.of_forall h1), hq, v0]
    at s2
  rw [wassersteinEDist_one_eq_two_mul_setLIntegral_Iic_enorm_cdf_sub_of_isNegInvariant,
    ← restrict_Iio_eq_restrict_Iic, ← ofReal_integral_norm_eq_lintegral_eNorm hi,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  simp only [Real.norm_eq_abs]
  congr 1
  simp only [cdf_gaussianReal_zero_one_neg, gaussianPDFReal_zero_neg, NNReal.coe_one] at s1 s2 ⊢
  linarith

/-- **Four fair coins.** The `1`-Wasserstein distance from the law of the centred number of heads in
four fair coin tosses, which has variance `1`, to the standard normal law is `0.2571`, to four
decimal places. The size-bias coupling that forces one uniformly chosen coin to show heads gives the
bound `√(2/π) / 2 + 1 = 1.3989…`, by
`TauCeti.Probability.wassersteinEDist_map_sum_bernoulli_const_le_sqrt_add`. -/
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
  obtain ⟨h5, h5'⟩ := gaussianPDFReal_zero_one_zero_mem_Ioo
  obtain ⟨h6, h6'⟩ := gaussianPDFReal_mem_Ioo_of_mem_Icc_one_sixteenth hq
  obtain ⟨h7, h7'⟩ := gaussianPDFReal_mem_Ioo_of_mem_Icc_five_sixteenths hr
  rw [← coinLaw, wassersteinEDist_coinLaw hΦq hΦr, ENNReal.toReal_ofReal (by linarith),
    abs_sub_lt_iff]
  constructor <;> linarith

/-! ### Integrability in the bound from exchangeable pairs -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Integrability is needed for exchangeable pairs.** For a variable `W` without a first moment
and `W′ = W`, the pair is exchangeable and the condition `E[W′ | W] = (1 - a) W` holds with `a = 1`,
because the conditional expectation of a non-integrable function is `0` by convention. The right
side of the bound for exchangeable pairs is then `√(2/π)`, while the distance is infinite. -/
theorem condExp_eq_and_wassersteinEDist_eq_top_of_not_integrable [IsProbabilityMeasure P]
    {W : Ω → ℝ} (hW : AEMeasurable W P) (hint : ¬ Integrable W P) :
    P[W | MeasurableSpace.comap W inferInstance] =ᵐ[P] (fun ω ↦ (1 - 1) * W ω) ∧
      √(2 / π) * ∫ ω, |1 - P[fun ω ↦ (W ω - W ω) ^ 2 | MeasurableSpace.comap W inferInstance] ω /
          (2 * 1)| ∂P + (∫ ω, |W ω - W ω| ^ 3 ∂P) / (3 * 1) = √(2 / π) ∧
      wassersteinEDist 1 (P.map W) (gaussianReal 0 1) = ⊤ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [condExp_of_not_integrable hint]
    exact .of_forall fun ω ↦ by simp
  · simp [← Pi.zero_def]
  · by_contra h
    exact hint (memLp_one_iff_integrable.1 ((wassersteinEDist_map_ne_top_iff_memLp hW
      (hasFiniteMoment_gaussianReal ENNReal.one_ne_top 0 1)).1 h))

/-- The standard Cauchy law has no first moment, so it satisfies the hypotheses of
`condExp_eq_and_wassersteinEDist_eq_top_of_not_integrable`. -/
example : wassersteinEDist 1 ((cauchyMeasure 0 1).map id) (gaussianReal 0 1) = ⊤ :=
  (condExp_eq_and_wassersteinEDist_eq_top_of_not_integrable aemeasurable_id
    (not_integrable_id_cauchyMeasure 0 one_ne_zero)).2.2

end TauCeti.Examples.SteinCouplingBounds

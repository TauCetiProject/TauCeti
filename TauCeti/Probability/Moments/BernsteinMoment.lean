/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Probability.Moments.SubGamma
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Probability.Moments.Basic

/-!
# Bernstein's inequality under moment conditions

Let `X₁, …, Xₙ` be independent real random variables satisfying `∑ᵢ E Xᵢ² ≤ v` and
`∑ᵢ E (Xᵢ)₊^q ≤ q! * v * c ^ (q - 2) / 2` for every integer `q ≥ 3`. Then the centred sum
`∑ᵢ (Xᵢ - E Xᵢ)` is sub-gamma with variance factor `v` and scale parameter `c`.

## Main results

* `TauCeti.hasSubgammaMGF_sum_sub_of_moment_le`: Bernstein's inequality under moment conditions,
  complementing the bounded-above form in `TauCeti.Probability.Moments.Bernstein`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press (2013), §2.8, Theorem 2.10.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Nat ENNReal NNReal

namespace TauCeti

section BernsteinMoment

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem exp_sub_sub_one_le_half_sq_add_tsum (u : ℝ) :
    Real.exp u - u - 1 ≤ u ^ 2 / 2 + ∑' k : ℕ, (max u 0) ^ (k + 3) / ((k + 3)! : ℝ) := by
  have hexp : HasSum (fun n : ℕ ↦ (max u 0) ^ n / (n ! : ℝ)) (Real.exp (max u 0)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (max u 0)
  have hs3 : HasSum (fun k : ℕ ↦ (max u 0) ^ (k + 3) / ((k + 3)! : ℝ))
      (Real.exp (max u 0) - 1 - max u 0 - (max u 0) ^ 2 / 2) := by
    simpa [Finset.sum_range_succ, Nat.factorial_succ, sub_sub] using
      (hasSum_nat_add_iff' 3).2 hexp
  rw [hs3.tsum_eq]
  rcases le_or_gt u 0 with hu | hu
  · rw [max_eq_right hu]
    have h0 : Real.exp 0 - 1 - 0 - (0 : ℝ) ^ 2 / 2 = 0 := by norm_num
    rw [h0]
    linarith [Real.exp_le_one_add_add_sq_div_two_of_nonpos hu]
  · simp only [max_eq_left hu.le]
    linarith

private theorem ofReal_exp_sub_sub_one_le (x : ℝ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (Real.exp (t * x) - t * x - 1) ≤
      ENNReal.ofReal (t ^ 2 / 2) * ENNReal.ofReal (x ^ 2) +
        ∑' k : ℕ, ENNReal.ofReal (t ^ (k + 3) / ((k + 3)! : ℝ)) *
          ENNReal.ofReal (max x 0 ^ (k + 3)) := by
  have hmax : max (t * x) 0 = t * max x 0 := by
    simpa [zero_mul] using (mul_max_of_nonneg x 0 ht.le).symm
  have hexp : HasSum (fun n : ℕ ↦ (max (t * x) 0) ^ n / (n ! : ℝ))
      (Real.exp (max (t * x) 0)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hs' : Summable (fun k : ℕ ↦ (t ^ (k + 3) / ((k + 3)! : ℝ)) * max x 0 ^ (k + 3)) := by
    refine ((hasSum_nat_add_iff' 3).2 hexp).summable.congr fun k ↦ ?_
    rw [hmax, mul_pow]
    ring
  have h1 : Real.exp (t * x) - t * x - 1 ≤
      (t ^ 2 / 2) * x ^ 2 + ∑' k : ℕ, (t ^ (k + 3) / ((k + 3)! : ℝ)) * max x 0 ^ (k + 3) := by
    refine (exp_sub_sub_one_le_half_sq_add_tsum (t * x)).trans_eq ?_
    congr 1
    · ring
    · refine tsum_congr fun k ↦ ?_
      rw [hmax, mul_pow]
      ring
  have htsum :
      ENNReal.ofReal (∑' k : ℕ, (t ^ (k + 3) / ((k + 3)! : ℝ)) * max x 0 ^ (k + 3)) =
        ∑' k : ℕ, ENNReal.ofReal (t ^ (k + 3) / ((k + 3)! : ℝ)) *
          ENNReal.ofReal (max x 0 ^ (k + 3)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hs']
    exact tsum_congr fun k ↦ ENNReal.ofReal_mul (by positivity)
  refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
  rw [ENNReal.ofReal_add (by positivity) (tsum_nonneg fun k ↦ by positivity),
    ENNReal.ofReal_mul (by positivity), htsum]

private theorem lintegral_exp_sub_sub_one_le {X : Ω → ℝ} (hX : AEMeasurable X μ) {t : ℝ}
    (ht : 0 < t) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω) - t * X ω - 1) ∂μ ≤
      ENNReal.ofReal (t ^ 2 / 2) * ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂μ +
        ∑' k : ℕ, ENNReal.ofReal (t ^ (k + 3) / ((k + 3)! : ℝ)) *
          ∫⁻ ω, ENNReal.ofReal (max (X ω) 0 ^ (k + 3)) ∂μ := by
  have hmeas_sq : AEMeasurable (fun ω ↦ ENNReal.ofReal (X ω ^ 2)) μ :=
    (hX.pow_const 2).ennreal_ofReal
  have hmeas_max : AEMeasurable (fun ω ↦ max (X ω) 0) μ :=
    ((continuous_id : Continuous fun x : ℝ ↦ x).max continuous_const).measurable.comp_aemeasurable
      hX
  have hmeas_pos (k : ℕ) :
      AEMeasurable (fun ω ↦ ENNReal.ofReal (t ^ (k + 3) / ((k + 3)! : ℝ)) *
        ENNReal.ofReal (max (X ω) 0 ^ (k + 3))) μ :=
    ((hmeas_max.pow_const (k + 3)).ennreal_ofReal).const_mul _
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω) - t * X ω - 1) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (t ^ 2 / 2) * ENNReal.ofReal (X ω ^ 2) +
          ∑' k : ℕ, ENNReal.ofReal (t ^ (k + 3) / ((k + 3)! : ℝ)) *
            ENNReal.ofReal (max (X ω) 0 ^ (k + 3)) ∂μ :=
          lintegral_mono fun ω ↦ ofReal_exp_sub_sub_one_le (X ω) ht
    _ = ENNReal.ofReal (t ^ 2 / 2) * ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂μ +
          ∑' k : ℕ, ENNReal.ofReal (t ^ (k + 3) / ((k + 3)! : ℝ)) *
            ∫⁻ ω, ENNReal.ofReal (max (X ω) 0 ^ (k + 3)) ∂μ := by
        rw [lintegral_add_left' (hmeas_sq.const_mul _), lintegral_const_mul'' _ hmeas_sq,
          lintegral_tsum hmeas_pos]
        congr 1
        exact tsum_congr fun k ↦
          lintegral_const_mul'' _ (hmeas_max.pow_const (k + 3)).ennreal_ofReal

private theorem tsum_factorial_bound_eq {v c : ℝ≥0} {t : ℝ} (ht : 0 < t) (hct : (c : ℝ) * t < 1) :
    ENNReal.ofReal (t ^ 2 / 2) * v +
      ∑' k : ℕ, ENNReal.ofReal (t ^ (k + 3) / ((k + 3)! : ℝ)) *
        (((k + 3).factorial : ℝ≥0) * v * c ^ (k + 1) / 2 : ℝ≥0) =
      ENNReal.ofReal (v * t ^ 2 / (2 * (1 - c * t))) := by
  have hfirst : ENNReal.ofReal (t ^ 2 / 2) * (v : ℝ≥0∞) = ENNReal.ofReal ((v : ℝ) * t ^ 2 / 2) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have htail :
      (∑' k : ℕ, ENNReal.ofReal (t ^ (k + 3) / ((k + 3)! : ℝ)) *
        (((k + 3).factorial : ℝ≥0) * v * c ^ (k + 1) / 2 : ℝ≥0)) =
      ∑' k : ℕ, ENNReal.ofReal (((v : ℝ) * t ^ 2 / 2) * ((c : ℝ) * t) ^ (k + 1)) := by
    refine tsum_congr fun k ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    have hfac : ((k + 3)! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    field_simp
    ring
  have hg := (hasSum_geometric_of_lt_one (by positivity) hct).mul_left ((v : ℝ) * t ^ 2 / 2)
  have hg1 := (hasSum_nat_add_iff' 1).2 hg
  have hinv : 1 ≤ (1 - (c : ℝ) * t)⁻¹ :=
    (one_le_inv₀ (sub_pos.2 hct)).2 (by linarith [show 0 ≤ (c : ℝ) * t by positivity])
  have hsub : 0 ≤ (v : ℝ) * t ^ 2 / 2 * (1 - (c : ℝ) * t)⁻¹ - (v : ℝ) * t ^ 2 / 2 :=
    sub_nonneg.2
      (by simpa using mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ (v : ℝ) * t ^ 2 / 2))
  rw [hfirst, htail, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hg1.summable,
    hg1.tsum_eq, Finset.sum_range_one, pow_zero, mul_one, ← ENNReal.ofReal_add (by positivity) hsub]
  congr 1
  field_simp
  ring

private theorem lintegral_exp_sub_sub_one_sum_le {ι : Type*} {X : ι → Ω → ℝ}
    {s : Finset ι} {v c : ℝ≥0} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h2 : ∑ i ∈ s, ∫⁻ ω, ENNReal.ofReal (X i ω ^ 2) ∂μ ≤ v)
    (hq : ∀ q : ℕ, 3 ≤ q →
      ∑ i ∈ s, ∫⁻ ω, ENNReal.ofReal (max (X i ω) 0 ^ q) ∂μ ≤
        ((q.factorial : ℝ≥0) * v * c ^ (q - 2) / 2 : ℝ≥0))
    {t : ℝ} (ht : 0 < t) (hct : (c : ℝ) * t < 1) :
    ∑ i ∈ s, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X i ω) - t * X i ω - 1) ∂μ ≤
      ENNReal.ofReal (v * t ^ 2 / (2 * (1 - c * t))) := by
  calc ∑ i ∈ s, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X i ω) - t * X i ω - 1) ∂μ
      ≤ ∑ i ∈ s, (ENNReal.ofReal (t ^ 2 / 2) * ∫⁻ ω, ENNReal.ofReal (X i ω ^ 2) ∂μ +
          ∑' k : ℕ, ENNReal.ofReal (t ^ (k + 3) / ((k + 3)! : ℝ)) *
            ∫⁻ ω, ENNReal.ofReal (max (X i ω) 0 ^ (k + 3)) ∂μ) :=
          Finset.sum_le_sum fun i hi ↦ lintegral_exp_sub_sub_one_le (hX i hi) ht
    _ = ENNReal.ofReal (t ^ 2 / 2) * ∑ i ∈ s, ∫⁻ ω, ENNReal.ofReal (X i ω ^ 2) ∂μ +
          ∑' k : ℕ, ENNReal.ofReal (t ^ (k + 3) / ((k + 3)! : ℝ)) *
            ∑ i ∈ s, ∫⁻ ω, ENNReal.ofReal (max (X i ω) 0 ^ (k + 3)) ∂μ := by
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]
          · rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
            exact tsum_congr fun k ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal (t ^ 2 / 2) * v +
          ∑' k : ℕ, ENNReal.ofReal (t ^ (k + 3) / ((k + 3)! : ℝ)) *
            (((k + 3).factorial : ℝ≥0) * v * c ^ (k + 1) / 2 : ℝ≥0) := by
          refine add_le_add (mul_le_mul_of_nonneg_left h2 zero_le)
            (tsum_le_tsum fun k ↦ mul_le_mul_of_nonneg_left ?_ zero_le)
          simpa using hq (k + 3) (by omega)
    _ = ENNReal.ofReal (v * t ^ 2 / (2 * (1 - c * t))) := tsum_factorial_bound_eq ht hct

private theorem integrable_of_lintegral_sq_le [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : AEMeasurable Y μ) {v : ℝ≥0} (hsq : ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂μ ≤ v) :
    Integrable Y μ := by
  have hfin : ∫⁻ ω, ‖Y ω ^ 2‖ₑ ∂μ < ⊤ := by
    simpa [Real.eNorm_eq_ofReal (sq_nonneg _)] using hsq.trans_lt ENNReal.coe_lt_top
  have hint_sq : Integrable (fun ω ↦ Y ω ^ 2) μ := ⟨(hY.pow_const 2).aestronglyMeasurable, hfin⟩
  exact ((memLp_two_iff_integrable_sq hY.aestronglyMeasurable).2 hint_sq).integrable one_le_two

private theorem mgf_sub_integral_le_exp_phi [IsProbabilityMeasure μ] {Y : Ω → ℝ} {t : ℝ}
    (hY : Integrable Y μ) (hexp : Integrable (fun ω ↦ Real.exp (t * Y ω)) μ) :
    mgf (fun ω ↦ Y ω - ∫ ω', Y ω' ∂μ) μ t ≤
      Real.exp (∫ ω, (Real.exp (t * Y ω) - t * Y ω - 1) ∂μ) := by
  set m := ∫ ω', Y ω' ∂μ
  set a := ∫ ω, (Real.exp (t * Y ω) - t * Y ω - 1) ∂μ
  have ha : a = mgf Y μ t - t * m - 1 := by
    dsimp only [a]
    rw [integral_sub (f := fun ω ↦ Real.exp (t * Y ω) - t * Y ω) (g := fun _ ↦ (1 : ℝ))
        (hexp.sub (hY.const_mul t)) (integrable_const 1),
      integral_sub (f := fun ω ↦ Real.exp (t * Y ω)) (g := fun ω ↦ t * Y ω)
        hexp (hY.const_mul t),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, mul_one, mgf]
  have hmgf_m : mgf (fun ω ↦ Y ω - m) μ t = Real.exp (-(t * m)) * mgf Y μ t := by
    have hsub : (fun ω ↦ Y ω - m) = fun ω ↦ Y ω + -m := funext fun ω ↦ sub_eq_add_neg _ _
    rw [hsub, mgf_add_const (-m), mul_comm, mul_neg]
  have h1 : mgf Y μ t ≤ Real.exp (t * m + a) := by linarith [Real.add_one_le_exp (t * m + a)]
  rw [hmgf_m]
  calc Real.exp (-(t * m)) * mgf Y μ t
      ≤ Real.exp (-(t * m)) * Real.exp (t * m + a) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = Real.exp a := by rw [← Real.exp_add]; ring_nf

/-- **Bernstein's inequality under moment conditions.** Let `Xᵢ`, `i ∈ s`, be independent and
almost everywhere measurable, with `∑ E Xᵢ² ≤ v` and `∑ E (Xᵢ)₊^q ≤ q! * v * c^(q - 2) / 2`
for every `q ≥ 3`. Then the centred sum `∑ (Xᵢ - E Xᵢ)` is sub-gamma with variance factor `v`
and scale parameter `c`. -/
theorem hasSubgammaMGF_sum_sub_of_moment_le {ι : Type*} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} {v c : ℝ≥0} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h2 : ∑ i ∈ s, ∫⁻ ω, ENNReal.ofReal (X i ω ^ 2) ∂μ ≤ v)
    (hq : ∀ q : ℕ, 3 ≤ q →
      ∑ i ∈ s, ∫⁻ ω, ENNReal.ofReal (max (X i ω) 0 ^ q) ∂μ ≤
        ((q.factorial : ℝ≥0) * v * c ^ (q - 2) / 2 : ℝ≥0)) :
    HasSubgammaMGF (fun ω ↦ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)) v c μ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hXi_int (i : ι) (hi : i ∈ s) : Integrable (X i) μ :=
    integrable_of_lintegral_sq_le (hX i hi) ((Finset.single_le_sum (fun _ _ ↦ zero_le) hi).trans h2)
  intro t ht hct
  rcases ht.eq_or_lt with rfl | htpos
  · simp
  have hlin_sum := lintegral_exp_sub_sub_one_sum_le hX h2 hq htpos hct
  have hphi_int (i : ι) (hi : i ∈ s) :
      Integrable (fun ω ↦ Real.exp (t * X i ω) - t * X i ω - 1) μ := by
    have hle := (Finset.single_le_sum (fun _ _ ↦ zero_le) hi).trans hlin_sum
    refine ⟨(((Real.measurable_exp.comp_aemeasurable ((hX i hi).const_mul t)).sub
      ((hX i hi).const_mul t)).sub_const 1).aestronglyMeasurable, ?_⟩
    have hnn (ω : Ω) : 0 ≤ Real.exp (t * X i ω) - t * X i ω - 1 := by
      linarith [Real.add_one_le_exp (t * X i ω)]
    simpa [hasFiniteIntegral_def, Real.eNorm_eq_ofReal (hnn _)] using
      hle.trans_lt ENNReal.ofReal_lt_top
  have hexp_int (i : ι) (hi : i ∈ s) : Integrable (fun ω ↦ Real.exp (t * X i ω)) μ := by
    have heq : (fun ω ↦ Real.exp (t * X i ω)) =
        fun ω ↦ (Real.exp (t * X i ω) - t * X i ω - 1) + (t * X i ω + 1) := by ext ω; ring
    rw [heq]
    exact (hphi_int i hi).add (((hXi_int i hi).const_mul t).add (integrable_const 1))
  have hcent : iIndepFun (fun i ω ↦ X i ω - ∫ ω', X i ω' ∂μ) μ :=
    h_indep.comp (fun i y ↦ y - ∫ ω', X i ω' ∂μ) fun _ ↦ measurable_id.sub_const _
  have hmeas : ∀ i ∈ s, AEMeasurable (fun ω ↦ X i ω - ∫ ω', X i ω' ∂μ) μ :=
    fun i hi ↦ (hX i hi).sub_const _
  refine ⟨hcent.integrable_exp_mul_sum_of_aemeasurable hmeas fun i hi ↦ by
    simpa [mul_sub, Real.exp_sub] using (hexp_int i hi).div_const _, ?_⟩
  have hcoord (i : ι) (hi : i ∈ s) : mgf (fun ω ↦ X i ω - ∫ ω', X i ω' ∂μ) μ t ≤
      Real.exp (∫ ω, (Real.exp (t * X i ω) - t * X i ω - 1) ∂μ) :=
    mgf_sub_integral_le_exp_phi (hXi_int i hi) (hexp_int i hi)
  refine (hcent.mgf_sum_le_exp_sum hmeas hcoord).trans (Real.exp_le_exp.2 ?_)
  have hofReal : ENNReal.ofReal (∑ i ∈ s, ∫ ω, (Real.exp (t * X i ω) - t * X i ω - 1) ∂μ) =
      ∑ i ∈ s, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X i ω) - t * X i ω - 1) ∂μ := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ integral_nonneg fun ω ↦ by
      change (0 : ℝ) ≤ _; linarith [Real.add_one_le_exp (t * X i ω)]]
    exact Finset.sum_congr rfl fun i hi ↦ ofReal_integral_eq_lintegral_ofReal (hphi_int i hi)
      (.of_forall fun ω ↦ by change (0 : ℝ) ≤ _; linarith [Real.add_one_le_exp (t * X i ω)])
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hofReal.symm ▸ hlin_sum)

end BernsteinMoment

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.SubGaussian.ExponentialMoments
public import TauCeti.Probability.Moments.SubExponential
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Probability.Moments.Basic

/-!
# Concentration of sums of squared sub-Gaussian variables

Independent sub-Gaussian variables with common variance proxy `c` have a centered sum of
squares with a Bernstein tail at scales `c * sqrt (card ι)` and `c`. This is also the
fixed-direction estimate for the Gram matrix of independent sub-Gaussian rows.

The sum `S = ∑ i, X i ^ 2` also has an upper Chernoff bound with the rate function of `c` times
a chi-squared variable with `k = card ι` degrees of freedom:
`P(S ≥ β k c) ≤ exp (-k (β - 1 - log β) / 2)` for `β ≥ 1`: the Chernoff bound of `c χ²ₖ`, with
the exponential moment `E exp (s X ^ 2) ≤ (1 - 2cs) ^ (-1/2)` of a `c`-sub-Gaussian variable in
place of the exact moment generating function of `c χ²₁`.

The lower tail does not follow from an upper bound on the moment generating function, and its
proof needs no sub-Gaussian hypothesis: if `E X i ^ 2 ≥ 1` and `E X i ^ 4 ≤ 3`, then
`e^(-u) ≤ 1 - u + u ^ 2 / 2` for `u ≥ 0` gives `E exp (-h X i ^ 2) ≤ 1 - h + 3 h ^ 2 / 2`, and
the rate `h = ε / 2` gives a lower Johnson-Lindenstrauss bound with the exponent
`g(ε) = ε ^ 2 / 2 - ε ^ 3 / 3`. This bound uses the moment hypotheses, not a chi-squared law.

## Main statements

* `ProbabilityTheory.iIndepFun.measureReal_abs_sum_sq_sub_integral_gt_le`: the Bernstein tail.
* `ProbabilityTheory.iIndepFun.measureReal_mul_card_le_sum_sq_le`: the upper Chernoff bound with
  the chi-squared rate function, for `c`-sub-Gaussian `X i`:
  `P(S ≥ β k c) ≤ exp (-k (β - 1 - log β) / 2)`.
* `ProbabilityTheory.iIndepFun.measureReal_one_add_mul_card_le_sum_sq_le`: for `ε ≥ 0`,
  `P(S ≥ (1 + ε) k c) ≤ exp (-k g(ε) / 2)`.
* `ProbabilityTheory.iIndepFun.measureReal_sum_sq_lt_one_sub_mul_card_le`: the lower
  Johnson-Lindenstrauss bound, for `ε ≥ 0` and `X i` with `E X i ^ 2 ≥ 1` and `E X i ^ 4 ≤ 3`:
  `P(S < (1 - ε) k) ≤ exp (-k g(ε) / 2)`.
* `ProbabilityTheory.iIndepFun.measureReal_lt_abs_inv_card_mul_sum_sq_sub_one_le`: the two-sided
  Johnson-Lindenstrauss bound
  `P(|S / k - 1| > ε) ≤ 2 exp (-k g(ε) / 2)` for `1`-sub-Gaussian `X i` with
  `E X i ^ 2 = 1`, which implies `E X i ^ 4 ≤ 3`.

## References

* R. Vershynin, *High-Dimensional Probability* (2018), §§2.8 and 4.6.
* Dimitris Achlioptas, *Database-friendly random projections* (2001).
-/

public section

open MeasureTheory Real
open scoped ENNReal NNReal

/-- For `ε ≥ 0`,
`ε (1 - ε) / 2 + log (1 - ε / 2 + 3 ε ^ 2 / 8) ≤ -(ε ^ 2 / 2 - ε ^ 3 / 3) / 2`: the exponent of
the lower tail bound at the rate `ε / 2`. -/
private theorem lower_tail_exponent_le {ε : ℝ} (hε0 : 0 ≤ ε) :
    ε / 2 * (1 - ε) + log (1 - ε / 2 + 3 * ε ^ 2 / 8) ≤ -(ε ^ 2 / 2 - ε ^ 3 / 3) / 2 := by
  rcases le_or_gt ε 1 with hε1 | hε1
  · -- `1 - ε / 2 + 3 ε ^ 2 / 8 = 1 - x` with `0 ≤ x < 1`, and
    -- `log (1 - x) ≤ -x - x ^ 2 / 2 - x ^ 3 / 3`.
    set x := ε / 2 - 3 * ε ^ 2 / 8 with hx
    have hx0 : 0 ≤ x := by nlinarith
    have hx1 : x < 1 := by nlinarith
    have hlog := Real.neg_log_one_sub_sub_sum_Icc_nonneg hx0 hx1 3
    norm_num [Finset.sum_Icc_succ_top] at hlog
    have hq : 1 - ε / 2 + 3 * ε ^ 2 / 8 = 1 - x := by rw [hx]; ring
    rw [hq]
    -- The remaining polynomial inequality is `ε ^ 3 p(ε) ≤ 0` with `p` negative on `[0, 1]`.
    have hp : -1 / 48 + 3 * ε / 128 - 9 * ε ^ 2 / 128 + 9 * ε ^ 3 / 512 ≤ 0 := by
      nlinarith [sq_nonneg (ε - 2 / 9), pow_le_pow_of_le_one hε0 hε1 (by norm_num : 2 ≤ 3)]
    have hpoly : ε / 2 * (1 - ε) + (-x - x ^ 2 / 2 - x ^ 3 / 3) + (ε ^ 2 / 2 - ε ^ 3 / 3) / 2 =
        ε ^ 3 * (-1 / 48 + 3 * ε / 128 - 9 * ε ^ 2 / 128 + 9 * ε ^ 3 / 512) := by
      rw [hx]; ring
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hε0 3) hp]
  · -- For `ε > 1`, `log q ≤ q - 1` bounds the left side by `-ε ^ 2 / 8`.
    have hq : 0 < 1 - ε / 2 + 3 * ε ^ 2 / 8 := by nlinarith
    have := Real.log_le_sub_one_of_pos hq
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) / 8 ≤ ε / 6 by linarith) (sq_nonneg ε)]

namespace ProbabilityTheory.iIndepFun

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  {P : Measure Ω} {X : ι → Ω → ℝ} {c : ℝ≥0}

/-- A centered sum of independent squared sub-Gaussian variables has a quadratic MGF bound
on the interval `c * |θ| ≤ 1 / 8`. -/
theorem mgf_sum_sq_sub_integral_le (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) c P) {θ : ℝ}
    (hθ : (c : ℝ) * |θ| ≤ 1 / 8) :
    Integrable (fun ω ↦ exp (θ * ∑ i, (X i ω ^ 2 - ∫ ω', X i ω' ^ 2 ∂P))) P ∧
      mgf (fun ω ↦ ∑ i, (X i ω ^ 2 - ∫ ω', X i ω' ^ 2 ∂P)) P θ ≤
        exp (384 * (c : ℝ) ^ 2 * Fintype.card ι * θ ^ 2) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Y : ι → Ω → ℝ := fun i ω ↦ X i ω ^ 2 - ∫ ω', X i ω' ^ 2 ∂P
  have hY : iIndepFun Y P := hindep.comp
    (fun i x ↦ x ^ 2 - ∫ ω', X i ω' ^ 2 ∂P) (fun _ ↦ by fun_prop)
  have hYm (i : ι) : AEMeasurable (Y i) P :=
    ((hX i).aemeasurable.pow_const 2).sub_const _
  refine ⟨?_, ?_⟩
  · exact hY.integrable_exp_mul_fun_sum
      (s := Finset.univ) (fun i _ ↦ ((hX i).mgf_sq_sub_integral_le hθ).1)
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_left_comm, mul_assoc] using hY.mgf_sum_le_exp_sum
      (s := Finset.univ) (fun i _ ↦ hYm i) (fun i _ ↦ ((hX i).mgf_sq_sub_integral_le hθ).2)

/-- Bernstein concentration for a centered sum of independent squared sub-Gaussian
variables. Zero proxies and empty sums are allowed, with total real division. -/
theorem measureReal_abs_sum_sq_sub_integral_gt_le (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) c P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |∑ i, (X i ω ^ 2 - ∫ ω', X i ω' ^ 2 ∂P)|} ≤
      2 * exp (-(1 / 1536) *
        min (t ^ 2 / ((c : ℝ) ^ 2 * Fintype.card ι)) (t / c)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hconstant : min (1 / (4 * (384 : ℝ))) (1 / (2 * (8 : ℝ))) = 1 / 1536 := by
    norm_num
  simpa only [hconstant] using
    (TauCeti.measureReal_abs_gt_le_two_mul_exp_min_of_mgf_le
      (Y := fun ω ↦ ∑ i, (X i ω ^ 2 - ∫ ω', X i ω' ^ 2 ∂P))
      (C₁ := 384) (C₂ := 8) (F := (c : ℝ) ^ 2 * Fintype.card ι) (op := (c : ℝ))
      (by norm_num) (by norm_num) (by positivity) c.coe_nonneg
      (by
        intro θ hθ
        obtain ⟨hi, hb⟩ := hindep.mgf_sum_sq_sub_integral_le hX (θ := θ) (by linarith)
        exact ⟨hi, hb.trans_eq (by congr 1; ring)⟩) ht)


/-- **Chernoff bound with the chi-squared rate function for sums of squares of sub-Gaussian
variables.** If the `X i` are
independent and `c`-sub-Gaussian with `c ≠ 0`, then for `β ≥ 1`,
`P(∑ i, X i ^ 2 ≥ β k c) ≤ exp (-k (β - 1 - log β) / 2)`, where `k` is the number of
variables. -/
theorem measureReal_mul_card_le_sum_sq_le (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) c P) (hc : c ≠ 0) {β : ℝ} (hβ : 1 ≤ β) :
    P.real {ω | β * Fintype.card ι * c ≤ ∑ i, X i ω ^ 2} ≤
      exp (-(Fintype.card ι * (β - 1 - log β) / 2)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hc0 : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hc
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  have hβinv : β⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hβ
  set s := (1 - β⁻¹) / (2 * c) with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) (by positivity)
  have h2cs : 1 - 2 * (c : ℝ) * s = β⁻¹ := by rw [hs]; field_simp; ring
  have hcs : (c : ℝ) * s = (1 - β⁻¹) / 2 := by rw [hs]; field_simp
  have h2cs' : 1 - 2 * ((c : ℝ) * s) = β⁻¹ := by rw [← mul_assoc, h2cs]
  have hs1 : 2 * (c : ℝ) * s < 1 := by linarith [inv_pos.2 hβ0]
  have hsq : iIndepFun (fun i ω ↦ X i ω ^ 2) P := hindep.comp (fun _ x ↦ x ^ 2) fun _ ↦ by fun_prop
  -- Each factor of the moment generating function is at most `(1 - 2cs) ^ (-1/2) = √β`.
  have hfactor (i : ι) : mgf (fun ω ↦ X i ω ^ 2) P s ≤ exp (log β / 2) := by
    have h := (hX i).integral_exp_mul_sq_le hs0 hs1
    rw [h2cs, rpow_def_of_pos (inv_pos.2 hβ0), log_inv] at h
    exact h.trans_eq (by ring_nf)
  have hint : Integrable (fun ω ↦ exp (s * ∑ i, X i ω ^ 2)) P :=
    hsq.integrable_exp_mul_fun_sum (s := Finset.univ)
      fun i _ ↦ (hX i).integrable_exp_mul_sq hs1
  refine (measure_ge_le_exp_mul_mgf (X := fun ω ↦ ∑ i, X i ω ^ 2) _ hs0 hint).trans ?_
  refine (mul_le_mul_of_nonneg_left (hsq.mgf_sum_le_exp_sum (s := Finset.univ)
    (fun i _ ↦ (hX i).aemeasurable.pow_const 2) fun i _ ↦ hfactor i) (exp_pos _).le).trans_eq ?_
  -- At the normalized rate `c s = (1 - β⁻¹) / 2` the exponent is `-k (β - 1 - log β) / 2`.
  rw [← exp_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← neg_mul_add_neg_mul_log_one_sub_two_mul_eq hβ0, ← hcs, h2cs', log_inv]
  congr 1
  ring

/-- **Upper tail with the Johnson-Lindenstrauss exponent.** If the `X i` are independent and
`c`-sub-Gaussian with `c ≠ 0`, then for `ε ≥ 0`,
`P(∑ i, X i ^ 2 ≥ (1 + ε) k c) ≤ exp (-k (ε² / 2 - ε³ / 3) / 2)`, where `k` is the number of
variables. -/
theorem measureReal_one_add_mul_card_le_sum_sq_le (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) c P) (hc : c ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | (1 + ε) * Fintype.card ι * c ≤ ∑ i, X i ω ^ 2} ≤
      exp (-Fintype.card ι * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := by
  refine (hindep.measureReal_mul_card_le_sum_sq_le hX hc (by linarith)).trans (exp_le_exp.2 ?_)
  linarith [mul_sq_div_two_sub_pow_three_div_three_le_mul_sub_log
    (Nat.cast_nonneg (Fintype.card ι)) hε]

/-- The exponential moment `E exp (-h X ^ 2)`, for `h ≥ 0`, is at most `1 - h + 3 h ^ 2 / 2` when
`E X ^ 2 ≥ 1` and `E X ^ 4 ≤ 3`. -/
private theorem mgf_sq_neg_le {Y : Ω → ℝ} [IsProbabilityMeasure P] (hY : MemLp Y 4 P)
    (h2 : 1 ≤ ∫ ω, Y ω ^ 2 ∂P) (h4 : ∫ ω, Y ω ^ 4 ∂P ≤ 3) {h : ℝ} (hh : 0 ≤ h) :
    mgf (fun ω ↦ Y ω ^ 2) P (-h) ≤ 1 - h + 3 * h ^ 2 / 2 := by
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) P := (hY.mono_exponent (by norm_num)).integrable_sq
  have hY4 : Integrable (fun ω ↦ Y ω ^ 4) P := by
    simpa only [Real.norm_eq_abs, Even.pow_abs (n := 4) ⟨2, rfl⟩] using
      (by exact_mod_cast hY : MemLp Y (4 : ℕ) P).integrable_norm_pow'
  have hpt (ω : Ω) : exp (-h * Y ω ^ 2) ≤ 1 - h * Y ω ^ 2 + h ^ 2 / 2 * Y ω ^ 4 :=
    (exp_le_one_add_add_sq_div_two_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hh) (sq_nonneg _))).trans_eq (by ring)
  have hint : Integrable (fun ω ↦ 1 - h * Y ω ^ 2 + h ^ 2 / 2 * Y ω ^ 4) P :=
    ((integrable_const 1).sub (hY2.const_mul h)).add (hY4.const_mul _)
  calc mgf (fun ω ↦ Y ω ^ 2) P (-h)
      ≤ ∫ ω, (1 - h * Y ω ^ 2 + h ^ 2 / 2 * Y ω ^ 4) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ (exp_pos _).le) hint (ae_of_all _ hpt)
    _ = 1 - h * ∫ ω, Y ω ^ 2 ∂P + h ^ 2 / 2 * ∫ ω, Y ω ^ 4 ∂P := by
        have hsplit : ∫ ω, (1 - h * Y ω ^ 2 + h ^ 2 / 2 * Y ω ^ 4) ∂P =
            ∫ ω, (1 - h * Y ω ^ 2) ∂P + ∫ ω, h ^ 2 / 2 * Y ω ^ 4 ∂P :=
          integral_add ((integrable_const 1).sub (hY2.const_mul h)) (hY4.const_mul _)
        have hsub : ∫ ω, (1 - h * Y ω ^ 2) ∂P = ∫ _, (1 : ℝ) ∂P - ∫ ω, h * Y ω ^ 2 ∂P :=
          integral_sub (integrable_const 1) (hY2.const_mul h)
        rw [hsplit, hsub, integral_const_mul, integral_const_mul, integral_const,
          probReal_univ, one_smul]
    _ ≤ 1 - h + 3 * h ^ 2 / 2 := by
        nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ h ^ 2 / 2),
          mul_le_mul_of_nonneg_left h2 hh]

/-- **Lower Johnson-Lindenstrauss bound.** If the `X i` are independent, lie in
`L⁴`, and satisfy `E X i ^ 2 ≥ 1` and `E X i ^ 4 ≤ 3`, then for `ε ≥ 0`,
`P(∑ i, X i ^ 2 < (1 - ε) k) ≤ exp (-k (ε² / 2 - ε³ / 3) / 2)`, where `k` is the number of
variables. For `ε ≥ 1` the event is empty. -/
theorem measureReal_sum_sq_lt_one_sub_mul_card_le (hindep : iIndepFun X P)
    (hX : ∀ i, MemLp (X i) 4 P) (h2 : ∀ i, 1 ≤ ∫ ω, X i ω ^ 2 ∂P)
    (h4 : ∀ i, ∫ ω, X i ω ^ 4 ∂P ≤ 3) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ∑ i, X i ω ^ 2 < (1 - ε) * Fintype.card ι} ≤
      exp (-Fintype.card ι * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set k : ℝ := (Fintype.card ι : ℝ) with hkdef
  have hk : 0 ≤ k := Nat.cast_nonneg _
  set h := ε / 2
  have hh : 0 ≤ h := by positivity
  have hsq : iIndepFun (fun i ω ↦ X i ω ^ 2) P := hindep.comp (fun _ x ↦ x ^ 2) fun _ ↦ by fun_prop
  have hmeas (i : ι) : AEMeasurable (fun ω ↦ X i ω ^ 2) P :=
    (hX i).aestronglyMeasurable.aemeasurable.pow_const 2
  have hexp (i : ι) : Integrable (fun ω ↦ exp (-h * X i ω ^ 2)) P := by
    refine Integrable.of_bound ((hmeas i).const_mul _).exp.aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)
    rw [norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hh) (sq_nonneg _)
  have hq : 0 < 1 - h + 3 * h ^ 2 / 2 := by nlinarith
  have hint : Integrable (fun ω ↦ exp (-h * ∑ i, X i ω ^ 2)) P :=
    hsq.integrable_exp_mul_fun_sum (s := Finset.univ) fun i _ ↦ hexp i
  have hchernoff := measure_le_le_exp_mul_mgf (X := fun ω ↦ ∑ i, X i ω ^ 2) ((1 - ε) * k)
    (neg_nonpos.2 hh) hint
  have hmgf := hsq.mgf_sum_le_exp_sum (s := Finset.univ) (t := -h)
    (b := fun _ ↦ log (1 - h + 3 * h ^ 2 / 2)) (fun i _ ↦ hmeas i)
    fun i _ ↦ (mgf_sq_neg_le (hX i) (h2 i) (h4 i) hh).trans_eq (exp_log hq).symm
  refine (measureReal_mono fun ω hω ↦ le_of_lt hω.out).trans <| hchernoff.trans <|
    (mul_le_mul_of_nonneg_left hmgf (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hkdef,
    show 1 - h + 3 * h ^ 2 / 2 = 1 - ε / 2 + 3 * ε ^ 2 / 8 by ring]
  have := mul_le_mul_of_nonneg_left (lower_tail_exponent_le hε) hk
  linear_combination this

/-- **Two-sided Johnson-Lindenstrauss bound for sums of squares of sub-Gaussian variables.** If
the `X i`
are independent and `1`-sub-Gaussian with `E X i ^ 2 = 1`, then for `ε ≥ 0`,
`P(|k⁻¹ ∑ i, X i ^ 2 - 1| > ε) ≤ 2 exp (-k (ε ^ 2 / 2 - ε ^ 3 / 3) / 2)`, where `k` is the number
of variables. -/
theorem measureReal_lt_abs_inv_card_mul_sum_sq_sub_one_le (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) 1 P) (h2 : ∀ i, ∫ ω, X i ω ^ 2 ∂P = 1) {ε : ℝ}
    (hε : 0 ≤ ε) :
    P.real {ω | ε < |(Fintype.card ι : ℝ)⁻¹ * ∑ i, X i ω ^ 2 - 1|} ≤
      2 * exp (-Fintype.card ι * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hk | hk
  · -- For `k = 0` the bound is `2`.
    rw [hk, Nat.cast_zero, neg_zero, zero_mul, zero_div, exp_zero, mul_one]
    exact measureReal_le_one.trans one_le_two
  have hk0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hk
  -- The event lies in the union of the upper and the lower tail.
  have hsub : {ω | ε < |(Fintype.card ι : ℝ)⁻¹ * ∑ i, X i ω ^ 2 - 1|} ⊆
      {ω | (1 + ε) * Fintype.card ι ≤ ∑ i, X i ω ^ 2} ∪
        {ω | ∑ i, X i ω ^ 2 < (1 - ε) * Fintype.card ι} := by
    intro ω hω
    have hkT : (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, X i ω ^ 2) =
        ∑ i, X i ω ^ 2 := by field_simp
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    rcases lt_abs.1 hω with h | h
    · exact Or.inl (by nlinarith [mul_lt_mul_of_pos_left h hk0])
    · exact Or.inr (by nlinarith [mul_lt_mul_of_pos_left h hk0])
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add
        ((measureReal_mono fun ω hω ↦ by simpa using hω).trans
          (hindep.measureReal_one_add_mul_card_le_sum_sq_le hX one_ne_zero hε))
        (hindep.measureReal_sum_sq_lt_one_sub_mul_card_le (fun i ↦ (hX i).memLp 4)
          (fun i ↦ (h2 i).ge)
          (fun i ↦ ((hX i).integral_pow_four_le_three_mul_sq (h2 i).ge).trans_eq (by norm_num)) hε)
    _ = _ := (two_mul _).symm

end ProbabilityTheory.iIndepFun

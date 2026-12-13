/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.SubGaussian.ExponentialMoments
public import TauCeti.Probability.Moments.SubExponential
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.SquaredSum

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

The lower tail needs no sub-Gaussian hypothesis. It is in
`TauCeti.Probability.Moments.SquaredSum`, with the exponent `g(ε) = ε ^ 2 / 2 - ε ^ 3 / 3`.

## Main statements

* `ProbabilityTheory.iIndepFun.measureReal_abs_sum_sq_sub_integral_gt_le`: the Bernstein tail.
* `ProbabilityTheory.iIndepFun.measureReal_mul_card_le_sum_sq_le`: the upper Chernoff bound with
  the chi-squared rate function, for `c`-sub-Gaussian `X i`:
  `P(S ≥ β k c) ≤ exp (-k (β - 1 - log β) / 2)`.
* `ProbabilityTheory.iIndepFun.measureReal_one_add_mul_card_le_sum_sq_le`: for `ε ≥ 0`,
  `P(S ≥ (1 + ε) k c) ≤ exp (-k g(ε) / 2)`.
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
open scoped NNReal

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

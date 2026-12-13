/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Probability.Moments.Basic

/-!
# The lower tail of a sum of squares of independent variables

The lower tail of `S = ∑ i, X i ^ 2` does not follow from an upper bound on the moment generating
function, and its proof needs no sub-Gaussian hypothesis: if `E X i ^ 2 ≥ 1` and `E X i ^ 4 ≤ 3`,
then `e^(-u) ≤ 1 - u + u ^ 2 / 2` for `u ≥ 0` gives `E exp (-h X i ^ 2) ≤ 1 - h + 3 h ^ 2 / 2`,
and the rate `h = ε / 2` gives a lower Johnson-Lindenstrauss bound with the exponent
`g(ε) = ε ^ 2 / 2 - ε ^ 3 / 3`. This bound uses the moment hypotheses, not a chi-squared law.

## Main statements

* `ProbabilityTheory.iIndepFun.measureReal_sum_sq_lt_one_sub_mul_card_le`: the lower
  Johnson-Lindenstrauss bound, for `ε ≥ 0` and `X i` in `L⁴` with `E X i ^ 2 ≥ 1` and
  `E X i ^ 4 ≤ 3`: `P(S < (1 - ε) k) ≤ exp (-k g(ε) / 2)`.

## References

* Dimitris Achlioptas, *Database-friendly random projections* (2001).
-/

public section

open MeasureTheory Real

namespace ProbabilityTheory.iIndepFun

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {X : ι → Ω → ℝ}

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
  have hhε : 1 - h + 3 * h ^ 2 / 2 = 1 - ε / 2 + 3 * ε ^ 2 / 8 := by ring
  rw [← exp_add, exp_le_exp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hkdef, hhε]
  have := mul_le_mul_of_nonneg_left (div_two_mul_one_sub_add_log_le hε) hk
  linear_combination this

end ProbabilityTheory.iIndepFun

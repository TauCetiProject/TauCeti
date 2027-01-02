/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# The lower tail of a sum of squares of independent variables

The lower tail of `S = ∑ i, X i ^ 2` does not follow from the sub-Gaussian bound on
`E exp (t X i ^ 2)` for `t ≥ 0`. It uses an upper bound on the moment generating function of
`X i ^ 2` at negative arguments, obtained from the second and fourth moments, and needs no
sub-Gaussian hypothesis: if `E X i ^ 2 ≥ c` and `E X i ^ 4 ≤ 3 c ^ 2`, then
`e^(-u) ≤ 1 - u + u ^ 2 / 2` for `u ≥ 0` gives `E exp (-h X i ^ 2) ≤ 1 - c h + 3 (c h) ^ 2 / 2`,
and the rate `h = ε / (2c)` gives a lower Johnson-Lindenstrauss bound with the exponent
`g(ε) = ε ^ 2 / 2 - ε ^ 3 / 3`. This bound uses the moment hypotheses, not a chi-squared law.

## Main statements

* `ProbabilityTheory.iIndepFun.measureReal_sum_sq_lt_one_sub_mul_card_le`: the lower
  Johnson-Lindenstrauss bound, for `ε ≥ 0`, `c ≥ 0` and `X i` in `L⁴` with `E X i ^ 2 ≥ c` and
  `E X i ^ 4 ≤ 3 c ^ 2`: `P(S < (1 - ε) k c) ≤ exp (-k g(ε) / 2)`.

## References

* Dimitris Achlioptas, *Database-friendly random projections* (2001).
-/

public section

open MeasureTheory Real

namespace ProbabilityTheory.iIndepFun

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {X : ι → Ω → ℝ}

/-- **Lower Johnson-Lindenstrauss bound.** If the `X i` are independent, lie in
`L⁴`, and satisfy `E X i ^ 2 ≥ c` and `E X i ^ 4 ≤ 3 c ^ 2` for some `c ≥ 0`, then for `ε ≥ 0`,
`P(∑ i, X i ^ 2 < (1 - ε) k c) ≤ exp (-k (ε² / 2 - ε³ / 3) / 2)`, where `k` is the number of
variables. For `ε ≥ 1` or `c = 0` the event is empty. -/
theorem measureReal_sum_sq_lt_one_sub_mul_card_le (hindep : iIndepFun X P) {c : ℝ} (hc : 0 ≤ c)
    (hX : ∀ i, MemLp (X i) 4 P) (h2 : ∀ i, c ≤ ∫ ω, X i ω ^ 2 ∂P)
    (h4 : ∀ i, ∫ ω, X i ω ^ 4 ∂P ≤ 3 * c ^ 2) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ∑ i, X i ω ^ 2 < (1 - ε) * Fintype.card ι * c} ≤
      exp (-Fintype.card ι * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hS (ω : Ω) : 0 ≤ ∑ i, X i ω ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rcases hc.eq_or_lt with rfl | hc
  · -- For `c = 0` the event is empty.
    simp only [mul_zero, (hS _).not_gt, Set.ofPred_false, measureReal_empty]
    positivity
  set k : ℝ := (Fintype.card ι : ℝ) with hkdef
  have hk : 0 ≤ k := Nat.cast_nonneg _
  set h := ε / (2 * c) with hhdef
  have hh : 0 ≤ h := by positivity
  have hhc : h * c = ε / 2 := by rw [hhdef]; field_simp
  have hsq : iIndepFun (fun i ω ↦ X i ω ^ 2) P := hindep.comp (fun _ x ↦ x ^ 2) fun _ ↦ by fun_prop
  have hmeas (i : ι) : AEMeasurable (fun ω ↦ X i ω ^ 2) P :=
    (hX i).aestronglyMeasurable.aemeasurable.pow_const 2
  have hq : 0 < 1 - ε / 2 + 3 * ε ^ 2 / 8 := by nlinarith
  have hint : Integrable (fun ω ↦ exp (-h * ∑ i, X i ω ^ 2)) P :=
    TauCeti.integrable_exp_mul_of_ge (-h) 0 (neg_nonpos.2 hh)
      (Finset.aemeasurable_fun_sum _ fun i _ ↦ hmeas i) (ae_of_all _ hS)
  have hchernoff := measure_le_le_exp_mul_mgf (X := fun ω ↦ ∑ i, X i ω ^ 2) ((1 - ε) * k * c)
    (neg_nonpos.2 hh) hint
  -- The moment bounds at the rate `h = ε / (2c)`.
  have hfactor (i : ι) : mgf (fun ω ↦ X i ω ^ 2) P (-h) ≤ 1 - ε / 2 + 3 * ε ^ 2 / 8 := by
    refine ((hX i).mgf_sq_neg_le hh).trans ?_
    have e : 3 * ε ^ 2 / 8 = h ^ 2 / 2 * (3 * c ^ 2) := by
      linear_combination (-3 / 2 * (h * c + ε / 2)) * hhc
    rw [probReal_univ, e, ← hhc]
    gcongr
    exacts [h2 i, h4 i]
  have hmgf := hsq.mgf_sum_le_exp_sum (s := Finset.univ) (t := -h)
    (b := fun _ ↦ log (1 - ε / 2 + 3 * ε ^ 2 / 8)) (fun i _ ↦ hmeas i)
    fun i _ ↦ (hfactor i).trans_eq (exp_log hq).symm
  refine (measureReal_mono fun ω hω ↦ le_of_lt hω.out).trans <| hchernoff.trans <|
    (mul_le_mul_of_nonneg_left hmgf (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hkdef]
  have := mul_le_mul_of_nonneg_left (div_two_mul_one_sub_add_log_le hε) hk
  linear_combination this + (1 - ε) * k * hhc

end ProbabilityTheory.iIndepFun

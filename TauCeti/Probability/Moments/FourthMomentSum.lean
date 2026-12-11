/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Integration
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Independence.Basic

/-!
# Moments of sums of independent variables

For independent real random variables `a` and `b` with finite moments of order `n`, the binomial
theorem gives `E (a + b) ^ n = ∑ m ≤ n, C(n, m) E a ^ m E b ^ (n - m)`. For centered variables the
cases `n = 2` and `n = 4` read `E (a + b) ^ 2 = E a ^ 2 + E b ^ 2` and
`E (a + b) ^ 4 = E a ^ 4 + 6 E a ^ 2 E b ^ 2 + E b ^ 4`. By induction, a finite sum `S` of
independent centered variables `X i` with `E X i ^ 4 ≤ 3 (E X i ^ 2) ^ 2` satisfies
`E S ^ 4 ≤ 3 (E S ^ 2) ^ 2`: the ratio of the fourth moment to the squared second moment of a
standard Gaussian variable is preserved.

## Main statements

* `ProbabilityTheory.IndepFun.integral_add_pow`: the binomial expansion of `E (a + b) ^ n`.
* `ProbabilityTheory.iIndepFun.integral_sum_sq`: `E (∑ i ∈ s, X i) ^ 2 = ∑ i ∈ s, E X i ^ 2` for
  independent centered `X i`.
* `ProbabilityTheory.iIndepFun.integral_sum_pow_four_le`:
  `E (∑ i ∈ s, X i) ^ 4 ≤ 3 (∑ i ∈ s, E X i ^ 2) ^ 2` when `E X i ^ 4 ≤ 3 (E X i ^ 2) ^ 2`.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- On a finite measure, a function in `Lⁿ` has integrable powers of every order `m ≤ n`. -/
private theorem integrable_pow_of_memLp [IsFiniteMeasure P] {a : Ω → ℝ} {n m : ℕ}
    (ha : MemLp a n P) (hm : m ≤ n) : Integrable (fun ω ↦ a ω ^ m) P := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  have ha' : MemLp a m P := ha.mono_exponent (by exact_mod_cast hm)
  refine (ha'.integrable_norm_pow hm0.ne').mono
    (ha'.aestronglyMeasurable.pow m) (ae_of_all _ fun ω ↦ ?_)
  simp [norm_pow]

/-- **Binomial expansion of a moment of a sum of independent variables.** If `a` and `b` are
independent and lie in `Lⁿ`, then `E (a + b) ^ n = ∑ m ≤ n, E a ^ m E b ^ (n - m) C(n, m)`. -/
theorem IndepFun.integral_add_pow [IsFiniteMeasure P] {a b : Ω → ℝ} (hab : IndepFun a b P)
    {n : ℕ} (ha : MemLp a n P) (hb : MemLp b n P) :
    ∫ ω, (a ω + b ω) ^ n ∂P = ∑ m ∈ range (n + 1),
      (∫ ω, a ω ^ m ∂P) * (∫ ω, b ω ^ (n - m) ∂P) * n.choose m := by
  have hint (m : ℕ) (hm : m ∈ range (n + 1)) :
      Integrable (fun ω ↦ a ω ^ m * b ω ^ (n - m) * n.choose m) P := by
    have hm' : m ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hm)
    exact ((hab.comp (measurable_id.pow_const m) (measurable_id.pow_const (n - m))).integrable_mul
      (integrable_pow_of_memLp ha hm') (integrable_pow_of_memLp hb (Nat.sub_le n m))).mul_const _
  simp_rw [add_pow]
  rw [integral_finsetSum _ hint]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [integral_mul_const, hab.integral_fun_comp_mul_comp (f := fun x ↦ x ^ m)
    (g := fun x ↦ x ^ (n - m)) ha.aestronglyMeasurable.aemeasurable
    hb.aestronglyMeasurable.aemeasurable (by fun_prop) (by fun_prop)]

/-- For independent centered `a` and `b` in `L²`, `E (a + b) ^ 2 = E a ^ 2 + E b ^ 2`. -/
theorem IndepFun.integral_add_sq [IsProbabilityMeasure P] {a b : Ω → ℝ} (hab : IndepFun a b P)
    (ha : MemLp a 2 P) (hb : MemLp b 2 P) (ha0 : ∫ ω, a ω ∂P = 0) (hb0 : ∫ ω, b ω ∂P = 0) :
    ∫ ω, (a ω + b ω) ^ 2 ∂P = ∫ ω, a ω ^ 2 ∂P + ∫ ω, b ω ^ 2 ∂P := by
  rw [hab.integral_add_pow (n := 2) (by exact_mod_cast ha) (by exact_mod_cast hb)]
  simp [sum_range_succ, ha0, hb0, add_comm]

/-- For independent centered `a` and `b` in `L⁴`,
`E (a + b) ^ 4 = E a ^ 4 + 6 E a ^ 2 E b ^ 2 + E b ^ 4`. -/
theorem IndepFun.integral_add_pow_four [IsProbabilityMeasure P] {a b : Ω → ℝ}
    (hab : IndepFun a b P) (ha : MemLp a 4 P) (hb : MemLp b 4 P) (ha0 : ∫ ω, a ω ∂P = 0)
    (hb0 : ∫ ω, b ω ∂P = 0) :
    ∫ ω, (a ω + b ω) ^ 4 ∂P =
      ∫ ω, a ω ^ 4 ∂P + 6 * (∫ ω, a ω ^ 2 ∂P) * (∫ ω, b ω ^ 2 ∂P) + ∫ ω, b ω ^ 4 ∂P := by
  rw [hab.integral_add_pow (n := 4) (by exact_mod_cast ha) (by exact_mod_cast hb)]
  simp [sum_range_succ, ha0, hb0, Nat.choose]
  ring

namespace iIndepFun

variable {X : ι → Ω → ℝ}

/-- The second and fourth moments of a finite sum of independent centered variables in `L⁴`. -/
private theorem integral_sum_sq_and_pow_four_le (hindep : iIndepFun X P)
    (hX : ∀ i, MemLp (X i) 4 P) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0)
    (h4 : ∀ i, ∫ ω, X i ω ^ 4 ∂P ≤ 3 * (∫ ω, X i ω ^ 2 ∂P) ^ 2) (s : Finset ι) :
    ∫ ω, (∑ i ∈ s, X i ω) ^ 2 ∂P = ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂P ∧
      ∫ ω, (∑ i ∈ s, X i ω) ^ 4 ∂P ≤ 3 * (∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂P) ^ 2 := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hind : IndepFun (X i) (fun ω ↦ ∑ j ∈ s, X j ω) P := by
      have h := (hindep.indepFun_finsetSum_of_notMem₀
        (fun j ↦ (hX j).aestronglyMeasurable.aemeasurable) hi).symm
      rwa [Finset.sum_fn] at h
    have hS : MemLp (fun ω ↦ ∑ j ∈ s, X j ω) 4 P := memLp_finsetSum s fun j _ ↦ hX j
    have hS0 : ∫ ω, ∑ j ∈ s, X j ω ∂P = 0 := by
      rw [integral_finsetSum s fun j _ ↦ (hX j).integrable (by norm_num)]
      exact sum_eq_zero fun j _ ↦ h0 j
    have hsq_nonneg : 0 ≤ ∫ ω, X i ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hsum_nonneg : 0 ≤ ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P :=
      sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    simp_rw [sum_insert hi]
    rw [hind.integral_add_sq ((hX i).mono_exponent (by norm_num)) (hS.mono_exponent (by norm_num))
      (h0 i) hS0, hind.integral_add_pow_four (hX i) hS (h0 i) hS0, ih.1]
    refine ⟨rfl, ?_⟩
    nlinarith [h4 i, ih.2, mul_nonneg hsq_nonneg hsum_nonneg]

/-- **Second moment of a sum of independent centered variables.**
`E (∑ i ∈ s, X i) ^ 2 = ∑ i ∈ s, E X i ^ 2` for independent centered `X i` in `L²`. -/
theorem integral_sum_sq (hindep : iIndepFun X P) (hX : ∀ i, MemLp (X i) 2 P)
    (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) (s : Finset ι) :
    ∫ ω, (∑ i ∈ s, X i ω) ^ 2 ∂P = ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hind : IndepFun (X i) (fun ω ↦ ∑ j ∈ s, X j ω) P := by
      have h := (hindep.indepFun_finsetSum_of_notMem₀
        (fun j ↦ (hX j).aestronglyMeasurable.aemeasurable) hi).symm
      rwa [Finset.sum_fn] at h
    have hS0 : ∫ ω, ∑ j ∈ s, X j ω ∂P = 0 := by
      rw [integral_finsetSum s fun j _ ↦ (hX j).integrable (by norm_num)]
      exact sum_eq_zero fun j _ ↦ h0 j
    simp_rw [sum_insert hi]
    rw [hind.integral_add_sq (hX i) (memLp_finsetSum s fun j _ ↦ hX j) (h0 i) hS0, ih]

/-- **Fourth moment of a sum of independent centered variables.** If the `X i` are independent,
centered, lie in `L⁴` and satisfy `E X i ^ 4 ≤ 3 (E X i ^ 2) ^ 2`, the relation between the
fourth and second moments of a centered Gaussian variable, then
`E (∑ i ∈ s, X i) ^ 4 ≤ 3 (∑ i ∈ s, E X i ^ 2) ^ 2`. -/
theorem integral_sum_pow_four_le (hindep : iIndepFun X P) (hX : ∀ i, MemLp (X i) 4 P)
    (h0 : ∀ i, ∫ ω, X i ω ∂P = 0)
    (h4 : ∀ i, ∫ ω, X i ω ^ 4 ∂P ≤ 3 * (∫ ω, X i ω ^ 2 ∂P) ^ 2) (s : Finset ι) :
    ∫ ω, (∑ i ∈ s, X i ω) ^ 4 ∂P ≤ 3 * (∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂P) ^ 2 :=
  (integral_sum_sq_and_pow_four_le hindep hX h0 h4 s).2

end iIndepFun

end ProbabilityTheory

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Statistics.EValue.Bernoulli
public import TauCeti.Statistics.EValue.Class
public import TauCeti.Topology.UnitInterval.Quarter
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Checks of e-variables and of the classes they form

* For the Bernoulli law with parameter `1/4`, the e-variables are the functions `X` with
  `X true / 4 + 3 X false / 4 ≤ 1`, for example `(4, 0)`, `(2, 2/3)` and `(1, 1)`.
* For the Bernoulli laws with parameter at most `1/4`, the function `(4, 0)` is an e-variable. The
  function `(0, 4/3)` is not one, although it is an e-variable for the parameter `1/4`. Against the
  parameter `1/2`, the likelihood ratio is `(2, 2/3)`, and the greatest expected logarithm of an
  e-variable is `log (4/3) / 2`.
* For the null `{δ_false}` on `Bool`, an e-variable may be infinite at `true`, an observation which
  is impossible under the null. An e-variable which is infinite wherever another one is, up to a
  null set for the counting measure, takes the value `∞` at `true`.
* For the set of all probability measures, and already for the set of Dirac masses, the e-variables
  are the measurable functions `X ≤ 1`.
* The measurable functions of integral `1` for the uniform law on `[0, 1]` form a convex set which
  contains `1`, but not a class closed under lower limits: `n 1_{(0, 1/n)}` has lower limit `0`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal

namespace TauCeti.Examples.EValue

/-! ### One Bernoulli law -/

/-- The e-variables for the Bernoulli law with parameter `1/4`. -/
theorem isEVar_bernoulliMeasure_quarter_iff {X : Bool → ℝ≥0∞} :
    IsEVar X {Ber(true, false, quarter)} ↔ X true / 4 + 3 * X false / 4 ≤ 1 := by
  have h₁ : toNNReal quarter = 4⁻¹ := by ext; simp
  have h₂ : toNNReal (σ quarter) = 3 * 4⁻¹ := by ext; norm_num
  simp only [isEVar_singleton_iff, measurable_of_finite, true_and,
    Probability.lintegral_bernoulliMeasure, ENNReal.smul_def, smul_eq_mul, h₁, h₂, div_eq_mul_inv]
  push_cast [ENNReal.coe_inv]
  ring_nf

example : IsEVar (fun b ↦ cond b 4 0) {Ber(true, false, quarter)} := by
  rw [isEVar_bernoulliMeasure_quarter_iff]
  simp [ENNReal.div_self]

example : IsEVar (fun b ↦ cond b 2 (2 / 3)) {Ber(true, false, quarter)} := by
  rw [isEVar_bernoulliMeasure_quarter_iff]
  simp only [Bool.cond_true, Bool.cond_false]
  rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num), ENNReal.div_add_div_same,
    show (2 : ℝ≥0∞) + 2 = 4 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]

example : IsEVar 1 {Ber(true, false, quarter)} :=
  isEVar_one_iff.2 (by simp)

/-! ### Bernoulli laws with parameter at most `1/4` -/

/-- The e-variables for the Bernoulli laws with parameter at most `1/4` are those for the parameter
`1/4` with value at most `1` at `false`. -/
theorem isEVar_bernoulliMeasure_Iic_quarter_iff {X : Bool → ℝ≥0∞} :
    IsEVar X (bernoulliMeasure true false '' Iic quarter) ↔
      X false ≤ 1 ∧ X true / 4 + 3 * X false / 4 ≤ 1 := by
  rw [isEVar_bernoulliMeasure_Iic_iff, ← isEVar_bernoulliMeasure_iff,
    isEVar_bernoulliMeasure_quarter_iff]

example : IsEVar (fun b ↦ cond b 4 0) (bernoulliMeasure true false '' Iic quarter) := by
  rw [isEVar_bernoulliMeasure_Iic_quarter_iff]
  simp [ENNReal.div_self]

example : IsEVar (fun b ↦ cond b 0 (4 / 3)) {Ber(true, false, quarter)} := by
  rw [isEVar_bernoulliMeasure_quarter_iff]
  simp [ENNReal.mul_div_cancel, ENNReal.div_self]

example : ¬ IsEVar (fun b ↦ cond b 0 (4 / 3)) (bernoulliMeasure true false '' Iic quarter) := by
  rw [isEVar_bernoulliMeasure_Iic_quarter_iff]
  refine fun h ↦ h.1.not_gt ?_
  rw [Bool.cond_false, ENNReal.lt_div_iff_mul_lt (by simp) (by simp)]
  norm_num

/-- The likelihood ratio of the Bernoulli laws of parameters `1/2` and `1/4` is `2` at `true`. -/
theorem bernoulliLikelihoodRatio_half_quarter_true :
    bernoulliLikelihoodRatio half quarter true = 2 := by
  rw [bernoulliLikelihoodRatio_true, coe_half, coe_quarter,
    ← ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- The likelihood ratio of the Bernoulli laws of parameters `1/2` and `1/4` is `2 / 3` at
`false`. -/
theorem bernoulliLikelihoodRatio_half_quarter_false :
    bernoulliLikelihoodRatio half quarter false = 2 / 3 := by
  rw [bernoulliLikelihoodRatio_false, coe_half, coe_quarter, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_div_of_pos (by norm_num),
    ← ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- The greatest expected logarithm under the fair Bernoulli law of an e-variable for the Bernoulli
laws with parameter at most `1/4` is `log (4/3) / 2`. -/
theorem isGreatest_erealIntegral_log_bernoulliMeasure_Iic_quarter :
    IsGreatest ((fun X ↦ erealIntegral Ber(true, false, half) fun b ↦ ENNReal.log (X b)) ''
      {X | IsEVar X (bernoulliMeasure true false '' Iic quarter)})
      (Real.log (4 / 3) / 2 : ℝ) := by
  have h : klBin half quarter = Real.log (4 / 3) / 2 := by
    rw [klBin_def, coe_half, coe_quarter, show (4 / 3 : ℝ) = 2 * (2 / 3) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    norm_num
    ring
  rw [← h]
  refine isGreatest_erealIntegral_log_bernoulliMeasure_Iic (fun h ↦ ?_) (Subtype.coe_le_coe.1 ?_)
  · simpa using congrArg Subtype.val h
  · norm_num

/-! ### Infinite e-values -/

/-- For the null `{δ_false}`, the function with value `1` at `false` and `∞` at `true` is an
e-variable. -/
theorem isEVar_dirac_false : IsEVar (fun b ↦ cond b ∞ 1) {Measure.dirac false} := by
  simp [measurable_of_finite]

/-- The largest set where an e-variable for `{δ_false}` is infinite, up to null sets for the
counting measure, contains `true`. -/
example : ∃ Z, IsEVar Z {Measure.dirac false} ∧ Z true = ∞ := by
  obtain ⟨Z, hZ, h⟩ := (isEVarClass_isEVar {Measure.dirac false} (by simp)).exists_forall_ae_eq_top
    (Measure.count : Measure Bool)
  exact ⟨Z, hZ, (Measure.ae_count_iff.1 (h _ isEVar_dirac_false)) true rfl⟩

/-! ### Large nulls -/

section LargeNull

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {X : 𝓧 → ℝ≥0∞}

example : IsEVar X (range Measure.dirac) ↔ Measurable X ∧ X ≤ 1 :=
  isEVar_iff_le_one_of_dirac_mem (by simp) mem_range_self

example : IsEVar X {μ : Measure 𝓧 | IsProbabilityMeasure μ} ↔ Measurable X ∧ X ≤ 1 :=
  isEVar_iff_le_one_of_dirac_mem (fun _ hμ ↦ hμ.measure_univ.le) fun _ ↦
    Measure.dirac.isProbabilityMeasure

end LargeNull

/-! ### A convex set which is not closed under lower limits -/

/-- The measurable functions of integral `1` for the uniform law on `[0, 1]`. -/
def integralEqOne : Set (ℝ → ℝ≥0∞) := {X | Measurable X ∧ ∫⁻ x in Icc 0 1, X x = 1}

/-- The elements of `integralEqOne` are the measurable functions of integral `1` on `[0, 1]`. -/
@[simp]
theorem mem_integralEqOne_iff {X : ℝ → ℝ≥0∞} :
    X ∈ integralEqOne ↔ Measurable X ∧ ∫⁻ x in Icc 0 1, X x = 1 :=
  Iff.rfl

example : 1 ∈ integralEqOne := by
  simp [measurable_one]

example : Convex ℝ≥0∞ integralEqOne := by
  rintro X ⟨hX, hX₁⟩ Y ⟨hY, hY₁⟩ a b - - hab
  refine ⟨by fun_prop, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ hX, lintegral_const_mul _ hY]
  simp [hX₁, hY₁, hab]

/-- The measurable functions of integral `1` for the uniform law on `[0, 1]` do not form a class:
the lower limit of a sequence of them may be `0`. -/
theorem not_isEVarClass_integralEqOne : ¬ IsEVarClass integralEqOne := by
  intro h
  let X (n : ℕ) : ℝ → ℝ≥0∞ := (Ioo 0 ((n + 1 : ℝ)⁻¹)).indicator fun _ ↦ (n + 1 : ℝ≥0∞)
  have hX (n : ℕ) : Measurable (X n) ∧ ∫⁻ x in Icc 0 1, X n x = 1 := by
    refine ⟨measurable_const.indicator measurableSet_Ioo, ?_⟩
    have hsub : Ioo 0 ((n + 1 : ℝ)⁻¹) ⊆ Icc 0 1 := fun x hx ↦
      ⟨hx.1.le, hx.2.le.trans (inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)]))⟩
    rw [lintegral_indicator_const measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.2 hsub, Real.volume_Ioo]
    have hn : (0 : ℝ) < n + 1 := by positivity
    simp [ENNReal.ofReal_inv_of_pos hn, ENNReal.ofReal_add, ENNReal.mul_inv_cancel]
  have hlim (x : ℝ) : liminf (X · x) atTop = 0 := by
    have hev : (X · x) =ᶠ[atTop] fun _ ↦ 0 := by
      rcases le_or_gt x 0 with hx | hx
      · exact .of_forall fun n ↦ indicator_of_notMem (notMem_Ioo_of_le hx) _
      · filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hx] with n hn
        exact indicator_of_notMem (notMem_Ioo_of_ge (by simpa using hn.le)) _
    rw [liminf_congr hev, liminf_const]
  have h0 := (h.liminf_mem X hX).2
  simp [hlim] at h0

end TauCeti.Examples.EValue

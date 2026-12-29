/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Statistics.EValue.Class
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Checks of e-variables and of the classes they form

* For the Bernoulli law with parameter `1/4`, the e-variables are the functions `X` with
  `X true / 4 + 3 X false / 4 ≤ 1`, for example `(4, 0)`, `(2, 2/3)` and `(1, 1)`.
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

/-- The parameter `1/4`, as an element of the unit interval. -/
noncomputable def quarter : I := ⟨1 / 4, by norm_num, by norm_num⟩

/-- The e-variables for the Bernoulli law with parameter `1/4`. -/
theorem isEVar_bernoulliMeasure_quarter_iff {X : Bool → ℝ≥0∞} :
    IsEVar X {Ber(true, false, quarter)} ↔ X true / 4 + 3 * X false / 4 ≤ 1 := by
  have h₁ : ((toNNReal quarter : NNReal) : ℝ≥0∞) = 4⁻¹ := by
    rw [← ENNReal.coe_ofNat, ← ENNReal.coe_inv (by norm_num)]
    congr 1
    ext
    simp [quarter]
  have h₂ : ((toNNReal (σ quarter) : NNReal) : ℝ≥0∞) = 3 * 4⁻¹ := by
    rw [← ENNReal.coe_ofNat, ← ENNReal.coe_ofNat, ← ENNReal.coe_inv (by norm_num),
      ← ENNReal.coe_mul]
    congr 1
    ext
    simp [quarter]
    norm_num
  rw [isEVar_singleton_iff, and_iff_right (measurable_of_finite X),
    Probability.lintegral_bernoulliMeasure, ENNReal.smul_def, ENNReal.smul_def, h₁, h₂,
    smul_eq_mul, smul_eq_mul, div_eq_mul_inv, div_eq_mul_inv]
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

/-- For a set of measures of mass at most `1` which contains the Dirac masses, the e-variables are
the measurable functions with values at most `1`. -/
theorem isEVar_iff_le_one_of_dirac_mem {S : Set (Measure 𝓧)} (hS : ∀ μ ∈ S, μ univ ≤ 1)
    (hS_dirac : ∀ x, Measure.dirac x ∈ S) : IsEVar X S ↔ Measurable X ∧ X ≤ 1 := by
  refine ⟨fun h ↦ ⟨h.measurable, fun x ↦ ?_⟩, fun h ↦ (isEVar_one_iff.2 hS).mono h.1 h.2⟩
  simpa [lintegral_dirac' x h.measurable] using h.lintegral_le_one (hS_dirac x)

example : IsEVar X (range Measure.dirac) ↔ Measurable X ∧ X ≤ 1 :=
  isEVar_iff_le_one_of_dirac_mem (by simp) mem_range_self

example : IsEVar X {μ : Measure 𝓧 | IsProbabilityMeasure μ} ↔ Measurable X ∧ X ≤ 1 :=
  isEVar_iff_le_one_of_dirac_mem (fun _ hμ ↦ hμ.measure_univ.le) fun _ ↦
    Measure.dirac.isProbabilityMeasure

end LargeNull

/-! ### A convex set which is not closed under lower limits -/

/-- The measurable functions of integral `1` for the uniform law on `[0, 1]`. -/
def integralEqOne : Set (ℝ → ℝ≥0∞) := {X | Measurable X ∧ ∫⁻ x in Icc 0 1, X x = 1}

example : 1 ∈ integralEqOne :=
  ⟨measurable_one, by simp⟩

example : Convex ℝ≥0∞ integralEqOne := by
  rintro X ⟨hX, hX₁⟩ Y ⟨hY, hY₁⟩ a b - - hab
  refine ⟨by fun_prop, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ hX, lintegral_const_mul _ hY, hX₁,
    hY₁, mul_one, mul_one, hab]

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
      inter_eq_left.2 hsub, Real.volume_Ioo, sub_zero, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    exact ENNReal.mul_inv_cancel (by simp) (by simp)
  have hlim (x : ℝ) : liminf (X · x) atTop = 0 := by
    have hev : (X · x) =ᶠ[atTop] fun _ ↦ 0 := by
      rcases le_or_gt x 0 with hx | hx
      · exact .of_forall fun n ↦ indicator_of_notMem (notMem_Ioo_of_le hx) _
      · filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hx] with n hn
        exact indicator_of_notMem (notMem_Ioo_of_ge (one_div (n + 1 : ℝ) ▸ hn.le)) _
    rw [liminf_congr hev, liminf_const]
  have h0 := (h.liminf_mem X hX).2
  simp [hlim] at h0

end TauCeti.Examples.EValue

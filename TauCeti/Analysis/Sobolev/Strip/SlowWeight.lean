/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Jet
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import TauCeti.Algebra.Order.Field.DivOneAddSq
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Slowly varying integrable weights on the strip

For a slope `ε`, the weight `w(s) = (1 + (ε s)²)⁻¹` (`TauCeti.StripSobolev.slowWeight`) is smooth,
takes values in `(0, 1]` and satisfies `|w'| ≤ |ε| w`
(`TauCeti.StripSobolev.abs_deriv_slowWeight_le`). For `ε ≠ 0` it is integrable, together with its
square, and as a function on the strip `ℝ × [0, 1]` it lies in every `Lʳ` with `1 ≤ r`
(`TauCeti.StripSobolev.memLp_slowWeight_fst`). As `ε → 0` it tends to `1` pointwise
(`TauCeti.StripSobolev.tendsto_slowWeight_nhds_zero_nhds_one`).

Multiplication by such a weight localizes a section of the strip, or of the cylinder, and commutes
with a first-order operator up to a term of size `|ε| w`, which an a priori estimate absorbs when
`ε` is small. This is used to pass from `W^{1,2}` to `W^{1,p}` estimates in
`TauCeti.Analysis.Sobolev.Cylinder.LpEstimate`, and to lower the exponent of a solution in
`TauCeti.Analysis.Sobolev.Strip.LowerExponent`.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace TauCeti.StripSobolev

/-- The weight `(1 + (ε s)²)⁻¹`: it is integrable for `ε ≠ 0`, its logarithmic slope is at most
`|ε|`, and it tends to `1` as `ε → 0`. -/
noncomputable def slowWeight (ε s : ℝ) : ℝ := (1 + (ε * s) ^ 2)⁻¹

/-- The defining formula of the slow weight. -/
theorem slowWeight_def (ε s : ℝ) : slowWeight ε s = (1 + (ε * s) ^ 2)⁻¹ := (rfl)

/-- The slow weight of slope `0` is `1`. -/
@[simp]
theorem slowWeight_zero_left (s : ℝ) : slowWeight 0 s = 1 := by
  simp [slowWeight_def]

/-- The slow weights tend to `1` pointwise as the slope tends to `0`. -/
theorem tendsto_slowWeight_nhds_zero_nhds_one (s : ℝ) :
    Tendsto (fun ε ↦ slowWeight ε s) (𝓝 0) (𝓝 1) := by
  have h : Continuous fun ε ↦ slowWeight ε s := by
    simp only [slowWeight_def]
    exact Continuous.inv₀ (by fun_prop) fun ε ↦ by positivity
  simpa using h.tendsto 0

/-- The slow weight is positive. -/
theorem slowWeight_pos (ε s : ℝ) : 0 < slowWeight ε s := by
  rw [slowWeight_def]; positivity

/-- The slow weight is at most `1`. -/
theorem slowWeight_le_one (ε s : ℝ) : slowWeight ε s ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))

/-- The slow weight is at most `1` in absolute value. -/
theorem abs_slowWeight_le_one (ε s : ℝ) : |slowWeight ε s| ≤ 1 := by
  rw [abs_of_pos (slowWeight_pos ε s)]; exact slowWeight_le_one ε s

/-- The slow weight is smooth, and even analytic. -/
theorem contDiff_slowWeight (ε : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (slowWeight ε) :=
  (contDiff_const.add ((contDiff_const.mul contDiff_id).pow 2)).inv fun s ↦ by positivity

/-- The slow weight is continuous. -/
theorem continuous_slowWeight (ε : ℝ) : Continuous (slowWeight ε) :=
  (contDiff_slowWeight ε (n := 0)).continuous

/-- The derivative of the slow weight `w` of slope `ε` is `-2 ε² s w(s)²`. -/
theorem hasDerivAt_slowWeight (ε s : ℝ) :
    HasDerivAt (slowWeight ε) (-(2 * ε * (ε * s)) * slowWeight ε s ^ 2) s := by
  have h : HasDerivAt (fun y ↦ 1 + (ε * y) ^ 2) (2 * ε * (ε * s)) s := by
    convert (((hasDerivAt_id' s).const_mul ε).pow 2).const_add 1 using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    ring
  exact (h.inv (by positivity)).congr_deriv (by simp [slowWeight_def, div_eq_mul_inv, inv_pow])

/-- The derivative of the slow weight of slope `ε` is at most `|ε|` times the weight. -/
theorem abs_deriv_slowWeight_le (ε s : ℝ) :
    |deriv (slowWeight ε) s| ≤ |ε| * slowWeight ε s := by
  have hw := slowWeight_pos ε s
  have hx : |ε * s| / (1 + (ε * s) ^ 2) ≤ 1 / 2 := by
    simpa [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + (ε * s) ^ 2)] using
      abs_div_one_add_sq_le (ε * s)
  have h₁ : |2 * ε * (ε * s)| * slowWeight ε s ≤ |ε| := by
    rw [abs_mul, abs_mul, abs_two, mul_assoc, slowWeight_def, ← div_eq_mul_inv]
    calc 2 * |ε| * (|ε * s| / (1 + (ε * s) ^ 2)) ≤ 2 * |ε| * (1 / 2) := by gcongr
      _ = |ε| := by ring
  rw [(hasDerivAt_slowWeight ε s).deriv, abs_mul, abs_neg, abs_of_pos (pow_pos hw 2), sq,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₁ hw.le

/-- For a slope `0 ≤ ε ≤ 1`, the derivative of the slow weight is at most `1`. -/
theorem abs_deriv_slowWeight_le_one {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (s : ℝ) :
    |deriv (slowWeight ε) s| ≤ 1 :=
  (abs_deriv_slowWeight_le ε s).trans ((mul_le_of_le_one_right (abs_nonneg ε)
    (slowWeight_le_one ε s)).trans (by rwa [abs_of_nonneg hε]))

/-- The slow weight of nonzero slope is integrable. -/
theorem integrable_slowWeight {ε : ℝ} (hε : ε ≠ 0) : Integrable (slowWeight ε) :=
  integrable_inv_one_add_sq.comp_mul_left' hε

/-- The slow weight of nonzero slope lies in every `Lʳ`, `1 ≤ r`. -/
theorem memLp_slowWeight {ε : ℝ} (hε : ε ≠ 0) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    MemLp (slowWeight ε) r :=
  (memLp_one_iff_integrable.2 (integrable_slowWeight hε)).of_le_of_le
    (memLp_top_of_bound (continuous_slowWeight ε).aestronglyMeasurable 1
      (ae_of_all _ (abs_slowWeight_le_one ε))) one_ne_zero hr le_top

/-- The square of the slow weight of nonzero slope is integrable. -/
theorem integrable_slowWeight_sq {ε : ℝ} (hε : ε ≠ 0) :
    Integrable fun s ↦ slowWeight ε s ^ 2 :=
  (memLp_slowWeight hε one_le_two).integrable_sq

/-- The slow weight of nonzero slope, as a function on the strip, lies in every `Lʳ`, `1 ≤ r`. -/
theorem memLp_slowWeight_fst {ε : ℝ} (hε : ε ≠ 0) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    MemLp (fun z : ℝ × ℝ ↦ slowWeight ε z.1) r stripMeasure := by
  rw [stripMeasure_eq_prod]
  exact (memLp_slowWeight hε hr).comp_fst _

end TauCeti.StripSobolev

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Spline.BSpline.Integral

/-!
# Upper stability bound for B-splines

For nondecreasing knots, `TauCeti.coeffMeasure` gives each index the integral of its
B-spline. A collapsed span has zero mass and its B-spline vanishes identically.

The two bounds below apply to the weighted sum `∑ j, bSpline t k j x • c j` in a
seminormed additive commutative group with bounded real scalar multiplication satisfying
`r • 0 = 0`. For real coefficients with ordinary multiplication, this sum is the spline
`∑ j, c j * bSpline t k j x`.

* `Monotone.lintegral_sum_bSpline_mul` integrates a nonnegative combination over the real line.
* `Monotone.eNorm_sum_bSpline_smul_le_eLpNormEssSup` bounds the seminorm of the sum
  everywhere on the real line by the weighted essential supremum of the coefficient seminorms.
* `Monotone.eLpNorm_sum_bSpline_smul_le` bounds the `Lᵖ` seminorm of the sum on `[t k, t n]`
  by the weighted coefficient seminorm for `1 ≤ p ≤ ∞`. For real coefficients this gives
  the upper bound in de Boor's stability theorem.
* `TauCeti.IsClamped.eLpNorm_sum_mul_bSpline_one` gives equality for clamped knots and
  nonnegative real coefficients at `p = 1`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993,
  Chapter 5, (4.8) and the upper bound of Theorem 4.2, pp. 145–146.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- The coefficient measure for the first `n` B-splines of degree `k`. For nondecreasing
knots each mass is the corresponding knot span divided by the order. For arbitrary knots
negative differences are truncated to zero. -/
noncomputable def coeffMeasure (t : ℕ → ℝ) (k n : ℕ) : Measure (Fin n) :=
  ∑ j : Fin n, ENNReal.ofReal ((t (j + k + 1) - t j) / (k + 1)) • Measure.dirac j

/-- The coefficient measure as a sum of weighted point masses. -/
theorem coeffMeasure_def (t : ℕ → ℝ) (k n : ℕ) :
    coeffMeasure t k n =
      ∑ j : Fin n, ENNReal.ofReal ((t (j + k + 1) - t j) / (k + 1)) • Measure.dirac j :=
  (rfl)

/-- The mass at an index is the positive part of its knot difference divided by the order. -/
@[simp] theorem coeffMeasure_singleton (t : ℕ → ℝ) (k : ℕ) {n : ℕ} (j : Fin n) :
    coeffMeasure t k n {j} = ENNReal.ofReal ((t (j + k + 1) - t j) / (k + 1)) := by
  rw [coeffMeasure_def, ← Measure.sum_fintype, Measure.sum_smul_dirac_singleton]

/-- An index has positive mass exactly when its last knot exceeds its first. -/
@[simp↓] theorem coeffMeasure_singleton_pos {t : ℕ → ℝ} {k n : ℕ} {j : Fin n} :
    0 < coeffMeasure t k n {j} ↔ t j < t (j + k + 1) := by
  rw [coeffMeasure_singleton, ENNReal.ofReal_pos, div_pos_iff_of_pos_right (by positivity),
    sub_pos]

instance (t : ℕ → ℝ) (k n : ℕ) : IsFiniteMeasure (coeffMeasure t k n) := by
  simp [isFiniteMeasure_iff, coeffMeasure_def, ENNReal.sum_lt_top]

end TauCeti

open TauCeti

variable {t : ℕ → ℝ} {k n : ℕ}

namespace Monotone

/-- For nondecreasing knots the integral over the real line of a nonnegative combination
of B-splines is the integral of the coefficients against the coefficient measure. -/
theorem lintegral_sum_bSpline_mul (ht : Monotone t) (k : ℕ) (c : Fin n → ℝ≥0∞) :
    (∫⁻ x, ∑ j : Fin n, ENNReal.ofReal (bSpline t k j x) * c j) =
      ∫⁻ j, c j ∂coeffMeasure t k n := by
  have hm (j : Fin n) : AEMeasurable (fun x => ENNReal.ofReal (bSpline t k j x)) volume := by
    fun_prop
  rw [lintegral_finsetSum' _ (fun j _ => (hm j).mul_const (c j)), lintegral_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lintegral_mul_const'' _ (hm j), ← ofReal_integral_eq_lintegral_ofReal
    (integrable_bSpline t k j) (Filter.Eventually.of_forall (bSpline_nonneg ht k j)),
    ht.integral_bSpline, coeffMeasure_singleton, mul_comm]

private theorem sum_ofReal_bSpline (ht : Monotone t) (k n : ℕ) (x : ℝ) :
    ∑ j : Fin n, ENNReal.ofReal (bSpline t k j x) =
      ENNReal.ofReal (∑ j ∈ Finset.range n, bSpline t k j x) := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun (j : Fin n) _ => bSpline_nonneg ht k j x),
    Fin.sum_univ_eq_sum_range (fun j => bSpline t k j x)]

variable {E : Type*} [SeminormedAddCommGroup E] [SMulZeroClass ℝ E] [IsBoundedSMul ℝ E]

private theorem eNorm_sum_bSpline_smul_le (ht : Monotone t) (k : ℕ) (c : Fin n → E) (x : ℝ) :
    ‖∑ j : Fin n, bSpline t k j x • c j‖ₑ ≤
      ∑ j : Fin n, ENNReal.ofReal (bSpline t k j x) * ‖c j‖ₑ := by
  refine eNorm_sum_le_of_le _ fun j _ => ?_
  rw [← Real.eNorm_of_nonneg (bSpline_nonneg ht k j x)]
  exact eNorm_smul_le

/-- For nondecreasing knots, the seminorm of `∑ j, bSpline t k j x • c j` is bounded at every
`x` by the weighted essential supremum of the coefficient seminorms. Terms at indices of
zero mass have seminorm zero and do not affect the bound. -/
theorem eNorm_sum_bSpline_smul_le_eLpNormEssSup (ht : Monotone t) (k : ℕ) (c : Fin n → E)
    (x : ℝ) :
    ‖∑ j : Fin n, bSpline t k j x • c j‖ₑ ≤ eLpNormEssSup c (coeffMeasure t k n) := by
  have hc := ae_iff_of_countable.mp (eNorm_ae_le_eLpNormEssSup c (coeffMeasure t k n))
  refine (eNorm_sum_bSpline_smul_le ht k c x).trans ?_
  calc
    _ ≤ ∑ j : Fin n, ENNReal.ofReal (bSpline t k j x) * eLpNormEssSup c (coeffMeasure t k n) := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases h : x ∈ Ico (t j) (t (j + k + 1))
      · exact mul_le_mul_right (hc j (coeffMeasure_singleton_pos.mpr (h.1.trans_lt h.2)).ne') _
      · simp [bSpline_eq_zero_of_notMem ht k j h]
    _ ≤ _ := by
      rw [← Finset.sum_mul, ht.sum_ofReal_bSpline]
      exact mul_le_of_le_one_left (by positivity) (ENNReal.ofReal_le_one.mpr
        (ht.sum_bSpline_le_one k n x))

/-- For nondecreasing knots and `1 ≤ p ≤ ∞`, the `Lᵖ` seminorm of
`x ↦ ∑ j, bSpline t k j x • c j` on `[t k, t n]` is at most the weighted `Lᵖ` seminorm of
`c`. For real coefficients with ordinary multiplication this bounds the spline norm. -/
theorem eLpNorm_sum_bSpline_smul_le (ht : Monotone t) (k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (c : Fin n → E) :
    eLpNorm (fun x => ∑ j : Fin n, bSpline t k j x • c j) p
        (volume.restrict (Icc (t k) (t n))) ≤ eLpNorm c p (coeffMeasure t k n) := by
  have hs : AEStronglyMeasurable (fun x => ∑ j : Fin n, bSpline t k j x • c j) volume := by
    fun_prop
  have hc : AEStronglyMeasurable c (coeffMeasure t k n) :=
    StronglyMeasurable.of_discrete.aestronglyMeasurable
  by_cases h : p = ∞
  · rw [h, eLpNorm_exponent_top hs.restrict, eLpNorm_exponent_top hc]
    apply eLpNormEssSup_le_of_ae_eNorm_bound
    exact Filter.Eventually.of_forall (ht.eNorm_sum_bSpline_smul_le_eLpNormEssSup k c)
  have hp₀ := zero_lt_one.trans_le hp
  have hp' : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono h hp
  rw [← Measure.restrict_congr_set Ico_ae_eq_Icc,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀.ne' h hs.restrict,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀.ne' h hc,
    ← ht.lintegral_sum_bSpline_mul]
  refine ENNReal.rpow_le_rpow (le_trans ?_ (setLIntegral_le_lintegral (Ico (t k) (t n)) _))
    (by positivity)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  refine (ENNReal.rpow_le_rpow (eNorm_sum_bSpline_smul_le ht k c x) (by positivity)).trans
    (ENNReal.rpow_arith_mean_le_arith_mean_rpow _ _ _ ?_ hp')
  rw [ht.sum_ofReal_bSpline, sum_bSpline_eq_one ht hx, ENNReal.ofReal_one]

end Monotone

namespace TauCeti

/-- For nonnegative coefficients and clamped knots, the spline and its coefficients have
equal `L¹` norms with respect to volume on the basic interval and the coefficient measure. -/
theorem IsClamped.eLpNorm_sum_mul_bSpline_one (ht : IsClamped t k n) {c : Fin n → ℝ}
    (hc : ∀ j, 0 ≤ c j) :
    eLpNorm (fun x => ∑ j : Fin n, c j * bSpline t k j x) 1
        (volume.restrict (Icc (t k) (t n))) = eLpNorm c 1 (coeffMeasure t k n) := by
  rw [eLpNorm_one_eq_lintegral_eNorm (by fun_prop),
    eLpNorm_one_eq_lintegral_eNorm StronglyMeasurable.of_discrete.aestronglyMeasurable,
    ← ht.monotone.lintegral_sum_bSpline_mul, ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ Icc (t k) (t n)
  · have h (j : Fin n) : 0 ≤ c j * bSpline t k j x :=
      mul_nonneg (hc j) (bSpline_nonneg ht.monotone k j x)
    rw [indicator_of_mem hx, Real.eNorm_of_nonneg (Finset.sum_nonneg fun j _ => h j),
      ENNReal.ofReal_sum_of_nonneg (fun j _ => h j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_mul (hc j), Real.eNorm_of_nonneg (hc j), mul_comm]
  · rw [indicator_of_notMem hx]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := mt (fun h => Ico_subset_Icc_self (ht.Ico_subset j.isLt h)) hx
    simp [bSpline_eq_zero_of_notMem ht.monotone k j hj]

end TauCeti

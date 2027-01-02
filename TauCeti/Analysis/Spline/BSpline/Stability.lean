/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Spline.BSpline.Integral
import TauCeti.Analysis.Spline.BSpline.DualFunctional
import TauCeti.MeasureTheory.Integral.Lebesgue.BiUnion

/-!
# Stability of the B-spline basis

For nondecreasing knots, `TauCeti.coeffMeasure` gives each index the integral of its
B-spline. A collapsed span has zero mass and its B-spline vanishes identically.

The bounds below apply to the weighted sum `∑ j, bSpline t k j x • c j`: the upper bounds in a
seminormed additive commutative group with bounded real scalar multiplication satisfying
`r • 0 = 0`, the lower bounds in a real seminormed space. For real coefficients with ordinary
multiplication, this sum is the spline `∑ j, c j * bSpline t k j x`.

* `Monotone.lintegral_sum_bSpline_mul` integrates a nonnegative combination over the real line.
* `Monotone.eNorm_sum_bSpline_smul_le_eLpNormEssSup` bounds the seminorm of the sum
  everywhere on the real line by the weighted essential supremum of the coefficient seminorms.
* `Monotone.eLpNorm_sum_bSpline_smul_le` bounds the `Lᵖ` seminorm of the sum on `[t k, t n]`
  by the weighted coefficient seminorm for `1 ≤ p ≤ ∞`. For real coefficients this gives
  the upper bound in de Boor's stability theorem.
* `TauCeti.IsClamped.eLpNorm_sum_mul_bSpline_one` gives equality for clamped knots and
  nonnegative real coefficients at `p = 1`.
* `Monotone.eLpNorm_coeffMeasure_le_mul_eLpNorm_of_eNorm_le` turns local bounds
  `‖c j‖ₑ ≤ C h_j^(-1/p) ‖F‖_{Lᵖ[t j, t (j+k+1)]}` on the coefficients into the bound
  `C ‖F‖_{Lᵖ[t 0, t (n+k)]}` on their weighted seminorm, each point lying in at most `k + 1`
  of the half-open knot spans `[t j, t (j+k+1))`.
* `Monotone.eLpNorm_le_mul_eLpNorm_sum_bSpline_smul` bounds the weighted coefficient seminorm
  by `(2k+3) 9^k` times the `Lᵖ` seminorm of the sum on `[t 0, t (n+k)]`, which contains the
  supports, for `1 ≤ p ≤ ∞`: the previous bound for the local coefficient bound
  `Monotone.eNorm_coeff_le_eLpNorm`.
* `Monotone.eLpNorm_sum_bSpline_smul_le_mul_eLpNorm`: if the coefficients satisfy such local
  bounds by a function `F`, then the sum has `Lᵖ` seminorm on `[t k, t n]` at most `C` times that
  of `F` on `[t 0, t (n+k)]`, for `1 ≤ p ≤ ∞`. `Monotone.eLpNorm_sum_mul_bSpline_le_mul_eLpNorm`
  is the case of real splines `∑_{j<n} a j N_j`, which bounds quasi-interpolants.
* `TauCeti.IsClamped.eLpNorm_le_mul_eLpNorm_sum_bSpline_smul` is the bound of
  `Monotone.eLpNorm_le_mul_eLpNorm_sum_bSpline_smul` on `[t k, t n]` for clamped knots, the lower
  bound in de Boor's stability theorem.
* `TauCeti.bSpline_stability` states both bounds for real coefficients and clamped knots, with a
  constant depending only on the degree.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993,
  Chapter 5, (4.8)-(4.9) and Theorem 4.2, pp. 145–146.
* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press, 2007,
  Theorem 4.42, (4.99), p. 148, for `p = ∞`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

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

namespace Monotone

variable {ε ε' : Type*} [TopologicalSpace ε] [ContinuousENorm ε] [TopologicalSpace ε']
  [ContinuousENorm ε']

/-- The `p`-th power of a local bound `‖a‖ₑ ≤ C h^(-1/p) ‖F‖_p`, with `h = t (j+k+1) - t j` and
the `Lᵖ` seminorm on `[t j, t (j+k+1)]`, weighted by the mass of the index `j`, for
every `p`. The knot span cancels against the mass. For `p = 0` and `p = ∞` both sides are the
mass, since `p.toReal = 0`. -/
private theorem rpow_eNorm_mul_coeffMeasure_le (k : ℕ) {p : ℝ≥0∞} {C : ℝ≥0∞}
    (j : Fin n) {a : ε} {F : ℝ → ε'}
    (hF : AEStronglyMeasurable F (volume.restrict (Icc (t j) (t (j + k + 1)))))
    (hb : t j < t (j + k + 1) → ‖a‖ₑ ≤
      C * ENNReal.ofReal (t (j + k + 1) - t j) ^ (-(p.toReal)⁻¹) *
        eLpNorm F p (volume.restrict (Icc (t j) (t (j + k + 1))))) :
    ‖a‖ₑ ^ p.toReal * coeffMeasure t k n {j} ≤
      C ^ p.toReal / (k + 1) * ∫⁻ x in Ico (t j) (t (j + k + 1)), ‖F x‖ₑ ^ p.toReal := by
  rw [coeffMeasure_singleton, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rcases (ENNReal.toReal_nonneg (a := p)).eq_or_lt with hq | hq
  · simp only [← hq, ENNReal.rpow_zero, one_mul, setLIntegral_one, Real.volume_Ico]
    rw [one_div, ENNReal.div_eq_inv_mul]
  have hp₀ : p ≠ 0 := (ENNReal.toReal_pos_iff.1 hq).1.ne'
  have hp' : p ≠ ∞ := (ENNReal.toReal_pos_iff.1 hq).2.ne
  by_cases hpos : t j < t (j + k + 1)
  · set H := ENNReal.ofReal (t (j + k + 1) - t j)
    set I := ∫⁻ x in Ico (t j) (t (j + k + 1)), ‖F x‖ₑ ^ p.toReal
    have hH : H ≠ 0 := (ENNReal.ofReal_pos.2 (sub_pos.2 hpos)).ne'
    have hb := hb hpos
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp' hF,
      ← Measure.restrict_congr_set Ico_ae_eq_Icc] at hb
    -- Raising `hb` to the power `p` turns `H ^ (-1/p)` into `H⁻¹` and the root into `I`.
    have hb' : ‖a‖ₑ ^ p.toReal ≤ C ^ p.toReal * H⁻¹ * I := by
      refine (ENNReal.rpow_le_rpow hb hq.le).trans_eq ?_
      simp only [H, I, ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, neg_mul, one_div,
        inv_mul_cancel₀ hq.ne', ENNReal.rpow_neg_one, ENNReal.rpow_one]
    refine (mul_le_mul_left hb' _).trans_eq ?_
    calc _ = C ^ p.toReal / (k + 1) * I * (H⁻¹ * H) := by
          simp only [div_eq_mul_inv]
          ring
      _ = _ := by rw [ENNReal.inv_mul_cancel hH ENNReal.ofReal_ne_top, mul_one]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 (not_lt.1 hpos))]
    simp

/-- **Weighted coefficient norms from local bounds.** For nondecreasing knots and every `p`,
let the seminorm of each coefficient `c j` with `t j < t (j+k+1)` be at most
`C h_j^(-1/p) ‖F‖_p`, with `h_j = t (j+k+1) - t j` and the `Lᵖ` seminorm on `[t j, t (j+k+1)]`.
Then the `coeffMeasure`-weighted `Lᵖ` seminorm of `c` is at most `C ‖F‖_p`, with the `Lᵖ`
seminorm on `[t 0, t (n+k)]`, which contains the supports of the B-splines. Each point lies in
at most `k + 1` of the half-open knot spans `[t j, t (j+k+1))`, which cancels against the order
`k + 1` in the masses. Degenerate B-splines carry no mass and need no bound. -/
theorem eLpNorm_coeffMeasure_le_mul_eLpNorm_of_eNorm_le (ht : Monotone t) (k : ℕ) {p : ℝ≥0∞}
    {C : ℝ≥0∞} (c : Fin n → ε) (F : ℝ → ε')
    (hc : ∀ j : Fin n, t j < t (j + k + 1) → ‖c j‖ₑ ≤
      C * ENNReal.ofReal (t (j + k + 1) - t j) ^ (-(p.toReal)⁻¹) *
        eLpNorm F p (volume.restrict (Icc (t j) (t (j + k + 1))))) :
    eLpNorm c p (coeffMeasure t k n) ≤
      C * eLpNorm F p (volume.restrict (Icc (t 0) (t (n + k)))) := by
  have hsub (j : Fin n) : Icc (t j) (t (j + k + 1)) ⊆ Icc (t 0) (t (n + k)) :=
    Icc_subset_Icc (ht (Nat.zero_le _)) (ht (by omega))
  have hcm : AEStronglyMeasurable c (coeffMeasure t k n) :=
    StronglyMeasurable.of_discrete.aestronglyMeasurable
  rcases eq_or_ne p 0 with rfl | hp₀
  · rw [eLpNorm_exponent_zero hcm]
    exact zero_le
  by_cases hp' : p = ∞
  · subst hp'
    rw [eLpNorm_exponent_top hcm]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_iff_of_countable.2 fun j hj ↦ ?_)
    have hpos : t j < t (j + k + 1) := coeffMeasure_singleton_pos.1 (pos_iff_ne_zero.2 hj)
    refine (hc j hpos).trans ?_
    simp only [ENNReal.toReal_top, inv_zero, neg_zero, ENNReal.rpow_zero, mul_one]
    exact mul_le_mul_right (eLpNorm_mono_measure F (Measure.restrict_mono (hsub j) le_rfl)) _
  -- A function that is not a.e. strongly measurable has infinite seminorm; for `C = 0` the
  -- coefficients of positive mass vanish.
  by_cases hF : AEStronglyMeasurable F (volume.restrict (Icc (t 0) (t (n + k))))
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hF]
    rcases eq_or_ne C 0 with rfl | hC
    · refine (eLpNorm_mono_eNorm_ae (g := fun _ ↦ (0 : ℝ)) hcm
        (ae_iff_of_countable.2 fun j hj ↦ ?_)).trans (by simp)
      simpa using hc j (coeffMeasure_singleton_pos.1 (pos_iff_ne_zero.2 hj))
    · rw [ENNReal.mul_top hC]
      exact le_top
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp'
  set g : ℝ → ℝ≥0∞ := fun x ↦ ‖F x‖ₑ ^ p.toReal
  have key : ∫⁻ j, ‖c j‖ₑ ^ p.toReal ∂coeffMeasure t k n ≤
      C ^ p.toReal * ∫⁻ x in Icc (t 0) (t (n + k)), g x := by
    rw [lintegral_fintype]
    calc _ ≤ ∑ j : Fin n, C ^ p.toReal / (k + 1) * ∫⁻ x in Ico (t j) (t (j + k + 1)), g x :=
          Finset.sum_le_sum fun j _ ↦ rpow_eNorm_mul_coeffMeasure_le k j
            (hF.mono_measure (Measure.restrict_mono (hsub j) le_rfl)) (hc j)
      _ ≤ C ^ p.toReal / (k + 1) * ((k + 1) * ∫⁻ x in Icc (t 0) (t (n + k)), g x) := by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
            (fun j ↦ ∫⁻ x in Ico (t j) (t (j + k + 1)), g x)]
          gcongr
          exact (ht.sum_setLIntegral_Ico_le k n g).trans
            (by gcongr; exact Ico_subset_Icc_self)
      _ = _ := by rw [← mul_assoc, ENNReal.div_mul_cancel (by positivity) (by simp)]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp' hcm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp' hF]
  calc _ ≤ (C ^ p.toReal * ∫⁻ x in Icc (t 0) (t (n + k)), g x) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow key (by positivity)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- **`Lᵖ` bound for splines with locally bounded coefficients.** For nondecreasing knots and
`1 ≤ p ≤ ∞`, let the seminorm of each coefficient `c j` with `t j < t (j+k+1)` be at most
`C h_j^(-1/p) ‖F‖_p`, with `h_j = t (j+k+1) - t j` and the `Lᵖ` seminorm on `[t j, t (j+k+1)]`.
Then `x ↦ ∑ j, bSpline t k j x • c j` has `Lᵖ` seminorm on `[t k, t n]` at most `C ‖F‖_p`, with
the `Lᵖ` seminorm on `[t 0, t (n+k)]`. -/
theorem eLpNorm_sum_bSpline_smul_le_mul_eLpNorm {E : Type*} [SeminormedAddCommGroup E]
    [SMulZeroClass ℝ E] [IsBoundedSMul ℝ E] (ht : Monotone t) (k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {C : ℝ≥0∞} (c : Fin n → E) (F : ℝ → ε')
    (hc : ∀ j : Fin n, t j < t (j + k + 1) → ‖c j‖ₑ ≤
      C * ENNReal.ofReal (t (j + k + 1) - t j) ^ (-(p.toReal)⁻¹) *
        eLpNorm F p (volume.restrict (Icc (t j) (t (j + k + 1))))) :
    eLpNorm (fun x ↦ ∑ j : Fin n, bSpline t k j x • c j) p
        (volume.restrict (Icc (t k) (t n))) ≤
      C * eLpNorm F p (volume.restrict (Icc (t 0) (t (n + k)))) :=
  (ht.eLpNorm_sum_bSpline_smul_le k hp c).trans
    (ht.eLpNorm_coeffMeasure_le_mul_eLpNorm_of_eNorm_le k c F hc)

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lower stability bound for B-splines.** For nondecreasing knots and `1 ≤ p ≤ ∞`, the
weighted `Lᵖ` seminorm of the coefficients is at most `(2k+3) 9^k` times the `Lᵖ` seminorm of
`x ↦ ∑ j, bSpline t k j x • c j` on `[t 0, t (n+k)]`, which contains the supports of the
B-splines. Degenerate B-splines carry no mass and need no hypothesis. -/
theorem eLpNorm_le_mul_eLpNorm_sum_bSpline_smul (ht : Monotone t) (k : ℕ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (c : Fin n → E) :
    eLpNorm c p (coeffMeasure t k n) ≤ ((2 * k + 3) * 9 ^ k : ℝ≥0∞) *
      eLpNorm (fun x ↦ ∑ j : Fin n, bSpline t k j x • c j) p
        (volume.restrict (Icc (t 0) (t (n + k)))) :=
  ht.eLpNorm_coeffMeasure_le_mul_eLpNorm_of_eNorm_le k c _ fun _ hj ↦
    ht.eNorm_coeff_le_eLpNorm k hp c hj

/-- `Monotone.eLpNorm_sum_bSpline_smul_le_mul_eLpNorm` for real splines. For nondecreasing knots and
`1 ≤ p ≤ ∞`, let each coefficient `a j`, `j < n`, with `t j < t (j+k+1)` satisfy
`|a j| ≤ C h_j^(-1/p) ‖f‖_p`, with `h_j = t (j+k+1) - t j` and the `Lᵖ` seminorm on
`[t j, t (j+k+1)]`. Then the spline `∑_{j<n} a j N_j` has `Lᵖ` seminorm on `[t k, t n]` at most
`C ‖f‖_p`, with the `Lᵖ` seminorm on `[t 0, t (n+k)]`. For `a j = L j f` with the functionals of
`TauCeti.exists_quasiInterpolant`, this bounds the quasi-interpolant `Q f` by `C ‖f‖_p`. -/
theorem eLpNorm_sum_mul_bSpline_le_mul_eLpNorm (ht : Monotone t) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {C : ℝ≥0∞} {a : ℕ → ℝ} (f : ℝ → ℝ)
    (ha : ∀ j < n, t j < t (j + k + 1) → ENNReal.ofReal |a j| ≤
      C * ENNReal.ofReal (t (j + k + 1) - t j) ^ (-(p.toReal)⁻¹) *
        eLpNorm f p (volume.restrict (Icc (t j) (t (j + k + 1))))) :
    eLpNorm (fun x ↦ ∑ j ∈ Finset.range n, a j * bSpline t k j x) p
        (volume.restrict (Icc (t k) (t n))) ≤
      C * eLpNorm f p (volume.restrict (Icc (t 0) (t (n + k)))) := by
  have hsum : (fun x ↦ ∑ j ∈ Finset.range n, a j * bSpline t k j x) =
      fun x ↦ ∑ j : Fin n, bSpline t k j x • a j := by
    ext x
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ a j * bSpline t k j x)]
    simp only [smul_eq_mul, mul_comm]
  rw [hsum]
  exact ht.eLpNorm_sum_bSpline_smul_le_mul_eLpNorm k hp _ f fun j hj ↦ by
    simpa only [Real.eNorm_eq_ofReal_abs] using ha j j.isLt hj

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

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lower stability bound for clamped knots.** For knots clamped on `[t k, t n]` and
`1 ≤ p ≤ ∞`, the weighted `Lᵖ` seminorm of the coefficients is at most `(2k+3) 9^k` times the
`Lᵖ` seminorm of `x ↦ ∑ j, bSpline t k j x • c j` on `[t k, t n]`. -/
theorem IsClamped.eLpNorm_le_mul_eLpNorm_sum_bSpline_smul (ht : IsClamped t k n) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (c : Fin n → E) :
    eLpNorm c p (coeffMeasure t k n) ≤ ((2 * k + 3) * 9 ^ k : ℝ≥0∞) *
      eLpNorm (fun x ↦ ∑ j : Fin n, bSpline t k j x • c j) p
        (volume.restrict (Icc (t k) (t n))) := by
  simpa only [ht.left 0 (Nat.zero_le k), ht.right (n + k) (by omega) le_rfl] using
    ht.monotone.eLpNorm_le_mul_eLpNorm_sum_bSpline_smul k hp c

/-- **de Boor's stability of the B-spline basis.** For every degree `k` there is a constant `D`
such that for knots clamped on `[t k, t n]`, `1 ≤ p ≤ ∞` and real coefficients `c`, the `Lᵖ`
norm of `∑ j, c j * bSpline t k j x` on `[t k, t n]` is at most the `Lᵖ` norm of `c` for
`coeffMeasure t k n`, which is at most `D` times the former. One can take `D = (2k+3) 9^k`. -/
theorem bSpline_stability (k : ℕ) :
    ∃ D : ℝ≥0, ∀ (t : ℕ → ℝ) (n : ℕ), IsClamped t k n →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ c : Fin n → ℝ,
        eLpNorm (fun x ↦ ∑ j : Fin n, c j * bSpline t k j x) p
            (volume.restrict (Icc (t k) (t n))) ≤ eLpNorm c p (coeffMeasure t k n) ∧
          eLpNorm c p (coeffMeasure t k n) ≤
            D * eLpNorm (fun x ↦ ∑ j : Fin n, c j * bSpline t k j x) p
              (volume.restrict (Icc (t k) (t n))) := by
  refine ⟨(2 * k + 3) * 9 ^ k, fun t n ht p hp c ↦ ?_⟩
  have hs : (fun x ↦ ∑ j : Fin n, c j * bSpline t k j x) =
      fun x ↦ ∑ j : Fin n, bSpline t k j x • c j := by
    simp only [smul_eq_mul, mul_comm]
  rw [hs]
  refine ⟨ht.monotone.eLpNorm_sum_bSpline_smul_le k hp c, ?_⟩
  push_cast
  exact ht.eLpNorm_le_mul_eLpNorm_sum_bSpline_smul hp c

end TauCeti

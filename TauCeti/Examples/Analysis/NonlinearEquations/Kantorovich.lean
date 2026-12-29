/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NonlinearEquations.Kantorovich
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Examples: the Newton–Kantorovich theorem

This file checks the hypotheses and the constants of the Newton–Kantorovich theorems
`TauCeti.newtonSeq_kantorovich` and `TauCeti.newtonSeq_kantorovich_quadratic` on two examples.

The first is the scalar majorant `p(t) = L t² / 2 - t + b` (`majorant`), with `x₀ = 0` and
`A = p'(0) = -1`. Its Newton map is `t ↦ t - p t / (L t - 1)` at every `t` (`newtonMap_majorant`).
For `L ≠ 0` this includes the critical point `1 / L`, which it fixes.

* For `0 < L`, `0 < b` and `2 b L ≤ 1` the majorant satisfies the hypotheses of the theorem with
  these `L` and `b`, and its Newton iterates converge to its smaller root `kantorovichRadius L b`,
  their error at least halving at every step (`newtonSeq_majorant_kantorovich`).
* For `2 b L < 1` they also satisfy the quadratic bound of `TauCeti.newtonSeq_kantorovich_quadratic`
  (`newtonSeq_majorant_kantorovich_quadratic`). One Newton step maps the error `r - t` to exactly
  `L (r - t)² / (2 (1 - L t))` (`kantorovichRadius_sub_newtonMap_majorant`), so the quotient of
  each error by the square of the previous one tends to `L / (2 √(1 - 2 b L))`, and the constant
  of the quadratic theorem cannot be lowered
  (`tendsto_kantorovichRadius_sub_newtonSeq_majorant_div_sq`). For `L = 1` and `b = 2 / 5` the
  radii are `1 ∓ √5 / 5 ≈ 0.55279, 1.44721` and the constant is `√5 / 2 ≈ 1.11803`
  (`kantorovich_constants_bounds_one_two_fifths`); from `0` the iterates begin
  `2 / 5, 8 / 15, 58 / 105, 2728 / 4935` (`newtonSeq_majorant_two_fifths`) and satisfy both
  bounds (`newtonSeq_majorant_two_fifths_le`).
* At `2 b L = 1` the Newton map is `t ↦ (t + 1 / L) / 2`, so the error halves exactly at every
  step (`kantorovichRadius_sub_newtonSeq_majorant`). The factor `1 / 2` of
  `TauCeti.newtonSeq_kantorovich` is attained, and no quadratic bound holds
  (`not_exists_quadratic_bound_newtonSeq_majorant`), so the quadratic theorem needs `2 b L < 1`.
* For `2 b L > 1` the majorant has no real root, and its Newton iterates do not converge unless
  one of them is `1 / L` (`not_tendsto_newtonSeq_majorant`). For `L = 1` and `b = 3 / 5`, from `0`
  they begin `3 / 5, 21 / 20, -39 / 40` and never reach `1`, so they do not converge
  (`not_tendsto_newtonSeq_majorant_three_fifths`). The hypothesis `2 b L ≤ 1` cannot be dropped.

The second is the map `planeMap x = (x₀² - x₁ - 1 / 10, x₁² - x₀ - 1 / 20)` on `Fin 2 → ℝ`, whose
norm is the sup norm. Here `A = f'(0)` swaps the coordinates and changes their signs, the
Lipschitz constant of `A⁻¹ ∘ f'` is `L = 2` and `‖A⁻¹ f(0)‖ = 1 / 10 = b`. So `2 b L = 2 / 5`, and
`planeMap_kantorovich` gives a zero within `(1 - √(3 / 5)) / 2 ≈ 0.1127` of `0`, the limit of the
Newton iterates with a quadratic rate, and the only zero within `(1 + √(3 / 5)) / 2 ≈ 0.8873`.

All declarations are in the namespace `TauCeti.Examples.Kantorovich`.

## References

* O. P. Ferreira and B. F. Svaiter, *Kantorovich's Theorem on Newton's Method*,
  arXiv:1209.5704v1, Theorem 1, p. 2.
-/

public section

open ContinuousLinearMap Filter Metric Set
open scoped Topology

namespace TauCeti.Examples.Kantorovich

/-! ### The scalar majorant -/

/-- The quadratic majorant `L t² / 2 - t + b` of the Newton–Kantorovich theorem. -/
noncomputable def majorant (L b t : ℝ) : ℝ :=
  L / 2 * t ^ 2 - t + b

/-- The formula for the majorant. -/
theorem majorant_def (L b t : ℝ) : majorant L b t = L / 2 * t ^ 2 - t + b :=
  majorant.eq_def L b t

variable {L b : ℝ}

/-- The derivative of the majorant `L t² / 2 - t + b` at `t` is multiplication by `L t - 1`. -/
theorem hasFDerivAt_majorant (L b t : ℝ) :
    HasFDerivAt (majorant L b)
      ((L * t - 1) • ContinuousLinearMap.id ℝ ℝ) t := by
  have h : HasDerivAt (majorant L b) (L * t - 1) t := by
    simp only [funext (majorant_def L b)]
    convert (hasDerivAt_add_const_iff b).2
      (((hasDerivAt_pow 2 t).const_mul (L / 2)).sub (hasDerivAt_id' t)) using 1
    push_cast
    ring
  convert h.hasFDerivAt using 1
  ext
  simp

/-- The Newton map of the majorant, at every point. For `L ≠ 0`, at the critical point `1 / L`
both sides are the point itself. -/
theorem newtonMap_majorant (L b t : ℝ) :
    newtonMap (majorant L b) t = t - majorant L b t / (L * t - 1) := by
  rw [newtonMap_def, (hasFDerivAt_majorant L b t).fderiv, inverse_smul, inverse_id]
  simp [div_eq_inv_mul]

/-- The derivative of the majorant at `0` is the continuous linear equivalence `-1`. -/
private theorem majorant_deriv_zero :
    (L * 0 - 1) • ContinuousLinearMap.id ℝ ℝ =
      ((ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) := by
  ext; simp

/-- The Lipschitz hypothesis of the Newton–Kantorovich theorems for the majorant, with
`A = -1`. -/
private theorem norm_neg_symm_comp_majorant_deriv_sub_le (hL : 0 < L) (x y : ℝ) :
    ‖((ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).symm : ℝ →L[ℝ] ℝ) ∘L
      ((L * y - 1) • ContinuousLinearMap.id ℝ ℝ - (L * x - 1) • ContinuousLinearMap.id ℝ ℝ)‖ ≤
      L * ‖x - y‖ := by
  refine opNorm_le_bound _ (by positivity) fun v ↦ le_of_eq ?_
  have hfac : -((L * y - 1) * v) + (L * x - 1) * v = L * (x - y) * v := by ring
  simp [hfac, Real.norm_eq_abs, abs_of_pos hL]

/-- The residual hypothesis of the Newton–Kantorovich theorems for the majorant at `0`, with
`A = -1`. -/
private theorem norm_neg_symm_majorant_zero_le (hb : 0 ≤ b) :
    ‖(ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).symm (majorant L b 0)‖ ≤ b := by
  simp [majorant_def, abs_of_nonneg hb]

/-- The Kantorovich radius lies in the closed ball about `0` of that radius, and is a zero of the
majorant. So any zero found by the Newton–Kantorovich theorems that is unique in that ball is the
Kantorovich radius. -/
private theorem eq_kantorovichRadius_of_forall (hL : 0 < L) (hb : 0 ≤ b) (hbL : 2 * b * L ≤ 1)
    {xStar : ℝ} (huniq : ∀ z ∈ closedBall (0 : ℝ) (kantorovichRadius L b),
      majorant L b z = 0 → z = xStar) :
    xStar = kantorovichRadius L b := by
  have hr := kantorovichRadius_nonneg (L := L) hb
  exact (huniq (kantorovichRadius L b)
    (by rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hr])
    ((majorant_def L b _).trans (majorant_kantorovichRadius_eq_zero hL.ne' hbL))).symm

/-- The majorant satisfies the hypotheses of `TauCeti.newtonSeq_kantorovich` on `C = univ` with
`x₀ = 0` and `A = -1`, so for `0 < L`, `0 < b` and `2 b L ≤ 1` its Newton iterates from `0` stay
in the open ball of radius `r = kantorovichRadius L b`, converge to `r`, and their distance to `r`
at least halves at every step. -/
theorem newtonSeq_majorant_kantorovich (hL : 0 < L) (hb : 0 < b) (hbL : 2 * b * L ≤ 1) :
    (∀ k, newtonSeq (majorant L b) 0 k ∈ ball 0 (kantorovichRadius L b)) ∧
      Tendsto (newtonSeq (majorant L b) 0) atTop (𝓝 (kantorovichRadius L b)) ∧
      ∀ k, |kantorovichRadius L b - newtonSeq (majorant L b) 0 (k + 1)| ≤
        |kantorovichRadius L b - newtonSeq (majorant L b) 0 k| / 2 := by
  obtain ⟨hmem, xStar, -, -, ht, huniq, hhalf⟩ := newtonSeq_kantorovich
    (fun t _ ↦ hasFDerivAt_majorant L b t)
    (fun t _ ↦ (hasFDerivAt_majorant L b t).continuousAt.continuousWithinAt) majorant_deriv_zero
    (fun x _ y _ ↦ norm_neg_symm_comp_majorant_deriv_sub_le hL x y) hL.ne'
    (norm_neg_symm_majorant_zero_le hb.le) (subset_univ _) hb.ne' hbL
  obtain rfl := eq_kantorovichRadius_of_forall hL hb.le hbL huniq
  exact ⟨hmem, ht, fun k ↦ by simpa only [Real.norm_eq_abs] using hhalf k⟩

/-! ### A simple root: `2 b L < 1` -/

/-- The error of one Newton step on the majorant, exactly: for `r = kantorovichRadius L b` and
`L t ≠ 1`, `r - N(t) = L (r - t)² / (2 (1 - L t))`. -/
theorem kantorovichRadius_sub_newtonMap_majorant (hL : L ≠ 0) (hbL : 2 * b * L ≤ 1) {t : ℝ}
    (ht : L * t ≠ 1) :
    kantorovichRadius L b - newtonMap (majorant L b) t =
      L * (kantorovichRadius L b - t) ^ 2 / (2 * (1 - L * t)) := by
  have h0 := majorant_kantorovichRadius_eq_zero hL hbL
  have hq := div_mul_cancel₀ (majorant L b t) (sub_ne_zero.mpr ht)
  rw [newtonMap_majorant, eq_div_iff (mul_ne_zero two_ne_zero (sub_ne_zero.mpr ht.symm))]
  rw [majorant_def] at hq ⊢
  linear_combination (-2) * hq - 2 * h0

/-- For `0 < L`, `0 < b` and `2 b L < 1` the majorant satisfies the hypotheses of
`TauCeti.newtonSeq_kantorovich_quadratic` with `x₀ = 0` and `A = -1`, so the distance of its
Newton iterates from `0` to `r = kantorovichRadius L b` satisfies
`|r - t_(k+1)| ≤ L / (2 √(1 - 2 b L)) |r - t_k|²`. -/
theorem newtonSeq_majorant_kantorovich_quadratic (hL : 0 < L) (hb : 0 < b)
    (hbL : 2 * b * L < 1) (k : ℕ) :
    |kantorovichRadius L b - newtonSeq (majorant L b) 0 (k + 1)| ≤
      L / (2 * √(1 - 2 * b * L)) * |kantorovichRadius L b - newtonSeq (majorant L b) 0 k| ^ 2 := by
  obtain ⟨xStar, -, -, -, hrate, huniq⟩ := newtonSeq_kantorovich_quadratic
    (fun t _ ↦ hasFDerivAt_majorant L b t)
    (fun t _ ↦ (hasFDerivAt_majorant L b t).continuousAt.continuousWithinAt) majorant_deriv_zero
    (fun x _ y _ ↦ norm_neg_symm_comp_majorant_deriv_sub_le hL x y) hL.ne'
    (norm_neg_symm_majorant_zero_le hb.le) (subset_univ _) hbL
  obtain rfl := eq_kantorovichRadius_of_forall hL hb.le hbL.le fun z hz hfz ↦
    huniq _ (kantorovichRadius_lt_kantorovichOuterRadius hL hbL) (subset_univ _) z hz hfz
  simpa only [Real.norm_eq_abs] using hrate k

/-- For `0 < L`, `0 < b` and `2 b L < 1` the constant `L / (2 √(1 - 2 b L))` of
`TauCeti.newtonSeq_kantorovich_quadratic` cannot be lowered: for the Newton iterates `t_k` of the
majorant from `0` and `r = kantorovichRadius L b`, the quotient `(r - t_(k+1)) / (r - t_k)²`
tends to it. -/
theorem tendsto_kantorovichRadius_sub_newtonSeq_majorant_div_sq (hL : 0 < L) (hb : 0 < b)
    (hbL : 2 * b * L < 1) :
    Tendsto (fun k ↦ (kantorovichRadius L b - newtonSeq (majorant L b) 0 (k + 1)) /
        (kantorovichRadius L b - newtonSeq (majorant L b) 0 k) ^ 2) atTop
      (𝓝 (L / (2 * √(1 - 2 * b * L)))) := by
  obtain ⟨hmem, ht, -⟩ := newtonSeq_majorant_kantorovich hL hb hbL.le
  have hlt (k : ℕ) : newtonSeq (majorant L b) 0 k < kantorovichRadius L b := by
    have := hmem k
    rw [mem_ball, Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hLt (k : ℕ) : L * newtonSeq (majorant L b) 0 k < 1 :=
    (mul_lt_mul_of_pos_left (hlt k) hL).trans_le (mul_kantorovichRadius_le_one L b)
  have heq : (fun k ↦ (kantorovichRadius L b - newtonSeq (majorant L b) 0 (k + 1)) /
      (kantorovichRadius L b - newtonSeq (majorant L b) 0 k) ^ 2) =
      fun k ↦ L / (2 * (1 - L * newtonSeq (majorant L b) 0 k)) := by
    funext k
    rw [newtonSeq_succ, kantorovichRadius_sub_newtonMap_majorant hL.ne' hbL.le (hLt k).ne]
    field_simp [(sub_pos.mpr (hlt k)).ne', (sub_pos.mpr (hLt k)).ne']
  rw [heq, ← one_sub_mul_kantorovichRadius]
  refine tendsto_const_nhds.div (tendsto_const_nhds.mul (tendsto_const_nhds.sub
    (tendsto_const_nhds.mul ht))) ?_
  rw [one_sub_mul_kantorovichRadius]
  positivity

/-- The discriminant term for `L = 1` and `b = 2 / 5`: `√(1 - 2 b L) = √(1 / 5) = √5 / 5`. -/
private theorem sqrt_one_sub_four_fifths : √(1 - 2 * (2 / 5 : ℝ) * 1) = √5 / 5 := by
  rw [show 1 - 2 * (2 / 5 : ℝ) * 1 = (√5 / 5) ^ 2 by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]
  exact Real.sqrt_sq (by positivity)

/-- With `L = 1` and `b = 2 / 5`, so that `2 b L = 4 / 5`, the Kantorovich radius is
`1 - √5 / 5 ≈ 0.55279`. -/
theorem kantorovichRadius_one_two_fifths : kantorovichRadius 1 (2 / 5) = 1 - √5 / 5 := by
  rw [kantorovichRadius_def, sqrt_one_sub_four_fifths]
  ring

/-- With `L = 1` and `b = 2 / 5` the outer Kantorovich radius is `1 + √5 / 5 ≈ 1.44721`. -/
theorem kantorovichOuterRadius_one_two_fifths :
    kantorovichOuterRadius 1 (2 / 5) = 1 + √5 / 5 := by
  rw [kantorovichOuterRadius_def, sqrt_one_sub_four_fifths]
  ring

/-- With `L = 1` and `b = 2 / 5` the constant of `TauCeti.newtonSeq_kantorovich_quadratic` is
`1 / (2 √(1 / 5)) = √5 / 2 ≈ 1.11803`. -/
theorem div_two_mul_sqrt_one_two_fifths :
    (1 : ℝ) / (2 * √(1 - 2 * (2 / 5) * 1)) = √5 / 2 := by
  rw [sqrt_one_sub_four_fifths]
  field_simp
  rw [Real.sq_sqrt (by norm_num)]

/-- Decimal bounds for the constants with `L = 1` and `b = 2 / 5`: the radii are
`≈ 0.552786` and `≈ 1.447214` and the quadratic constant is `≈ 1.118034`. -/
theorem kantorovich_constants_bounds_one_two_fifths :
    0.552786 < kantorovichRadius 1 (2 / 5) ∧ kantorovichRadius 1 (2 / 5) < 0.552787 ∧
      1.447213 < kantorovichOuterRadius 1 (2 / 5) ∧
      kantorovichOuterRadius 1 (2 / 5) < 1.447214 ∧
      1.118033 < (1 : ℝ) / (2 * √(1 - 2 * (2 / 5) * 1)) ∧
      (1 : ℝ) / (2 * √(1 - 2 * (2 / 5) * 1)) < 1.118034 := by
  have h1 : (2.236067 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √5 < (2.236068 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [kantorovichRadius_one_two_fifths, kantorovichOuterRadius_one_two_fifths,
    div_two_mul_sqrt_one_two_fifths]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- With `L = 1` and `b = 2 / 5` the Newton iterates of the majorant from `0` begin
`2 / 5, 8 / 15, 58 / 105, 2728 / 4935`, that is `0.4, 0.53333…, 0.55238…, 0.552786…`. -/
theorem newtonSeq_majorant_two_fifths :
    newtonSeq (majorant 1 (2 / 5)) 0 1 = 2 / 5 ∧
      newtonSeq (majorant 1 (2 / 5)) 0 2 = 8 / 15 ∧
      newtonSeq (majorant 1 (2 / 5)) 0 3 = 58 / 105 ∧
      newtonSeq (majorant 1 (2 / 5)) 0 4 = 2728 / 4935 := by
  simp only [newtonSeq_succ, newtonSeq_zero, newtonMap_majorant, majorant_def]
  norm_num

/-- With `L = 1` and `b = 2 / 5` the Newton iterates `t_k` of the majorant from `0` satisfy both
the quadratic bound `|r - t_(k+1)| ≤ (√5 / 2) |r - t_k|²` of
`TauCeti.newtonSeq_kantorovich_quadratic` and the halving `|r - t_(k+1)| ≤ |r - t_k| / 2` of
`TauCeti.newtonSeq_kantorovich`, for the Kantorovich radius `r = 1 - √5 / 5`. -/
theorem newtonSeq_majorant_two_fifths_le (k : ℕ) :
    |1 - √5 / 5 - newtonSeq (majorant 1 (2 / 5)) 0 (k + 1)| ≤
        √5 / 2 * |1 - √5 / 5 - newtonSeq (majorant 1 (2 / 5)) 0 k| ^ 2 ∧
      |1 - √5 / 5 - newtonSeq (majorant 1 (2 / 5)) 0 (k + 1)| ≤
        |1 - √5 / 5 - newtonSeq (majorant 1 (2 / 5)) 0 k| / 2 := by
  have hq := newtonSeq_majorant_kantorovich_quadratic (L := 1) (b := 2 / 5) one_pos
    (by norm_num) (by norm_num) k
  rw [div_two_mul_sqrt_one_two_fifths, kantorovichRadius_one_two_fifths] at hq
  have hh := (newtonSeq_majorant_kantorovich (L := 1) (b := 2 / 5) one_pos (by norm_num)
    (by norm_num)).2.2 k
  rw [kantorovichRadius_one_two_fifths] at hh
  exact ⟨hq, hh⟩

/-! ### The double root `2 b L = 1` -/

/-- At `2 b L = 1` the Newton map of the majorant moves every point halfway to `1 / L`. -/
theorem newtonMap_majorant_of_two_mul_mul_eq_one (h : 2 * b * L = 1) (t : ℝ) :
    newtonMap (majorant L b) t = (t + L⁻¹) / 2 := by
  have hL : L ≠ 0 := by rintro rfl; simp at h
  obtain rfl : b = (2 * L)⁻¹ := by field_simp; linarith
  have hp : L / 2 * t ^ 2 - t + (2 * L)⁻¹ = (L * t - 1) ^ 2 / (2 * L) := by
    field_simp
    ring
  rw [newtonMap_majorant, majorant_def, hp]
  field_simp
  ring

/-- At `2 b L = 1` the error of the Newton iterates of the majorant halves exactly at every
step: `r - x_k = (r - x₀) / 2 ^ k` for `r = kantorovichRadius L b`. So the factor `1 / 2` of
`TauCeti.newtonSeq_kantorovich` is attained. -/
theorem kantorovichRadius_sub_newtonSeq_majorant (h : 2 * b * L = 1) (x₀ : ℝ) (k : ℕ) :
    kantorovichRadius L b - newtonSeq (majorant L b) x₀ k =
      (kantorovichRadius L b - x₀) / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [newtonSeq_succ, newtonMap_majorant_of_two_mul_mul_eq_one h,
      kantorovichRadius_eq_inv_of_one_le_two_mul_mul h.ge] at *
    rw [pow_succ, ← div_div, ← ih]
    ring

/-- At `2 b L = 1` the Newton iterates of the majorant do not converge quadratically: from any
`x₀ ≠ kantorovichRadius L b`, no constant `c` gives `|r - x_(k+1)| ≤ c |r - x_k|²` for all `k`.
So `TauCeti.newtonSeq_kantorovich_quadratic` needs `2 b L < 1`. -/
theorem not_exists_quadratic_bound_newtonSeq_majorant (h : 2 * b * L = 1) {x₀ : ℝ}
    (hx₀ : x₀ ≠ kantorovichRadius L b) :
    ¬ ∃ c : ℝ, ∀ k, |kantorovichRadius L b - newtonSeq (majorant L b) x₀ (k + 1)| ≤
      c * |kantorovichRadius L b - newtonSeq (majorant L b) x₀ k| ^ 2 := by
  rintro ⟨c, hc⟩
  have he : 0 < |kantorovichRadius L b - x₀| := abs_pos.mpr (sub_ne_zero.mpr hx₀.symm)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * c * |kantorovichRadius L b - x₀|) one_lt_two
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have hck := hc k
  simp only [kantorovichRadius_sub_newtonSeq_majorant h, abs_div, abs_mul, abs_pow, abs_two,
    pow_succ] at hck
  field_simp at hck
  nlinarith [mul_lt_mul_of_pos_left hk (mul_pos he h2)]

/-! ### No root: `2 b L > 1` -/

/-- For `2 b L > 1` the majorant has no real root: `L` times it is positive everywhere. -/
theorem mul_majorant_pos (h : 1 < 2 * b * L) (t : ℝ) : 0 < L * majorant L b t := by
  rw [majorant_def]
  nlinarith [sq_nonneg (L * t - 1)]

/-- For `2 b L > 1` the Newton iterates of the majorant do not converge, unless one of them is
the critical point `1 / L`, which the Newton map fixes. -/
theorem not_tendsto_newtonSeq_majorant (h : 1 < 2 * b * L) {x₀ : ℝ}
    (hx : ∀ k, L * newtonSeq (majorant L b) x₀ k ≠ 1) (z : ℝ) :
    ¬ Tendsto (newtonSeq (majorant L b) x₀) atTop (𝓝 z) := by
  set x := newtonSeq (majorant L b) x₀ with hxdef
  intro ht
  have key : ∀ k, (L * x k - 1) * (x (k + 1) - x k) = -majorant L b (x k) := by
    intro k
    rw [hxdef, newtonSeq_succ, newtonMap_majorant, ← hxdef]
    field_simp [sub_ne_zero.mpr (hx k)]
    ring
  have h1 : Tendsto (fun k ↦ (L * x k - 1) * (x (k + 1) - x k)) atTop
      (𝓝 ((L * z - 1) * (z - z))) :=
    ((ht.const_mul L).sub_const 1).mul ((ht.comp (tendsto_add_atTop_nat 1)).sub ht)
  have h2 : Tendsto (fun k ↦ -majorant L b (x k)) atTop (𝓝 (-majorant L b z)) :=
    ((hasFDerivAt_majorant L b z).continuousAt.tendsto.comp ht).neg
  rw [funext key, sub_self, mul_zero] at h1
  have hpos := mul_majorant_pos h z
  rw [neg_eq_zero.mp (tendsto_nhds_unique h2 h1), mul_zero] at hpos
  exact hpos.false

/-- With `L = 1` and `b = 3 / 5`, so that `2 b L = 6 / 5`, the Newton iterates of the majorant
from `0` begin `3 / 5, 21 / 20, -39 / 40`. -/
theorem newtonSeq_majorant_three_fifths :
    newtonSeq (majorant 1 (3 / 5)) 0 1 = 3 / 5 ∧
      newtonSeq (majorant 1 (3 / 5)) 0 2 = 21 / 20 ∧
      newtonSeq (majorant 1 (3 / 5)) 0 3 = -39 / 40 := by
  simp only [newtonSeq_succ, newtonSeq_zero, newtonMap_majorant, majorant_def]
  norm_num

/-- With `L = 1` and `b = 3 / 5` the Newton iterates of the majorant from `0` do not converge.
They are rational, and an iterate `1`, the critical point, would need a rational `q` with
`(q - 1) ^ 2 = 1 / 5`. So the hypothesis `2 b L ≤ 1` of `TauCeti.newtonSeq_kantorovich` cannot
be dropped. -/
theorem not_tendsto_newtonSeq_majorant_three_fifths (z : ℝ) :
    ¬ Tendsto (newtonSeq (majorant 1 (3 / 5)) 0) atTop (𝓝 z) := by
  refine not_tendsto_newtonSeq_majorant (by norm_num) (fun k ↦ ?_) z
  obtain ⟨q, hq, hq1⟩ : ∃ q : ℚ,
      newtonSeq (majorant 1 (3 / 5)) 0 k = q ∧ q ≠ 1 := by
    induction k with
    | zero => exact ⟨0, by simp, zero_ne_one⟩
    | succ k ih =>
      obtain ⟨q, hq, hq1⟩ := ih
      have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
      refine ⟨q - (1 / 2 * q ^ 2 - q + 3 / 5) / (q - 1), ?_, fun h ↦ ?_⟩
      · rw [newtonSeq_succ, newtonMap_majorant, majorant_def, hq]
        push_cast
        ring
      · have h5 : IsSquare (5 : ℚ) := ⟨5 * (q - 1), by
          field_simp at h
          linear_combination (-5) * h⟩
        exact Nat.prime_five.prime.not_isSquare (Rat.isSquare_ofNat_iff.mp h5)
  rw [hq, one_mul]
  exact_mod_cast hq1

/-! ### A map on the plane with the sup norm -/

/-- The map `x ↦ (x₀² - x₁ - 1 / 10, x₁² - x₀ - 1 / 20)` on `Fin 2 → ℝ`, whose norm is the
sup norm. -/
noncomputable def planeMap (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 ^ 2 - x 1 - 1 / 10, x 1 ^ 2 - x 0 - 1 / 20]

/-- The formula for `planeMap`. -/
theorem planeMap_def (x : Fin 2 → ℝ) :
    planeMap x = ![x 0 ^ 2 - x 1 - 1 / 10, x 1 ^ 2 - x 0 - 1 / 20] :=
  planeMap.eq_def x

/-- The derivative of `planeMap` at `x`, `v ↦ (2 x₀ v₀ - v₁, 2 x₁ v₁ - v₀)`. -/
noncomputable def planeDeriv (x : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ :=
  ContinuousLinearMap.pi ![(2 * x 0) • proj 0 - proj 1, (2 * x 1) • proj 1 - proj 0]

/-- The formula for `planeDeriv x v`. -/
@[simp]
theorem planeDeriv_apply (x v : Fin 2 → ℝ) :
    planeDeriv x v = ![2 * x 0 * v 0 - v 1, 2 * x 1 * v 1 - v 0] := by
  ext i
  fin_cases i <;> simp [planeDeriv, mul_assoc]

/-- `planeDeriv x` is the derivative of `planeMap` at `x`. -/
theorem hasFDerivAt_planeMap (x : Fin 2 → ℝ) : HasFDerivAt planeMap (planeDeriv x) x := by
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · exact ((((hasFDerivAt_apply 0 x).pow 2).sub (hasFDerivAt_apply 1 x)).sub_const
      (1 / 10)).congr_fderiv (by ext v; simp)
  · exact ((((hasFDerivAt_apply 1 x).pow 2).sub (hasFDerivAt_apply 0 x)).sub_const
      (1 / 20)).congr_fderiv (by ext v; simp)

/-- The derivative of `planeMap` at `0` is an involution. -/
theorem planeDeriv_zero_comp_planeDeriv_zero :
    planeDeriv 0 ∘L planeDeriv 0 = ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
  ext v i
  fin_cases i <;> simp

/-- The derivative of `planeMap` at `0`, which swaps the coordinates and changes their signs, as
a continuous linear equivalence. It is its own inverse. -/
noncomputable def planeEquiv : (Fin 2 → ℝ) ≃L[ℝ] Fin 2 → ℝ :=
  .ofContinuousLinearMap (planeDeriv 0) (planeDeriv 0) planeDeriv_zero_comp_planeDeriv_zero
    planeDeriv_zero_comp_planeDeriv_zero

/-- `planeEquiv` is the derivative of `planeMap` at `0`. -/
theorem coe_planeEquiv : (planeEquiv : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ) = planeDeriv 0 := by
  rw [planeEquiv, ContinuousLinearEquiv.toContinuousLinearMap_ofContinuousLinearMap]

/-- `planeEquiv` acts as the derivative of `planeMap` at `0`. -/
@[simp]
theorem planeEquiv_apply (v : Fin 2 → ℝ) : planeEquiv v = planeDeriv 0 v := by
  rw [← coe_planeEquiv, ContinuousLinearEquiv.coe_coe]

/-- `planeEquiv` is its own inverse. -/
@[simp]
theorem planeEquiv_symm_apply (v : Fin 2 → ℝ) : planeEquiv.symm v = planeDeriv 0 v := by
  rw [planeEquiv, ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap]

/-- The Lipschitz hypothesis of the Newton–Kantorovich theorem for `planeMap`, with `L = 2`:
`A⁻¹ (f' y - f' x)` sends `v` to `(-2 (y₁ - x₁) v₁, -2 (y₀ - x₀) v₀)`. -/
theorem norm_planeEquiv_symm_comp_sub_le (x y : Fin 2 → ℝ) :
    ‖(planeEquiv.symm : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ) ∘L (planeDeriv y - planeDeriv x)‖ ≤
      2 * ‖x - y‖ := by
  refine opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have key (i : Fin 2) : |2 * x i * v i - 2 * y i * v i| ≤ 2 * ‖x - y‖ * ‖v‖ := by
    rw [show 2 * x i * v i - 2 * y i * v i = 2 * ((x - y) i * v i) by simp; ring, abs_mul,
      abs_two, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_le_pi_norm (x - y) i)
      (norm_le_pi_norm v i) (abs_nonneg _) (norm_nonneg _)) zero_le_two
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  fin_cases i <;> simpa using key _

/-- The residual hypothesis of the Newton–Kantorovich theorem for `planeMap` at `0`, with
`b = 1 / 10`: `A⁻¹ (f 0) = (1 / 20, 1 / 10)`. -/
theorem norm_planeEquiv_symm_planeMap_zero_le : ‖planeEquiv.symm (planeMap 0)‖ ≤ 1 / 10 := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  fin_cases i <;> norm_num [planeMap_def]

/-- The Newton–Kantorovich theorem for `planeMap` from `0`, with `L = 2`, `b = 1 / 10` and
`2 b L = 2 / 5`. The Newton iterates stay in the open ball of radius `(1 - √(3 / 5)) / 2 ≈ 0.1127`
and converge to a zero `xStar` of `planeMap` in the closed ball, with
`√(3 / 5) ‖xStar - x_(k+1)‖ ≤ ‖xStar - x_k‖²`. Every zero of `planeMap` in the open ball of
radius `(1 + √(3 / 5)) / 2 ≈ 0.8873` is `xStar`. -/
theorem planeMap_kantorovich :
    (∀ k, newtonSeq planeMap 0 k ∈ ball 0 ((1 - √(3 / 5)) / 2)) ∧
    ∃ xStar ∈ closedBall (0 : Fin 2 → ℝ) ((1 - √(3 / 5)) / 2), planeMap xStar = 0 ∧
      Tendsto (newtonSeq planeMap 0) atTop (𝓝 xStar) ∧
      (∀ k, √(3 / 5) * ‖xStar - newtonSeq planeMap 0 (k + 1)‖ ≤
        ‖xStar - newtonSeq planeMap 0 k‖ ^ 2) ∧
      ∀ z ∈ ball (0 : Fin 2 → ℝ) ((1 + √(3 / 5)) / 2), planeMap z = 0 → z = xStar := by
  have hLip := norm_planeEquiv_symm_comp_sub_le
  have hb := norm_planeEquiv_symm_planeMap_zero_le
  have hr : kantorovichRadius 2 (1 / 10) = (1 - √(3 / 5)) / 2 := by
    norm_num [kantorovichRadius_def]
  have hR : kantorovichOuterRadius 2 (1 / 10) = (1 + √(3 / 5)) / 2 := by
    norm_num [kantorovichOuterRadius_def]
  have hf : ∀ x ∈ interior (univ : Set (Fin 2 → ℝ)), HasFDerivAt planeMap (planeDeriv x) x :=
    fun x _ ↦ hasFDerivAt_planeMap x
  have hfc : ContinuousOn planeMap univ :=
    fun x _ ↦ (hasFDerivAt_planeMap x).continuousAt.continuousWithinAt
  obtain ⟨hmem, -⟩ := newtonSeq_kantorovich hf hfc coe_planeEquiv.symm (fun x _ y _ ↦ hLip x y)
    two_ne_zero hb (subset_univ _) (by norm_num) (by norm_num)
  obtain ⟨xStar, hstar, hzero, ht, hrate, huniq⟩ := newtonSeq_kantorovich_quadratic hf hfc
    coe_planeEquiv.symm (fun x _ y _ ↦ hLip x y) two_ne_zero hb (subset_univ _) (by norm_num)
  rw [hr] at hmem hstar
  refine ⟨hmem, xStar, hstar, hzero, ht, fun k ↦ ?_, fun z hz hz0 ↦ ?_⟩
  · have hs : 0 < √(3 / 5) := by positivity
    have h := hrate k
    rw [show (1 : ℝ) - 2 * (1 / 10) * 2 = 3 / 5 by norm_num, ← div_div, div_self two_ne_zero,
      one_div, inv_mul_eq_div, le_div_iff₀ hs] at h
    linarith
  · rw [← hR] at hz
    exact huniq ‖z‖ (by simpa using hz) (subset_univ _) z (by simp) hz0

end TauCeti.Examples.Kantorovich

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.SecondOrder.Operator
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.ODE.SecondOrder.Comparison
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Kellogg–Tsan derivative bounds

For `ε > 0` consider `ε u'' + a u' + b u = f` on `[0, 1]` (`TauCeti.bvpOperator`) with
`a > α ≥ 0` on `[0, 1]`, so that the boundary layer sits at `x = 0`. For data `a`, `b`, `f` of
class `C¹` on `[0, 1]` there are `K` and `ε₀ > 0` such that for `0 < ε < ε₀` every solution `u`
with prescribed boundary values `u 0 = A₀`, `u 1 = A₁` satisfies

`|u' x| ≤ K (1 + ε⁻¹ e^{-α x/ε})` and `|u'' x| ≤ K (1 + ε⁻² e^{-α x/ε})` on `[0, 1]`.

The constants depend on `α`, `A₀`, `A₁` and the data, but not on `ε` or `u`; `b` may have either
sign. The proof follows Roos, Stynes and Tobiska. The stability estimate
`TauCeti.abs_le_of_convection_of_small` bounds `u` for small `ε`. With `A' = a`, the first-order
equation `ε w' + a w = h` for `w = u'` is integrated against `e^{A/ε}`; a first-order layer
estimate (`TauCeti.abs_le_of_abs_mul_deriv_add_mul_le`) compares the increments of `e^{A/ε} w`
with those of an explicit majorant, from a base point `ξ ∈ (0, ε)` given by the mean value
theorem, where `|u'(ξ)| ≤ 2 sup |u| / ε`. For `u''` the equation is differentiated once and the
same estimate is applied to `w = u''`, whose right-hand side now carries the layer term of `u'`;
the strict gap between `a` and `α` absorbs it.

## Main results

* `TauCeti.abs_le_of_abs_mul_deriv_add_mul_le`: the first-order layer estimate.
* `TauCeti.abs_deriv_le_kelloggTsan`: the Kellogg–Tsan bounds for `u'` and `u''`.

## References

* H.-G. Roos, M. Stynes and L. Tobiska, *Robust Numerical Methods for Singularly Perturbed
  Differential Equations*, 2nd ed., Springer, 2008, Part I, §1.1.3, Lemma 1.8, pp. 21–22. They
  assume `b ≤ 0` (in the present sign convention) and smooth data, and write out the case of `u'`.
* R. B. Kellogg and A. Tsan, *Analysis of some difference approximations for a singular
  perturbation problem without turning points*, Math. Comp. 32 (1978), 1025–1039.
-/

public section

open Set Real

namespace TauCeti

/-- The integrating factor of a first-order layer estimate: if `A' = a` on `(0, 1)` with
`β ≤ a ≤ M` there, `0 ≤ α ≤ β`, `0 ≤ M` and `ξ ≤ ε`, then
`e^{(A ξ - A x)/ε} ≤ e^{M + α} e^{-α x/ε}` for `ξ, x ∈ [0, 1]`. -/
private theorem exp_sub_div_le {ε α β M ξ x : ℝ} {a A : ℝ → ℝ} (hε : 0 < ε) (hα : 0 ≤ α)
    (hαβ : α ≤ β) (hβM : β ≤ M) (hM : 0 ≤ M)
    (hA : ContinuousOn A (Icc 0 1)) (hA' : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt A (a x) x)
    (ha : ∀ x ∈ Ioo (0 : ℝ) 1, a x ∈ Icc β M) (hξ : ξ ∈ Icc (0 : ℝ) 1) (hξε : ξ ≤ ε)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    exp ((A ξ - A x) / ε) ≤ exp (M + α) * exp (-α * x / ε) := by
  rw [← exp_add, exp_le_exp, div_le_iff₀ hε]
  obtain ⟨d, hd, hdA⟩ := exists_mem_sub_eq_mul_sub_of_hasDerivAt ⟨β, left_mem_Icc.2 hβM⟩ hA
    (fun y hy ↦ ⟨a y, ha y hy, hA' y hy⟩) hx hξ
  rw [hdA, add_mul, div_mul_cancel₀ _ hε.ne']
  rcases le_total ξ x with h | h
  · nlinarith [hd.1, mul_le_mul_of_nonneg_left hξε hα]
  · nlinarith [mul_le_mul_of_nonneg_right hd.2 (sub_nonneg.2 h), mul_le_mul_of_nonneg_left hξε hM,
      mul_nonneg hM hx.1, mul_le_mul_of_nonneg_left (h.trans hξε) hα]

/-- The comparison step of the first-order layer estimate: with the integrating factor
`E = e^{A/ε}`, `E w` varies at most as much as `E (P/β + c e^{-α t/ε})`,
`c = Q/(ε (β - α))`. -/
private theorem abs_sub_le_of_abs_mul_deriv_add_mul_le {ε α β P Q : ℝ} {a A w w' : ℝ → ℝ}
    (hε : 0 < ε) (hβ : 0 < β) (hαβ : α < β) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hA : ContinuousOn A (Icc 0 1)) (hA' : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt A (a x) x)
    (ha : ∀ x ∈ Ioo (0 : ℝ) 1, β ≤ a x)
    (hw : ContinuousOn w (Icc 0 1)) (hw' : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt w (w' x) x)
    (hL : ∀ x ∈ Ioo (0 : ℝ) 1, |ε * w' x + a x * w x| ≤ P + Q * ε⁻¹ * exp (-α * x / ε))
    {y z : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) (hyz : y ≤ z) :
    |exp (A z / ε) * w z - exp (A y / ε) * w y| ≤
      exp (A z / ε) * (P / β + Q / (ε * (β - α)) * exp (-α * z / ε)) -
        exp (A y / ε) * (P / β + Q / (ε * (β - α)) * exp (-α * y / ε)) := by
  have hE' (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun t ↦ exp (A t / ε)) (exp (A t / ε) * (a t / ε)) t :=
    ((hA' t ht).div_const ε).exp
  have he' (t : ℝ) : HasDerivAt (fun t ↦ exp (-α * t / ε)) (exp (-α * t / ε) * (-α / ε)) t := by
    simpa using (((hasDerivAt_id t).const_mul (-α)).div_const ε).exp
  refine abs_sub_le_sub_of_abs_hasDerivAt_le (f := fun t ↦ exp (A t / ε) * w t)
    (g := fun t ↦ exp (A t / ε) * (P / β + Q / (ε * (β - α)) * exp (-α * t / ε)))
    (by fun_prop) (by fun_prop)
    (fun t ht ↦ (hE' t ht).mul (hw' t ht))
    (fun t ht ↦ (hE' t ht).mul (((he' t).const_mul _).const_add _)) (fun t ht ↦ ?_) hy hz hyz
  have hEt := exp_pos (A t / ε)
  have heq : exp (A t / ε) * (a t / ε) * w t + exp (A t / ε) * w' t =
      exp (A t / ε) / ε * (ε * w' t + a t * w t) := by field_simp; ring
  have heq' : exp (A t / ε) * (a t / ε) * (P / β + Q / (ε * (β - α)) * exp (-α * t / ε)) +
      exp (A t / ε) * (Q / (ε * (β - α)) * (exp (-α * t / ε) * (-α / ε))) =
      exp (A t / ε) / ε * (P * (a t / β) + Q * ε⁻¹ * exp (-α * t / ε) *
        ((a t - α) / (β - α))) := by field_simp; ring
  rw [heq, heq', abs_mul, abs_of_pos (div_pos hEt hε)]
  gcongr
  refine (hL t ht).trans (add_le_add ?_ ?_)
  · exact le_mul_of_one_le_right hP ((one_le_div hβ).2 (ha t ht))
  · exact le_mul_of_one_le_right (by positivity)
      ((one_le_div (sub_pos.2 hαβ)).2 (by linarith [ha t ht]))

/-- **A first-order layer estimate.** Let `ε > 0` and `0 ≤ α < β`, and let `a` be continuous on
`[0, 1]` with `β ≤ a ≤ M` on `(0, 1)`. Let `w` be continuous on `[0, 1]` with derivative `w'`
on `(0, 1)`, and suppose `|ε w' + a w| ≤ P + Q ε⁻¹ e^{-α x/ε}` on `(0, 1)` with `P, Q ≥ 0`.
Then for every base point `ξ ∈ [0, 1]` with `ξ ≤ ε` and every `x ∈ [0, 1]`,
`|w x| ≤ P/β + e^{M + α} (|w ξ| + P/β + Q/(ε (β - α))) e^{-α x/ε}`. -/
theorem abs_le_of_abs_mul_deriv_add_mul_le {ε α β M P Q ξ : ℝ} {a w w' : ℝ → ℝ}
    (hε : 0 < ε) (hα : 0 ≤ α) (hαβ : α < β) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hac : ContinuousOn a (Icc 0 1)) (ha : ∀ x ∈ Ioo (0 : ℝ) 1, a x ∈ Icc β M)
    (hw : ContinuousOn w (Icc 0 1)) (hw' : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt w (w' x) x)
    (hL : ∀ x ∈ Ioo (0 : ℝ) 1, |ε * w' x + a x * w x| ≤ P + Q * ε⁻¹ * exp (-α * x / ε))
    (hξ : ξ ∈ Icc (0 : ℝ) 1) (hξε : ξ ≤ ε) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |w x| ≤ P / β + exp (M + α) * (|w ξ| + P / β + Q / (ε * (β - α))) * exp (-α * x / ε) := by
  have hβ : 0 < β := hα.trans_lt hαβ
  have hβM : β ≤ M := (ha 2⁻¹ ⟨by norm_num, by norm_num⟩).1.trans
    (ha 2⁻¹ ⟨by norm_num, by norm_num⟩).2
  have hA := intervalIntegral.continuousOn_primitive_interval' (a := 0)
    (hac.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one) left_mem_uIcc
  rw [uIcc_of_le zero_le_one] at hA
  have hA' (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..x, a t) (a y) y :=
    intervalIntegral.integral_hasDerivAt_right
      ((hac.mono (Icc_subset_Icc_right hy.2.le)).intervalIntegrable_of_Icc hy.1.le)
      ((hac.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo y hy)
      (hac.continuousAt (Icc_mem_nhds hy.1 hy.2))
  set A : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, a t
  set c := Q / (ε * (β - α))
  have hc : 0 ≤ c := div_nonneg hQ (mul_nonneg hε.le (sub_pos.2 hαβ).le)
  have hinc {y z : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) (hyz : y ≤ z) :=
    abs_sub_le_of_abs_mul_deriv_add_mul_le hε hβ hαβ hP hQ hA hA' (fun y hy ↦ (ha y hy).1) hw hw'
      hL hy hz hyz
  have hR := exp_sub_div_le hε hα hαβ.le hβM (hβ.le.trans hβM) hA hA' ha hξ hξε hx
  have hEpos (t : ℝ) : 0 < exp (A t / ε) := exp_pos _
  have hG0 (t : ℝ) : 0 ≤ exp (A t / ε) * (P / β + c * exp (-α * t / ε)) := by positivity
  have h1 : 1 ≤ exp (M + α) := one_le_exp (by linarith)
  have hY : 0 ≤ exp (-α * x / ε) := (exp_pos _).le
  have hdiv {p q : ℝ} (hpq : exp (A x / ε) * |w x| ≤ exp (A ξ / ε) * p + exp (A x / ε) * q) :
      |w x| ≤ exp ((A ξ - A x) / ε) * p + q := by
    rw [sub_div, exp_sub, div_mul_eq_mul_div, div_add' _ _ _ (hEpos x).ne',
      le_div_iff₀ (hEpos x)]
    linarith
  have hφabs (t : ℝ) : |exp (A t / ε) * w t| = exp (A t / ε) * |w t| := by
    rw [abs_mul, abs_of_pos (hEpos t)]
  rcases le_total ξ x with h | h
  · have hpq := (abs_sub_abs_le_abs_sub _ _).trans (hinc hξ hx h)
    rw [hφabs, hφabs] at hpq
    have := hdiv (p := |w ξ|) (q := P / β + c * exp (-α * x / ε)) (by linarith [hG0 ξ])
    nlinarith [mul_le_mul_of_nonneg_right hR (abs_nonneg (w ξ)), mul_nonneg hc hY,
      mul_le_mul_of_nonneg_right h1 (mul_nonneg hc hY), mul_nonneg (exp_pos (M + α)).le
        (mul_nonneg (div_nonneg hP hβ.le) hY)]
  · have hξY : exp (-α * ξ / ε) ≤ 1 := exp_le_one_iff.2 (by
      have := mul_nonneg hα hξ.1; rw [neg_mul, neg_div]; exact neg_nonpos.2 (by positivity))
    have hpq := (abs_sub_abs_le_abs_sub _ _).trans ((abs_sub_comm _ _).trans_le (hinc hx hξ h))
    rw [hφabs, hφabs] at hpq
    have := hdiv (p := |w ξ| + P / β + c) (q := 0)
      (by nlinarith [hG0 x, mul_le_mul_of_nonneg_left hξY (mul_nonneg hc (hEpos ξ).le)])
    have hS : 0 ≤ |w ξ| + P / β + c := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hR hS, div_nonneg hP hβ.le]

/-- The first-derivative bound of the Kellogg–Tsan estimates, for one value of `ε ≤ 1`. -/
private theorem abs_deriv_le_of_bvpOperator_eq {ε α β M B F C₀ : ℝ} {a b f u : ℝ → ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hα : 0 ≤ α) (hαβ : α < β) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hac : ContinuousOn a (Icc 0 1))
    (ha : ∀ x ∈ Ioo (0 : ℝ) 1, a x ∈ Icc β M) (hb : ∀ x ∈ Icc (0 : ℝ) 1, |b x| ≤ B)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ F) (hu : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 u x)
    (hL : ∀ x ∈ Ioo (0 : ℝ) 1, bvpOperator ε a b u x = f x)
    (hu₀ : ∀ x ∈ Icc (0 : ℝ) 1, |u x| ≤ C₀) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |deriv u x| ≤ ((F + B * C₀) / β + exp (M + α) * (2 * C₀ + (F + B * C₀) / β)) *
      (1 + ε⁻¹ * exp (-α * x / ε)) := by
  have hβ : 0 < β := hα.trans_lt hαβ
  have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans (hu₀ 0 (left_mem_Icc.2 zero_le_one))
  have hεI : Icc 0 ε ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hε1
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope u (deriv u) hε
    (fun y hy ↦ (hu y (hεI hy)).continuousAt.continuousWithinAt)
    fun y hy ↦ ((hu y (hεI (Ioo_subset_Icc_self hy))).differentiableAt (by norm_num)).hasDerivAt
  have hξ1 : ξ ∈ Icc (0 : ℝ) 1 := hεI (Ioo_subset_Icc_self hξ)
  have hwξ : |deriv u ξ| ≤ 2 * C₀ / ε := by
    rw [hξeq, sub_zero, abs_div, abs_of_pos hε]
    gcongr
    refine (abs_sub _ _).trans ?_
    linarith [hu₀ ε (hεI (right_mem_Icc.2 hε.le)), hu₀ 0 (hεI (left_mem_Icc.2 hε.le))]
  have hP : 0 ≤ F + B * C₀ := by positivity
  have hlay := abs_le_of_abs_mul_deriv_add_mul_le (Q := 0) hε hα hαβ hP le_rfl hac ha
    (w := deriv u) (w' := iteratedDeriv 2 u)
    (fun y hy ↦ (hu y hy).continuousAt_deriv (by norm_num) |>.continuousWithinAt)
    (fun y hy ↦ (hu y (Ioo_subset_Icc_self hy)).hasDerivAt_deriv_two)
    (fun y hy ↦ by
      have hy' := Ioo_subset_Icc_self hy
      have := hL y hy
      rw [bvpOperator_def] at this
      rw [zero_mul, zero_mul, add_zero, show ε * iteratedDeriv 2 u y + a y * deriv u y =
        f y - b y * u y by linarith]
      refine (abs_sub _ _).trans (add_le_add (hf y hy') ?_)
      rw [abs_mul]
      exact mul_le_mul (hb y hy') (hu₀ y hy') (abs_nonneg _) hB) hξ1 hξ.2.le hx
  have hY : 0 ≤ ε⁻¹ * exp (-α * x / ε) := by positivity
  have hεinv : 1 ≤ ε⁻¹ := one_le_inv_iff₀.2 ⟨hε, hε1⟩
  have hp : 0 ≤ (F + B * C₀) / β := div_nonneg hP hβ.le
  have hq : 0 ≤ exp (M + α) * (2 * C₀ + (F + B * C₀) / β) := by positivity
  rw [zero_div, add_zero] at hlay
  calc |deriv u x|
      ≤ (F + B * C₀) / β + exp (M + α) * (2 * C₀ * ε⁻¹ + (F + B * C₀) / β * ε⁻¹) *
          exp (-α * x / ε) := by
        refine hlay.trans ?_
        gcongr
        · rwa [← div_eq_mul_inv]
        · exact le_mul_of_one_le_right hp hεinv
    _ = (F + B * C₀) / β + exp (M + α) * (2 * C₀ + (F + B * C₀) / β) *
          (ε⁻¹ * exp (-α * x / ε)) := by ring
    _ ≤ _ := by nlinarith [mul_nonneg hp hY]

/-- The differentiated equation: if `ε u'' + a u' + b u = f` on `(0, 1)`, then `u''` has a
derivative `w'` on `(0, 1)` with `ε w' + a u'' = f' - a' u' - b' u - b u'`, bounded through
bounds on `u`, `u'` and on the coefficients and their derivatives. -/
private theorem exists_hasDerivAt_iteratedDeriv_two_of_bvpOperator_eq
    {ε α B C₀ K₁ Da Db Df : ℝ} {a b f u : ℝ → ℝ} (hε : 0 < ε) (hB : 0 ≤ B)
    (hDa : 0 ≤ Da) (hDb : 0 ≤ Db) (hb : ∀ x ∈ Icc (0 : ℝ) 1, |b x| ≤ B)
    (ha' : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt a (deriv a x) x ∧ |deriv a x| ≤ Da)
    (hb' : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt b (deriv b x) x ∧ |deriv b x| ≤ Db)
    (hf' : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (deriv f x) x ∧ |deriv f x| ≤ Df)
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 u x)
    (hL : ∀ x ∈ Ioo (0 : ℝ) 1, bvpOperator ε a b u x = f x)
    (hu₀ : ∀ x ∈ Icc (0 : ℝ) 1, |u x| ≤ C₀)
    (hu₁ : ∀ x ∈ Icc (0 : ℝ) 1, |deriv u x| ≤ K₁ * (1 + ε⁻¹ * exp (-α * x / ε))) :
    ∃ w' : ℝ → ℝ, ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (iteratedDeriv 2 u) (w' y) y ∧
      |ε * w' y + a y * iteratedDeriv 2 u y| ≤
        Df + Db * C₀ + (Da + B) * K₁ + (Da + B) * K₁ * ε⁻¹ * exp (-α * y / ε) := by
  refine ⟨fun y ↦ (deriv f y - (deriv a y * deriv u y + a y * iteratedDeriv 2 u y +
    (deriv b y * u y + b y * deriv u y))) / ε, fun y hy ↦ ⟨?_, ?_⟩⟩
  · have hu1 := ((hu y (Ioo_subset_Icc_self hy)).differentiableAt (by norm_num)).hasDerivAt
    have hu2 := (hu y (Ioo_subset_Icc_self hy)).hasDerivAt_deriv_two
    refine (((hf' y hy).1.sub (((ha' y hy).1.mul hu2).add ((hb' y hy).1.mul hu1))).div_const
      ε).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    have := hL z hz
    rw [bvpOperator_def] at this
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
    field_simp
    linarith
  have hy' := Ioo_subset_Icc_self hy
  have heq : ε * ((deriv f y - (deriv a y * deriv u y + a y * iteratedDeriv 2 u y +
      (deriv b y * u y + b y * deriv u y))) / ε) + a y * iteratedDeriv 2 u y =
      deriv f y - deriv b y * u y - (deriv a y + b y) * deriv u y := by field_simp; ring
  rw [heq]
  have h1 : |deriv b y * u y| ≤ Db * C₀ := by
    rw [abs_mul]; exact mul_le_mul (hb' y hy).2 (hu₀ y hy') (abs_nonneg _) hDb
  have h2 : |(deriv a y + b y) * deriv u y| ≤ (Da + B) * (K₁ * (1 + ε⁻¹ * exp (-α * y / ε))) := by
    rw [abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (add_le_add (ha' y hy).2 (hb y hy')))
      (hu₁ y hy') (abs_nonneg _) (by positivity)
  have h3 : (Da + B) * (K₁ * (1 + ε⁻¹ * exp (-α * y / ε))) =
      (Da + B) * K₁ + (Da + B) * K₁ * ε⁻¹ * exp (-α * y / ε) := by ring
  have h4 := (abs_sub _ _).trans (add_le_add_left (abs_sub (deriv f y) (deriv b y * u y))
    |(deriv a y + b y) * deriv u y|)
  linarith [(hf' y hy).2, h3]

/-- The second-derivative bound of the Kellogg–Tsan estimates, for one value of `ε ≤ 1`, from
the first-derivative bound `|u'| ≤ K₁ (1 + ε⁻¹ e^{-α x/ε})`. -/
private theorem abs_iteratedDeriv_two_le_of_bvpOperator_eq {ε α β M B C₀ K₁ Da Db Df : ℝ}
    {a b f u : ℝ → ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hα : 0 ≤ α) (hαβ : α < β) (hB : 0 ≤ B)
    (hK₁ : 0 ≤ K₁) (hDa : 0 ≤ Da) (hDb : 0 ≤ Db) (hDf : 0 ≤ Df)
    (hac : ContinuousOn a (Icc 0 1))
    (ha : ∀ x ∈ Ioo (0 : ℝ) 1, a x ∈ Icc β M) (hb : ∀ x ∈ Icc (0 : ℝ) 1, |b x| ≤ B)
    (ha' : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt a (deriv a x) x ∧ |deriv a x| ≤ Da)
    (hb' : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt b (deriv b x) x ∧ |deriv b x| ≤ Db)
    (hf' : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (deriv f x) x ∧ |deriv f x| ≤ Df)
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 u x)
    (hL : ∀ x ∈ Ioo (0 : ℝ) 1, bvpOperator ε a b u x = f x)
    (hu₀ : ∀ x ∈ Icc (0 : ℝ) 1, |u x| ≤ C₀)
    (hu₁ : ∀ x ∈ Icc (0 : ℝ) 1, |deriv u x| ≤ K₁ * (1 + ε⁻¹ * exp (-α * x / ε)))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |iteratedDeriv 2 u x| ≤ ((Df + Db * C₀ + (Da + B) * K₁) / β + exp (M + α) *
      (4 * K₁ + (Df + Db * C₀ + (Da + B) * K₁) / β + (Da + B) * K₁ / (β - α))) *
        (1 + ε⁻¹ ^ 2 * exp (-α * x / ε)) := by
  have hβ : 0 < β := hα.trans_lt hαβ
  have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans (hu₀ 0 (left_mem_Icc.2 zero_le_one))
  have hεinv : 1 ≤ ε⁻¹ := one_le_inv_iff₀.2 ⟨hε, hε1⟩
  have hεI : Icc 0 ε ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hε1
  have hu' (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : |deriv u y| ≤ 2 * K₁ * ε⁻¹ := by
    have : exp (-α * y / ε) ≤ 1 := exp_le_one_iff.2 (by
      rw [neg_mul, neg_div]; exact neg_nonpos.2 (by have := hy.1; positivity))
    nlinarith [hu₁ y hy, mul_le_mul_of_nonneg_left this (mul_nonneg hK₁ (by positivity : 0 ≤ ε⁻¹))]
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (deriv u) (iteratedDeriv 2 u) hε
    (fun y hy ↦ ((hu y (hεI hy)).continuousAt_deriv (by norm_num)).continuousWithinAt)
    fun y hy ↦ (hu y (hεI (Ioo_subset_Icc_self hy))).hasDerivAt_deriv_two
  have hwξ : |iteratedDeriv 2 u ξ| ≤ 4 * K₁ * ε⁻¹ ^ 2 := by
    rw [hξeq, sub_zero, abs_div, abs_of_pos hε, div_le_iff₀ hε]
    have h1 := hu' ε (hεI (right_mem_Icc.2 hε.le))
    have h2 := hu' 0 (hεI (left_mem_Icc.2 hε.le))
    have : 4 * K₁ * ε⁻¹ ^ 2 * ε = 4 * K₁ * ε⁻¹ := by field_simp
    rw [this]
    linarith [abs_sub (deriv u ε) (deriv u 0)]
  obtain ⟨w', hw'⟩ := exists_hasDerivAt_iteratedDeriv_two_of_bvpOperator_eq hε hB hDa hDb
    hb ha' hb' hf' hu hL hu₀ hu₁
  have hP : 0 ≤ Df + Db * C₀ + (Da + B) * K₁ := by positivity
  have hQ : 0 ≤ (Da + B) * K₁ := by positivity
  have hcont : ContinuousOn (iteratedDeriv 2 u) (Icc 0 1) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact fun y hy ↦ (((hu y hy).derivWithin (m := 1) (by norm_num)).continuousAt_deriv
      one_ne_zero).continuousWithinAt
  have hlay := abs_le_of_abs_mul_deriv_add_mul_le hε hα hαβ hP hQ hac ha hcont
    (fun y hy ↦ (hw' y hy).1) (fun y hy ↦ (hw' y hy).2)
    (hεI (Ioo_subset_Icc_self hξ)) hξ.2.le hx
  have hε2 : ε⁻¹ ≤ ε⁻¹ ^ 2 := by nlinarith
  have hp : 0 ≤ (Df + Db * C₀ + (Da + B) * K₁) / β := div_nonneg hP hβ.le
  have hq : 0 ≤ (Da + B) * K₁ / (β - α) := div_nonneg hQ (sub_pos.2 hαβ).le
  have hY : 0 ≤ ε⁻¹ ^ 2 * exp (-α * x / ε) := by positivity
  calc |iteratedDeriv 2 u x|
      ≤ (Df + Db * C₀ + (Da + B) * K₁) / β + exp (M + α) * (4 * K₁ * ε⁻¹ ^ 2 +
          (Df + Db * C₀ + (Da + B) * K₁) / β * ε⁻¹ ^ 2 +
          (Da + B) * K₁ / (β - α) * ε⁻¹ ^ 2) * exp (-α * x / ε) := by
        refine hlay.trans ?_
        gcongr
        · exact le_mul_of_one_le_right hp (hεinv.trans hε2)
        · rw [mul_comm ε, ← div_div, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hε2 hq
    _ = (Df + Db * C₀ + (Da + B) * K₁) / β + exp (M + α) *
          (4 * K₁ + (Df + Db * C₀ + (Da + B) * K₁) / β + (Da + B) * K₁ / (β - α)) *
            (ε⁻¹ ^ 2 * exp (-α * x / ε)) := by ring
    _ ≤ _ := by nlinarith [mul_nonneg hp hY, exp_pos (M + α)]


/-- **The Kellogg–Tsan bounds.** Let `a`, `b`, `f` be `C¹` on `[0, 1]` with `a > α ≥ 0` there.
There are `K` and `ε₀ > 0` such that for `0 < ε < ε₀` every `u`, `C²` at each point of `[0, 1]`,
with `ε u'' + a u' + b u = f` on `(0, 1)`, `u 0 = A₀` and `u 1 = A₁` satisfies
`|u' x| ≤ K (1 + ε⁻¹ e^{-α x/ε})` and `|u'' x| ≤ K (1 + ε⁻² e^{-α x/ε})` on `[0, 1]`. -/
theorem abs_deriv_le_kelloggTsan {α A₀ A₁ : ℝ} {a b f : ℝ → ℝ} (hα : 0 ≤ α)
    (ha : ContDiffOn ℝ 1 a (Icc 0 1)) (hb : ContDiffOn ℝ 1 b (Icc 0 1))
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (haα : ∀ x ∈ Icc (0 : ℝ) 1, α < a x) :
    ∃ K ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ u : ℝ → ℝ, (∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 u x) →
      (∀ x ∈ Ioo (0 : ℝ) 1, bvpOperator ε a b u x = f x) → u 0 = A₀ → u 1 = A₁ →
      ∀ x ∈ Icc (0 : ℝ) 1, |deriv u x| ≤ K * (1 + ε⁻¹ * exp (-α * x / ε)) ∧
        |iteratedDeriv 2 u x| ≤ K * (1 + ε⁻¹ ^ 2 * exp (-α * x / ε)) := by
  have hbound {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc 0 1)) : ∃ C, 0 ≤ C ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ C) ∧
        ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g (deriv g x) x ∧ |deriv g x| ≤ C := by
    obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
    obtain ⟨C₂, hC₂⟩ := hg.exists_norm_fderiv_le_of_isCompact (uniqueDiffOn_Icc zero_lt_one)
      le_rfl isCompact_Icc
    refine ⟨max (max C₁ C₂) 0, le_max_right _ _, fun x hx ↦ ?_, fun x hx ↦ ⟨?_, ?_⟩⟩
    · exact (hC₁ x hx).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact ((hg.contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt one_ne_zero).hasDerivAt
    · rw [← Real.norm_eq_abs, norm_deriv_eq_norm_fderiv]
      exact (hC₂ x (by rwa [interior_Icc])).trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨M, hM, haM, ha'⟩ := hbound ha
  obtain ⟨B, hB, hbB, hb'⟩ := hbound hb
  obtain ⟨F, hF, hfF, hf'⟩ := hbound hf
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    ha.continuousOn
  set β := a x₀
  have hαβ : α < β := haα x₀ hx₀
  have hβ : 0 < β := hα.trans_lt hαβ
  have haβM (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : a x ∈ Icc β M :=
    ⟨hmin (Ioo_subset_Icc_self hx), (le_abs_self _).trans (haM x (Ioo_subset_Icc_self hx))⟩
  set C₀ := exp ((B + 1) / β * (1 - 0)) * (max |A₀| |A₁| + 2 * F)
  set K₁ := (F + B * C₀) / β + exp (M + α) * (2 * C₀ + (F + B * C₀) / β)
  set K₂ := (F + B * C₀ + (M + B) * K₁) / β + exp (M + α) *
      (4 * K₁ + (F + B * C₀ + (M + B) * K₁) / β + (M + B) * K₁ / (β - α))
  have hK₁ : 0 ≤ K₁ := add_nonneg (div_nonneg (by positivity) hβ.le)
    (mul_nonneg (exp_pos _).le (add_nonneg (by positivity) (div_nonneg (by positivity) hβ.le)))
  refine ⟨max K₁ K₂, min 1 (β ^ 2 / (2 * (B + 1) ^ 2)), lt_min one_pos (by positivity), ?_⟩
  intro ε hε u hu hL hu0 hu1 x hx
  have hε1 : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
  have hu₀ (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : |u y| ≤ C₀ := by
    have := abs_le_of_convection_of_small zero_lt_one hε.1 hβ (fun y hy ↦ (haβM y hy).1) hB
      (fun y hy ↦ (le_abs_self _).trans (hbB y (Ioo_subset_Icc_self hy)))
      (hε.2.le.trans (min_le_right _ _)) (fun y hy ↦ (hu y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ hu y (Ioo_subset_Icc_self hy))
      (fun y hy ↦ (hL y hy).symm ▸ hfF y (Ioo_subset_Icc_self hy)) y hy
    rwa [hu0, hu1] at this
  have h₁ (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) := abs_deriv_le_of_bvpOperator_eq hε.1 hε1 hα hαβ hB hF
    ha.continuousOn haβM hbB hfF hu hL hu₀ hy
  have h₂ := abs_iteratedDeriv_two_le_of_bvpOperator_eq hε.1 hε1 hα hαβ hB hK₁ hM hB hF
    ha.continuousOn haβM hbB ha' hb' hf' hu hL hu₀ h₁ hx
  exact ⟨(h₁ x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg zero_le_one (mul_nonneg (inv_nonneg.2 hε.1.le) (exp_pos _).le))),
    h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end TauCeti

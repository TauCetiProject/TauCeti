/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Poisson.Dilation
public import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Poisson dilation of holomorphic boundary values

A function holomorphic on the open unit disc and continuous on its closure is recovered from its
boundary values by Poisson dilation: dilating `t ↦ f (toCircle t)` by the radius `ρ` gives
`t ↦ f (ρ * toCircle t)` (`DiffContOnCl.poissonDilation_comp_toCircle`).

The main consequence is a subharmonicity estimate for norms of affine maps. For vectors `x`, `y`
of a complex seminormed space and every exponent `r ≥ 0`, the function `w ↦ ‖x + w • y‖ ^ r` on
the closed disc is dominated by the Poisson dilation of its boundary values
(`TauCeti.norm_add_smul_rpow_le_poissonDilation`). After Hahn–Banach it suffices to treat a
scalar affine function `a + w * b`; the case `a = b = 0` is trivial. When `|b| ≤ |a|` and
`a ≠ 0` this function has no zero in the open disc, so `(1 + (b / a) * w) ^ r` is holomorphic
there and continuous on the closed disc, and its norm is `‖a + w * b‖ ^ r / ‖a‖ ^ r`. When
`|a| ≤ |b|` and `b ≠ 0` the boundary values agree with those of
`‖b‖ * ‖1 + conj (a / b) * w‖`, which dominates `‖a + w * b‖` inside the disc.

This domination lets a scalar hypercontractivity bound for Poisson dilation control the moments of
`x + ρ z • y` for a uniform phase `z`, applied to a small power `r` of the norm. With the `Lˢ`
contractivity of Poisson dilation, `s ≥ 1`, it shows that dilating the circle variable of
`x + z • y` by `ρ ∈ [0, 1]` does not increase the `L^(s r)` norm
(`TauCeti.eLpNorm_add_mul_toCircle_smul_rpow_le`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Corollary 6.6.4 and Theorem 6.6.5, pp. 50–51.
-/

public section

open Complex MeasureTheory Metric
open scoped ComplexConjugate

namespace TauCeti

/-- **Poisson reproduction on the additive circle.** A function holomorphic on the open unit disc
and continuous on its closure is the Poisson dilation of its boundary values. -/
theorem _root_.DiffContOnCl.poissonDilation_comp_toCircle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} (hf : DiffContOnCl ℂ f (ball 0 1)) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (x : UnitAddCircle) :
    poissonDilation ρ (fun t ↦ f (AddCircle.toCircle t)) x =
      f ((ρ : ℂ) * AddCircle.toCircle x) := by
  rcases eq_or_ne ρ 1 with rfl | hρ
  · simp
  have hw : (ρ : ℂ) * AddCircle.toCircle x ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hρ0]
    exact lt_of_le_of_ne hρ1 hρ
  rw [poissonDilation_apply hρ, ← hf.circleAverage_poissonKernel_smul hw,
    ← AddCircle.integral_haarAddCircle_comp_toCircle (T := 1),
    ← integral_sub_left_eq_self _ AddCircle.haarAddCircle x]
  simp [Real.poissonKernel_ofReal_mul_toCircle]

/-- The norm of `1 + c * w` to a power `r > 0` is dominated inside the disc by the Poisson
dilation of its boundary values, when `‖c‖ ≤ 1`. -/
private theorem norm_one_add_mul_rpow_le_poissonDilation {c : ℂ} (hc : ‖c‖ ≤ 1) {r : ℝ}
    (hr : 0 < r) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (x : UnitAddCircle) :
    ‖1 + c * ((ρ : ℂ) * AddCircle.toCircle x)‖ ^ r ≤
      poissonDilation ρ (fun t ↦ ‖1 + c * AddCircle.toCircle t‖ ^ r) x := by
  have hre (w : ℂ) : 1 - ‖c‖ * ‖w‖ ≤ (1 + c * w).re := by
    have := Complex.re_le_norm (-(c * w))
    simp only [Complex.add_re, Complex.one_re, Complex.neg_re, norm_neg, norm_mul] at this ⊢
    linarith
  have hf : DiffContOnCl ℂ (fun w : ℂ ↦ (1 + c * w) ^ (r : ℂ)) (ball 0 1) := by
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · rw [mem_ball_zero_iff] at hw
      refine ((differentiableAt_id.const_mul c).const_add 1 |>.cpow_const
        (Or.inl ?_)).differentiableWithinAt
      nlinarith [hre w, norm_nonneg c, norm_nonneg w]
    · rw [closure_ball 0 one_ne_zero, mem_closedBall_zero_iff] at hw
      refine ((continuousAt_cpow_const_of_re_pos (Or.inl ?_) (by simpa using hr)).comp
        (by fun_prop : ContinuousAt (fun w : ℂ ↦ 1 + c * w) w)).continuousWithinAt
      nlinarith [hre w, norm_nonneg c, norm_nonneg w]
  calc
    _ = ‖poissonDilation ρ (fun t ↦ (1 + c * AddCircle.toCircle t) ^ (r : ℂ)) x‖ := by
      rw [hf.poissonDilation_comp_toCircle hρ0 hρ1, norm_cpow_real]
    _ ≤ _ := (norm_poissonDilation_le hρ0 hρ1 _ x).trans_eq (by simp only [norm_cpow_real])

/-- A nonnegative function on the closed disc that is at most `K * ‖1 + c * w‖`, with equality on
the circle, inherits the Poisson domination of `‖1 + c * w‖ ^ r`. -/
private theorem rpow_le_poissonDilation_of_le_mul {g : ℂ → ℝ} (hg : ∀ w, 0 ≤ g w) {K : ℝ}
    (hK : 0 ≤ K) {c : ℂ} (hc : ‖c‖ ≤ 1) (hle : ∀ w : ℂ, ‖w‖ ≤ 1 → g w ≤ K * ‖1 + c * w‖)
    (heq : ∀ w : ℂ, ‖w‖ = 1 → g w = K * ‖1 + c * w‖) {r : ℝ} (hr : 0 < r) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (x : UnitAddCircle) :
    g ((ρ : ℂ) * AddCircle.toCircle x) ^ r ≤
      poissonDilation ρ (fun t ↦ g (AddCircle.toCircle t) ^ r) x := by
  have hnorm : ‖(ρ : ℂ) * AddCircle.toCircle x‖ ≤ 1 := by
    rwa [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hρ0]
  have hbd : (fun t : UnitAddCircle ↦ g (AddCircle.toCircle t) ^ r) =
      K ^ r • fun t ↦ ‖1 + c * AddCircle.toCircle t‖ ^ r := by
    ext t
    rw [heq _ (Circle.norm_coe _), Pi.smul_apply, smul_eq_mul,
      Real.mul_rpow hK (norm_nonneg _)]
  calc
    _ ≤ (K * ‖1 + c * ((ρ : ℂ) * AddCircle.toCircle x)‖) ^ r :=
      Real.rpow_le_rpow (hg _) (hle _ hnorm) hr.le
    _ ≤ K ^ r * poissonDilation ρ (fun t ↦ ‖1 + c * AddCircle.toCircle t‖ ^ r) x := by
      rw [Real.mul_rpow hK (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (norm_one_add_mul_rpow_le_poissonDilation hc hr hρ0 hρ1 x) (by positivity)
    _ = _ := by rw [hbd, poissonDilation_smul, Pi.smul_apply, smul_eq_mul]

/-- The scalar case of `TauCeti.norm_add_smul_rpow_le_poissonDilation`. -/
private theorem norm_add_mul_rpow_le_poissonDilation (a b : ℂ) {r : ℝ} (hr : 0 < r) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (x : UnitAddCircle) :
    ‖a + ((ρ : ℂ) * AddCircle.toCircle x) * b‖ ^ r ≤
      poissonDilation ρ (fun t ↦ ‖a + AddCircle.toCircle t * b‖ ^ r) x := by
  have hg (w : ℂ) : 0 ≤ ‖a + w * b‖ := norm_nonneg _
  rcases le_total ‖b‖ ‖a‖ with hab | hab
  · -- For `a ≠ 0` there is no zero inside the disc: `a + w * b = a * (1 + (b / a) * w)`.
    rcases eq_or_ne a 0 with rfl | ha
    · obtain rfl : b = 0 := norm_le_zero_iff.mp (by simpa using hab)
      exact rpow_le_poissonDilation_of_le_mul hg le_rfl (c := 0) (by simp)
        (fun w _ ↦ by simp) (fun w _ ↦ by simp) hr hρ0 hρ1 x
    have hfac (w : ℂ) : ‖a + w * b‖ = ‖a‖ * ‖1 + b / a * w‖ := by
      rw [← norm_mul]
      congr 1
      field_simp
    exact rpow_le_poissonDilation_of_le_mul hg (norm_nonneg a)
      (by rw [norm_div]; exact div_le_one_of_le₀ hab (norm_nonneg a))
      (fun w _ ↦ (hfac w).le) (fun w _ ↦ hfac w) hr hρ0 hρ1 x
  · -- Reflect in the circle: compare with `conj b + conj a * w = conj b * (1 + conj (a / b) * w)`.
    rcases eq_or_ne b 0 with rfl | hb
    · obtain rfl : a = 0 := norm_le_zero_iff.mp (by simpa using hab)
      exact rpow_le_poissonDilation_of_le_mul hg le_rfl (c := 0) (by simp)
        (fun w _ ↦ by simp) (fun w _ ↦ by simp) hr hρ0 hρ1 x
    have hfac (w : ℂ) : ‖b‖ * ‖1 + conj (a / b) * w‖ = ‖conj b + conj a * w‖ := by
      rw [← Complex.norm_conj b, ← norm_mul]
      congr 1
      rw [map_div₀]
      field_simp [(map_ne_zero (starRingEnd ℂ)).2 hb]
    have hid (w : ℂ) : ‖conj b + conj a * w‖ ^ 2 =
        ‖a + w * b‖ ^ 2 + (‖b‖ ^ 2 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    refine rpow_le_poissonDilation_of_le_mul hg (norm_nonneg b)
      (by rw [norm_conj, norm_div]; exact div_le_one_of_le₀ hab (norm_nonneg b))
      (fun w hw ↦ ?_) (fun w hw ↦ ?_) hr hρ0 hρ1 x
    · rw [hfac, ← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, hid]
      have := mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) hab 2))
        (sub_nonneg.2 (pow_le_one₀ (n := 2) (norm_nonneg _) hw))
      linarith
    · rw [hfac]
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [hid, hw]
      ring

/-- **Subharmonic domination of affine norms.** For vectors `x`, `y` of a complex seminormed space
and `r ≥ 0`, the function `w ↦ ‖x + w • y‖ ^ r` on the closed unit disc is dominated by the
Poisson dilation of its boundary values. -/
theorem norm_add_smul_rpow_le_poissonDilation {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] (x y : E) {r : ℝ} (hr : 0 ≤ r) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (t : UnitAddCircle) :
    ‖x + ((ρ : ℂ) * AddCircle.toCircle t) • y‖ ^ r ≤
      poissonDilation ρ (fun s ↦ ‖x + (AddCircle.toCircle s : ℂ) • y‖ ^ r) t := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [poissonDilation_const hρ0 hρ1]
  obtain ⟨f, hf1, hfv⟩ := exists_dual_vector'' ℂ (x + ((ρ : ℂ) * AddCircle.toCircle t) • y)
  have hfw (w : ℂ) : f x + w * f y = f (x + w • y) := by rw [map_add, map_smul, smul_eq_mul]
  have hint {g : UnitAddCircle → ℝ} (hg : Continuous g) : Integrable g AddCircle.haarAddCircle :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ = ‖f x + ((ρ : ℂ) * AddCircle.toCircle t) * f y‖ ^ r := by
      rw [hfw, hfv]
      simp
    _ ≤ poissonDilation ρ (fun s ↦ ‖f x + AddCircle.toCircle s * f y‖ ^ r) t :=
      norm_add_mul_rpow_le_poissonDilation _ _ hr hρ0 hρ1 t
    _ ≤ _ := by
      refine poissonDilation_mono hρ0 hρ1
        (hint (by fun_prop (disch := exact fun _ ↦ Or.inr hr.le)))
        (hint (by fun_prop (disch := exact fun _ ↦ Or.inr hr.le))) (fun s ↦ ?_) t
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hr.le
      rw [hfw]
      exact (f.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hf1)

/-- On the additive circle, the `r`-th power of the `L^(s r)` norm of `x + ρ z • y`, `s ≥ 1`, is at
most that of `x + z • y`: the Poisson domination of `‖x + w • y‖ ^ r` and the `Lˢ` contractivity
of Poisson dilation. -/
theorem eLpNorm_add_mul_toCircle_smul_rpow_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] (x y : E) {s : ENNReal} (hs : 1 ≤ s) {r : ℝ} (hr : 0 < r) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    eLpNorm (fun t : UnitAddCircle ↦ x + ((ρ : ℂ) * AddCircle.toCircle t) • y)
        (s * ENNReal.ofReal r) AddCircle.haarAddCircle ^ r ≤
      eLpNorm (fun t : UnitAddCircle ↦ x + (AddCircle.toCircle t : ℂ) • y)
        (s * ENNReal.ofReal r) AddCircle.haarAddCircle ^ r := by
  rw [← eLpNorm_eNorm_rpow (fun t : UnitAddCircle ↦ x + ((ρ : ℂ) * AddCircle.toCircle t) • y)
    (by fun_prop) hr,
    ← eLpNorm_eNorm_rpow (fun t : UnitAddCircle ↦ x + (AddCircle.toCircle t : ℂ) • y)
      (by fun_prop) hr]
  calc
    _ ≤ eLpNorm (poissonDilation ρ fun t ↦ ‖x + (AddCircle.toCircle t : ℂ) • y‖ ^ r)
        s AddCircle.haarAddCircle :=
      eLpNorm_mono_eNorm (by fun_prop) fun t ↦ by
        rw [eNorm_eq_self, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le,
          ← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal ((norm_add_smul_rpow_le_poissonDilation x y hr.le
          hρ0 hρ1 t).trans (le_abs_self _))
    _ ≤ eLpNorm (fun t ↦ ‖x + (AddCircle.toCircle t : ℂ) • y‖ ^ r) s AddCircle.haarAddCircle :=
      eLpNorm_poissonDilation_le hρ0 hρ1
        (Continuous.aestronglyMeasurable (by fun_prop (disch := exact fun _ ↦ Or.inr hr.le))) hs
    _ = _ := by
      refine eLpNorm_congr_eNorm_ae (by fun_prop) (by fun_prop) (.of_forall fun t ↦ ?_)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le, ofReal_norm, eNorm_eq_self]

end TauCeti

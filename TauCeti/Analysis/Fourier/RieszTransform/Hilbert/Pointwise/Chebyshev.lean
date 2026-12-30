/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Moment
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Hilbert transforms of the weighted Chebyshev polynomials

The Chebyshev polynomials `Tₙ`, `Uₙ` are exchanged by the Hilbert transform on `(-1, 1)`, up to the
weight `(1 - y²)^{1/2}`: for `-1 < x < 1`, with principal values at `x`,

`π⁻¹ ∫₋₁¹ Tₙ(y) / ((x - y) (1 - y²)^{1/2}) dy = -U_{n-1}(x)`, and
`π⁻¹ ∫₋₁¹ (1 - y²)^{1/2} Uₙ(y) / (x - y) dy = T_{n+1}(x)`.

For `n = 0` the first integral vanishes: the inverse square root weight is in the kernel of the
Hilbert transform on `(-1, 1)`. This case is computed from the primitive
`(1 - x²)^{-1/2} (log D(y) - log |x - y|)`, `D(y) = 1 - x y + (1 - x²)^{1/2} (1 - y²)^{1/2}`, of
`1 / ((x - y) (1 - y²)^{1/2})`, which is `0` at `y = ± 1`. The other cases follow from the
three-term recurrence of the Chebyshev polynomials.

The functions on `(-1, 1)` are written as indicators, extended by `0` to the real line.

## Main results

* `TauCeti.hasHilbertTransformAt_indicator_sqrt_one_sub_sq_inv`: the Hilbert transform of
  `(1 - y²)^{-1/2}` on `(-1, 1)` is `0` in `(-1, 1)`.
* `TauCeti.hasHilbertTransformAt_indicator_chebyshevT_div_sqrt`: the Hilbert transform of
  `Tₙ(y) (1 - y²)^{-1/2}` on `(-1, 1)` is `-U_{n-1}`.
* `TauCeti.hasHilbertTransformAt_indicator_sqrt_mul_chebyshevU`: the Hilbert transform of
  `(1 - y²)^{1/2} Uₙ(y)` on `(-1, 1)` is `T_{n+1}`.

## References

* F. W. King, *Hilbert Transforms*, Volume 1, Cambridge University Press, 2009, (11.55), p. 530,
  (11.284) and (11.286), p. 567, and (11.288), p. 568.
-/

public section

open Filter MeasureTheory Polynomial Set Topology

namespace TauCeti

variable {x : ℝ}

/-! ### The inverse square root weight -/

/-- The function `D(y) = 1 - x y + (1 - x²)^{1/2} (1 - y²)^{1/2}`. -/
private noncomputable def chebyshevDenom (x y : ℝ) : ℝ :=
  1 - x * y + √(1 - x ^ 2) * √(1 - y ^ 2)

private theorem chebyshevDenom_pos (hx : x ∈ Ioo (-1 : ℝ) 1) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    0 < chebyshevDenom x y := by
  have h : |x * y| < 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg x, abs_lt.2 hx, abs_le.2 hy]
  have := mul_nonneg (Real.sqrt_nonneg (1 - x ^ 2)) (Real.sqrt_nonneg (1 - y ^ 2))
  unfold chebyshevDenom
  linarith [(abs_lt.1 h).2]

private theorem continuous_chebyshevDenom (x : ℝ) : Continuous (chebyshevDenom x) := by
  unfold chebyshevDenom
  fun_prop

/-- The function `(1 - x²)^{-1/2} (log D(y) - log |x - y|)`, a primitive of
`y ↦ 1 / ((x - y) (1 - y²)^{1/2})` on both sides of `x`. -/
private noncomputable def chebyshevPrimitive (x y : ℝ) : ℝ :=
  (√(1 - x ^ 2))⁻¹ * (Real.log (chebyshevDenom x y) - Real.log (x - y))

private theorem hasDerivAt_chebyshevPrimitive (hx : x ∈ Ioo (-1 : ℝ) 1) {y : ℝ}
    (hy : y ∈ Ioo (-1 : ℝ) 1) (hxy : x ≠ y) :
    HasDerivAt (chebyshevPrimitive x) ((x - y)⁻¹ * √(1 - y ^ 2)⁻¹) y := by
  have hs : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hr : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hD := (chebyshevDenom_pos hx (Ioo_subset_Icc_self hy)).ne'
  have hxy' : x - y ≠ 0 := sub_ne_zero.2 hxy
  have h₁ : HasDerivAt (fun y ↦ √(1 - y ^ 2)) (-y / √(1 - y ^ 2)) y := by
    refine (((hasDerivAt_pow 2 y).const_sub 1).sqrt hr.ne').congr_deriv ?_
    field_simp
    ring
  have h₂ : HasDerivAt (chebyshevDenom x)
      (-x + √(1 - x ^ 2) * (-y / √(1 - y ^ 2))) y := by
    refine ((((hasDerivAt_id y).const_mul x).const_sub 1).add
      (h₁.const_mul √(1 - x ^ 2))).congr_deriv ?_
    ring
  refine (((h₂.log hD).sub (((hasDerivAt_id y).const_sub x).log hxy')).const_mul
    (√(1 - x ^ 2))⁻¹).congr_deriv ?_
  have hs' := (Real.sqrt_pos.2 hs).ne'
  have hr' := (Real.sqrt_pos.2 hr).ne'
  have es := Real.sq_sqrt hs.le
  have er := Real.sq_sqrt hr.le
  rw [Real.sqrt_inv]
  simp only [id]
  unfold chebyshevDenom at hD ⊢
  generalize √(1 - x ^ 2) = s at *
  generalize √(1 - y ^ 2) = r at *
  field_simp
  linear_combination -r * es + s * er

private theorem intervalIntegrable_inv_sub_mul_sqrt_one_sub_sq_inv {a b : ℝ} (hab : a ≤ b)
    (ha : -1 ≤ a) (hb : b ≤ 1) (hx : x ∉ Icc a b) :
    IntervalIntegrable (fun y ↦ (x - y)⁻¹ * √(1 - y ^ 2)⁻¹) volume a b := by
  refine (Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv.mono_set ?_).continuousOn_mul ?_
  · rw [uIcc_of_le hab, uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc ha hb
  · rw [uIcc_of_le hab]
    exact ContinuousOn.inv₀ (by fun_prop) fun y hy ↦ sub_ne_zero.2 fun h ↦ hx (h ▸ hy)

private theorem integral_inv_sub_mul_sqrt_one_sub_sq_inv (hx : x ∈ Ioo (-1 : ℝ) 1) {a b : ℝ}
    (hab : a ≤ b) (ha : -1 ≤ a) (hb : b ≤ 1) (hx' : x ∉ Icc a b) :
    ∫ y in Ioo a b, (x - y)⁻¹ * √(1 - y ^ 2)⁻¹ =
      chebyshevPrimitive x b - chebyshevPrimitive x a := by
  have hsub {y : ℝ} (hy : y ∈ Icc a b) : x - y ≠ 0 :=
    sub_ne_zero.2 fun h ↦ hx' (h ▸ hy)
  rw [← TauCeti.intervalIntegral.integral_eq_integral_Ioo_of_le hab]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab ?_ (fun y hy ↦ ?_)
    (intervalIntegrable_inv_sub_mul_sqrt_one_sub_sq_inv hab ha hb hx')
  · unfold chebyshevPrimitive
    refine continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
    · exact (continuous_chebyshevDenom x).continuousOn.log fun y hy ↦
        (chebyshevDenom_pos hx (Icc_subset_Icc ha hb hy)).ne'
    · exact ContinuousOn.log (by fun_prop) fun y ↦ hsub
  · exact hasDerivAt_chebyshevPrimitive hx ⟨ha.trans_lt hy.1, hy.2.trans_le hb⟩
      (sub_ne_zero.1 (hsub (Ioo_subset_Icc_self hy)))

/-- For small `ε`, the truncated Hilbert transform of the inverse square root weight at `x` is
`π⁻¹ (1 - x²)^{-1/2} (log D(x - ε) - log D(x + ε))`. -/
private theorem hilbertTruncated_indicator_sqrt_one_sub_sq_inv (hx : x ∈ Ioo (-1 : ℝ) 1) {ε : ℝ}
    (hε : 0 < ε) (h₁ : -1 ≤ x - ε) (h₂ : x + ε ≤ 1) :
    hilbertTruncated ((Ioo (-1 : ℝ) 1).indicator fun y ↦ √(1 - y ^ 2)⁻¹) ε x =
      Real.pi⁻¹ * ((√(1 - x ^ 2))⁻¹ *
        (Real.log (chebyshevDenom x (x - ε)) - Real.log (chebyshevDenom x (x + ε)))) := by
  have hset : {y : ℝ | ε < |x - y|} ∩ Ioo (-1) 1 = Ioo (-1) (x - ε) ∪ Ioo (x + ε) 1 := by
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, lt_abs, mem_Ioo, mem_union]
    constructor
    · rintro ⟨h | h, h', h''⟩
      · exact .inl ⟨h', by linarith⟩
      · exact .inr ⟨by linarith, h''⟩
    · rintro (h | h)
      · exact ⟨.inl (by linarith [h.2]), h.1, by linarith [h.2]⟩
      · exact ⟨.inr (by linarith [h.1]), by linarith [h.1], h.2⟩
  have hint {a b : ℝ} (hab : a ≤ b) (ha : -1 ≤ a) (hb : b ≤ 1) (hx' : x ∉ Icc a b) :
      IntegrableOn (fun y ↦ (x - y)⁻¹ * √(1 - y ^ 2)⁻¹) (Ioo a b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1
      (intervalIntegrable_inv_sub_mul_sqrt_one_sub_sq_inv hab ha hb hx')
  have hl : x ∉ Icc (-1) (x - ε) := fun h ↦ by linarith [h.2]
  have hr : x ∉ Icc (x + ε) 1 := fun h ↦ by linarith [h.1]
  have hp₁ : chebyshevPrimitive x 1 = 0 := by
    simp [chebyshevPrimitive, chebyshevDenom, ← Real.log_neg_eq_log (x - 1)]
  have hp₂ : chebyshevPrimitive x (-1) = 0 := by
    simp [chebyshevPrimitive, chebyshevDenom, add_comm]
  simp only [hilbertTruncated_def, smul_eq_mul,
    ← indicator_mul_right _ (fun y ↦ (x - y)⁻¹)]
  rw [setIntegral_indicator measurableSet_Ioo, hset, setIntegral_union
      (Set.disjoint_left.2 fun y h h' ↦ by linarith [h.2, h'.1]) measurableSet_Ioo
      (hint h₁ le_rfl (by linarith [hx.2]) hl) (hint h₂ (by linarith [hx.1]) le_rfl hr),
    integral_inv_sub_mul_sqrt_one_sub_sq_inv hx h₁ le_rfl (by linarith [hx.2]) hl,
    integral_inv_sub_mul_sqrt_one_sub_sq_inv hx h₂ (by linarith [hx.1]) le_rfl hr, hp₁, hp₂]
  simp only [chebyshevPrimitive, sub_sub_cancel, sub_add_cancel_left, Real.log_neg_eq_log]
  ring

/-- The Hilbert transform of the inverse square root weight `(1 - y²)^{-1/2}` on `(-1, 1)` vanishes
in `(-1, 1)` (King (11.55)). -/
theorem hasHilbertTransformAt_indicator_sqrt_one_sub_sq_inv (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun y ↦ √(1 - y ^ 2)⁻¹) 0 x := by
  rw [hasHilbertTransformAt_iff_tendsto]
  have hD := (chebyshevDenom_pos hx (Ioo_subset_Icc_self hx)).ne'
  have hlog (c : ℝ) : Tendsto (fun ε : ℝ ↦ Real.log (chebyshevDenom x (x + c * ε))) (𝓝[>] 0)
      (𝓝 (Real.log (chebyshevDenom x x))) := by
    have : Tendsto (fun ε : ℝ ↦ chebyshevDenom x (x + c * ε)) (𝓝 0)
        (𝓝 (chebyshevDenom x x)) := by
      have h : Tendsto (fun ε : ℝ ↦ x + c * ε) (𝓝 0) (𝓝 x) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      exact ((continuous_chebyshevDenom x).tendsto x).comp h
    exact (this.log hD).mono_left nhdsWithin_le_nhds
  have hlim := (((hlog (-1)).sub (hlog 1)).const_mul (√(1 - x ^ 2))⁻¹).const_mul Real.pi⁻¹
  rw [sub_self, mul_zero, mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min (neg_lt_iff_pos_add'.1 hx.1) (sub_pos.2 hx.2))]
    with ε hε
  obtain ⟨h₁, h₂⟩ := lt_min_iff.1 hε.2
  rw [hilbertTruncated_indicator_sqrt_one_sub_sq_inv hx hε.1 (by linarith) (by linarith)]
  simp [sub_eq_add_neg]

/-! ### The Chebyshev polynomials -/

private theorem integrable_indicator_div_sqrt_one_sub_sq {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable ((Ioo (-1 : ℝ) 1).indicator fun y ↦ g y / √(1 - y ^ 2)) := by
  have h := Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv.continuousOn_mul
    hg.continuousOn
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at h
  rw [integrable_indicator_iff measurableSet_Ioo]
  simpa only [Real.sqrt_inv, ← div_eq_mul_inv] using h

private theorem integral_indicator_div_sqrt_one_sub_sq (g : ℝ → ℝ) :
    ∫ y, (Ioo (-1 : ℝ) 1).indicator (fun y ↦ g y / √(1 - y ^ 2)) y =
      ∫ y, g y ∂Chebyshev.measureT := by
  rw [integral_indicator measurableSet_Ioo, Chebyshev.integral_measureT,
    TauCeti.intervalIntegral.integral_eq_integral_Ioo_of_le (by norm_num)]
  simp only [Real.sqrt_inv, div_eq_mul_inv]

/-- **The Hilbert transforms of the weighted Chebyshev polynomials of the first kind**
(King (11.286)): for `-1 < x < 1`, the Hilbert transform of `Tₙ(y) (1 - y²)^{-1/2}` on `(-1, 1)` is
`-U_{n-1}(x)`, where `U_{-1} = 0`. -/
theorem hasHilbertTransformAt_indicator_chebyshevT_div_sqrt (n : ℕ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasHilbertTransformAt
      ((Ioo (-1 : ℝ) 1).indicator fun y ↦ (Chebyshev.T ℝ n).eval y / √(1 - y ^ 2))
      (-(Chebyshev.U ℝ ((n : ℤ) - 1)).eval x) x := by
  have h₀ : HasHilbertTransformAt
      ((Ioo (-1 : ℝ) 1).indicator fun y ↦ (Chebyshev.T ℝ 0).eval y / √(1 - y ^ 2)) 0 x := by
    simpa [Real.sqrt_inv] using hasHilbertTransformAt_indicator_sqrt_one_sub_sq_inv hx
  have hint (m : ℤ) := integrable_indicator_div_sqrt_one_sub_sq
    (Polynomial.continuous (Chebyshev.T ℝ m))
  induction n using Nat.twoStepInduction with
  | zero => simpa using h₀
  | one =>
    convert h₀.of_three_term (a := 1) (b := 0) h₀ (hint 0) (hint 0)
      (h := (Ioo (-1 : ℝ) 1).indicator fun y ↦ (Chebyshev.T ℝ (1 : ℕ)).eval y / √(1 - y ^ 2))
      (fun y ↦ ?_) using 1
    · rw [integral_indicator_div_sqrt_one_sub_sq, Chebyshev.integral_eval_T_real_measureT_zero]
      simp [Real.pi_ne_zero]
    · by_cases hy : y ∈ Ioo (-1 : ℝ) 1 <;> simp [hy, div_eq_mul_inv]
  | more n ih₀ ih₁ =>
    convert ih₁.of_three_term (a := 2) (b := 1) ih₀ (hint _) (hint _)
      (h := (Ioo (-1 : ℝ) 1).indicator fun y ↦
        (Chebyshev.T ℝ (n + 2 : ℕ)).eval y / √(1 - y ^ 2))
      (fun y ↦ ?_) using 1
    · rw [integral_indicator_div_sqrt_one_sub_sq,
        Chebyshev.integral_eval_T_real_measureT_of_ne_zero (by omega)]
      have h := congrArg (eval x) (Chebyshev.U_add_two ℝ ((n : ℤ) - 1))
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at h
      push_cast
      rw [show (n : ℤ) + 2 - 1 = n - 1 + 2 by ring, show (n : ℤ) + 1 - 1 = n - 1 + 1 by ring, h]
      simp only [smul_eq_mul]
      ring
    · by_cases hy : y ∈ Ioo (-1 : ℝ) 1
      · simp only [hy, indicator_of_mem, smul_eq_mul]
        push_cast
        rw [Chebyshev.T_add_two]
        simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
        ring
      · simp [hy]

/-- **The Hilbert transforms of the weighted Chebyshev polynomials of the second kind**
(King (11.288)): for `-1 < x < 1`, the Hilbert transform of `(1 - y²)^{1/2} Uₙ(y)` on `(-1, 1)` is
`T_{n+1}(x)`. -/
theorem hasHilbertTransformAt_indicator_sqrt_mul_chebyshevU (n : ℕ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasHilbertTransformAt
      ((Ioo (-1 : ℝ) 1).indicator fun y ↦ √(1 - y ^ 2) * (Chebyshev.U ℝ n).eval y)
      ((Chebyshev.T ℝ (n + 1)).eval x) x := by
  have hint (m : ℕ) := (integrable_indicator_div_sqrt_one_sub_sq
    (Polynomial.continuous (Chebyshev.T ℝ m))).eventually_integrableOn_inv_sub_smul x
  convert ((hasHilbertTransformAt_indicator_chebyshevT_div_sqrt n hx).sub
    (hasHilbertTransformAt_indicator_chebyshevT_div_sqrt (n + 2) hx) (hint n)
      (hint (n + 2))).const_smul (1 / 2 : ℝ) using 1
  · ext y
    by_cases hy : y ∈ Ioo (-1 : ℝ) 1
    · have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      have hs := (Real.sqrt_pos.2 hpos).ne'
      have h₁ := congrArg (eval y) (Chebyshev.one_sub_X_sq_mul_U_eq_pol_in_T ℝ n)
      have h₂ := congrArg (eval y) (Chebyshev.T_add_two ℝ n)
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X, eval_pow, eval_one] at h₁ h₂
      simp only [hy, indicator_of_mem, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      push_cast
      field_simp
      rw [Real.sq_sqrt hpos.le]
      linear_combination 2 * h₁ - h₂
    · simp [hy]
  · have h := congrArg (eval x) (Chebyshev.two_mul_T_eq_U_sub_U ℝ ((n : ℤ) - 1))
    simp only [eval_sub, eval_mul, eval_ofNat] at h
    push_cast
    rw [show (n : ℤ) + 2 - 1 = n - 1 + 2 by ring, smul_eq_mul]
    rw [show (n : ℤ) + 1 = n - 1 + 2 by ring]
    linear_combination h / 2

end TauCeti

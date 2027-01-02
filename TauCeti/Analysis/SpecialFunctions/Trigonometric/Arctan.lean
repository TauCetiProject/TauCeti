/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.PSeries.Shifted
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Order.Hom.Set

/-!
# Complementary arctangents, bounds, and trigonometric identities

Mathlib's `Real.arctan_inv_of_pos` gives `arctan x⁻¹ = π / 2 - arctan x`; the quotient form
`arctan (u / v) + arctan (v / u) = π / 2` that occurs when the two legs of a right angle are named
separately is not stated there.

## Main results

* `Real.tanPartialHomeomorph_source`, `Real.tanPartialHomeomorph_target`: the source
  `Ioo (-(π / 2)) (π / 2)` and target `univ` of Mathlib's `Real.tanPartialHomeomorph`.
* `Real.tanOrderIso_apply`, `Real.coe_tanOrderIso_symm`: Mathlib's `Real.tanOrderIso` evaluates
  to `tan`, and its inverse to `arctan`.
* `Real.abs_tan_lt_one`, `Real.abs_tan_le_one`: `|tan t| < 1` for `|t| < π / 4`, and `|tan t| ≤ 1`
  for `|t| ≤ π / 4`.
* `Real.abs_arctan_lt_pi_div_two`: `|arctan x| < π / 2`, the two bounds of `Real.arctan_mem_Ioo`
  in absolute-value form, as used to dominate integrals of `arctan`.
* `Real.isOpenEmbedding_arctan`: `arctan` is an open embedding.
* `Real.abs_arctan_sub_self_le`: `|arctan x - x| ≤ |x| ^ 3`, the cubic remainder of the first-order
  Taylor approximation `arctan x ≈ x`, with constant `1`.
* `Real.self_sub_cube_div_three_le_arctan`: the lower Taylor bound `x - x³ / 3 ≤ arctan x`
  for `0 ≤ x`.
* `Real.norm_div_add_one_sub_arctan_le`, `Real.summable_div_add_one_sub_arctan`: a cubic bound
  and summability for `η/(n + 1) − arctan(η/(n + 1))`.
* `Real.arctan_div_add_arctan_div`: the quotient form of the complementary-angle law.
* `Real.sin_two_mul_arctan`: `sin (2 arctan x) = 2 x / (1 + x²)`.
* `Real.cos_arctan_div`, `Real.sin_arctan_div`: the cosine and sine of the arctangent of
  a signed leg over a positive leg, expressed as ratios to the hypotenuse.
* `Real.exists_int_eq_arctan_tan_add`: where `cos t ≠ 0`, `t = arctan (tan t) + k π` for an
  integer `k`.
* `Real.tendsto_arctan_div_nhdsNE_zero`: `arctan x / x → 1` as `x → 0`, the arctangent
  counterpart of Mathlib's `Real.tendsto_sin_div_nhdsNE_zero`.
* `Real.tendsto_arctan_div_nhdsGT_zero`: `arctan (c / η) → (π / 2) * sign c` as `η → 0⁺`.
* `Real.tendsto_arctan_div_of_tendsto_nhdsGT_zero`: along any filter, `arctan (f / g) → (π / 2) *
  sign c` when `f → c ≠ 0` and `g → 0⁺`.
* `TauCeti.arctan_corner_sum_eq_two_mul_pi_mul_I`: the four corner angles of a rectangle straddling
  the imaginary axis sum to a full turn.
* `TauCeti.exists_contDiff_range_eq_ball_surjective_fderiv`: the coordinatewise rescaled arctangent
  `s ↦ (2 ε / π) arctan (s i)` is an analytic map of `ι → ℝ` onto the ball `‖t‖ < ε` of the sup
  norm whose derivative is onto at every point.
-/

public section

open Complex Filter

open scoped Real Topology

namespace Real

/-- The source of `Real.tanPartialHomeomorph` is `Ioo (-(π / 2)) (π / 2)`. -/
@[simp] theorem tanPartialHomeomorph_source :
    tanPartialHomeomorph.source = Set.Ioo (-(π / 2)) (π / 2) :=
  rfl

/-- The target of `Real.tanPartialHomeomorph` is `univ`. -/
@[simp] theorem tanPartialHomeomorph_target : tanPartialHomeomorph.target = Set.univ :=
  rfl

/-- `|tan t| < 1` for `|t| < π / 4`. -/
theorem abs_tan_lt_one {t : ℝ} (ht : |t| < π / 4) : |tan t| < 1 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 ht
  have := pi_pos
  have h₃ := tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) h₁
  have h₄ := tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) h₂
  rw [tan_neg, tan_pi_div_four] at h₃
  rw [tan_pi_div_four] at h₄
  exact abs_lt.2 ⟨h₃, h₄⟩

/-- `|tan t| ≤ 1` for `|t| ≤ π / 4`. -/
theorem abs_tan_le_one {t : ℝ} (ht : |t| ≤ π / 4) : |tan t| ≤ 1 := by
  rcases ht.lt_or_eq with h | h
  · exact (abs_tan_lt_one h).le
  · rcases eq_or_eq_neg_of_abs_eq h with rfl | rfl <;> simp

/-- Evaluation of Mathlib's `Real.tanOrderIso`, which has no evaluation lemma there: it is `tan`.
-/
@[simp] theorem tanOrderIso_apply (x : Set.Ioo (-(π / 2)) (π / 2)) :
    tanOrderIso x = tan x := by
  simp [tanOrderIso]

/-- Evaluation of the inverse of `Real.tanOrderIso`: it is `arctan`, which Mathlib defines as
this inverse. -/
@[simp] theorem coe_tanOrderIso_symm (x : ℝ) : (tanOrderIso.symm x : ℝ) = arctan x :=
  rfl

/-- The arctangent is bounded in absolute value by `π / 2`. -/
theorem abs_arctan_lt_pi_div_two (x : ℝ) : |arctan x| < π / 2 :=
  abs_lt.2 (arctan_mem_Ioo x)

/-- The arctangent is an open embedding of `ℝ` onto `Ioo (-(π / 2)) (π / 2)`. -/
theorem isOpenEmbedding_arctan : Topology.IsOpenEmbedding arctan :=
  isOpen_Ioo.isOpenEmbedding_subtypeVal.comp tanOrderIso.symm.toHomeomorph.isOpenEmbedding

/-- The sine of twice the arctangent: `sin (2 arctan x) = 2 x / (1 + x²)`. -/
theorem sin_two_mul_arctan (x : ℝ) : sin (2 * arctan x) = 2 * x / (1 + x ^ 2) := by
  rw [sin_two_mul, sin_arctan, cos_arctan]
  calc 2 * (x / √(1 + x ^ 2)) * (1 / √(1 + x ^ 2)) = 2 * x / (√(1 + x ^ 2) * √(1 + x ^ 2)) := by
        ring
    _ = 2 * x / (1 + x ^ 2) := by rw [mul_self_sqrt (by positivity)]

/-- `arctan x = x + O(|x| ^ 3)` with constant `1`: `|arctan x - x| ≤ |x| ^ 3`. By the mean value
theorem, since `|arctan' u - 1| = u ^ 2 / (1 + u ^ 2) ≤ x ^ 2` for `|u| ≤ |x|`. -/
theorem abs_arctan_sub_self_le (x : ℝ) : |arctan x - x| ≤ |x| ^ 3 := by
  have hderiv : ∀ u ∈ Metric.closedBall (0 : ℝ) |x|, HasDerivWithinAt
      (fun u ↦ arctan u - u) ((1 + u ^ 2)⁻¹ - 1) (Metric.closedBall 0 |x|) u :=
    fun u _ ↦ ((hasDerivAt_arctan' u).sub (hasDerivAt_id u)).hasDerivWithinAt
  have hbound : ∀ u ∈ Metric.closedBall (0 : ℝ) |x|, ‖(1 + u ^ 2)⁻¹ - 1‖ ≤ |x| ^ 2 := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right, norm_eq_abs] at hu
    have heq : (1 + u ^ 2)⁻¹ - 1 = -(u ^ 2 / (1 + u ^ 2)) := by
      field_simp
      ring
    rw [heq, norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    calc u ^ 2 / (1 + u ^ 2) ≤ u ^ 2 := div_le_self (sq_nonneg u) (by nlinarith)
      _ = |u| ^ 2 := (sq_abs u).symm
      _ ≤ |x| ^ 2 := pow_le_pow_left₀ (abs_nonneg u) hu 2
  have h := (convex_closedBall (0 : ℝ) |x|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (x := 0) (y := x) hderiv hbound (Metric.mem_closedBall_self (abs_nonneg x)) (by simp)
  simpa [pow_succ] using h

/-- The cubic Taylor polynomial is a lower bound for the arctangent on `[0, ∞)`. -/
theorem self_sub_cube_div_three_le_arctan {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 ≤ arctan x := by
  have hd (t : ℝ) : HasDerivAt (fun u ↦ arctan u - u + u ^ 3 / 3)
      (t ^ 4 / (1 + t ^ 2)) t := by
    convert (((hasDerivAt_arctan t).sub (hasDerivAt_id t)).add
      (((hasDerivAt_id t).pow 3).div_const 3)) using 1
    · ext u
      simp
    · norm_num
      field_simp
      ring
  have hm : MonotoneOn (fun u ↦ arctan u - u + u ^ 3 / 3) (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (by fun_prop) (fun t _ ↦ (hd t).hasDerivWithinAt) (fun t _ ↦ by positivity)
  have h := hm (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  simp only [arctan_zero, sub_self, zero_pow (by decide : 3 ≠ 0), zero_div, add_zero] at h
  linarith

/-- The terms `η/(n + 1) − arctan(η/(n + 1))` are bounded by `|η|³/(n + 1)³`. -/
theorem norm_div_add_one_sub_arctan_le (η : ℝ) (n : ℕ) :
    ‖η / ((n : ℝ) + 1) - Real.arctan (η / ((n : ℝ) + 1))‖ ≤ |η| ^ 3 / ((n : ℝ) + 1) ^ 3 := by
  rw [Real.norm_eq_abs, abs_sub_comm]
  refine (Real.abs_arctan_sub_self_le _).trans_eq ?_
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), div_pow]

/-- The series `∑_{n≥1} (η/n − arctan(η/n))` converges. -/
theorem summable_div_add_one_sub_arctan (η : ℝ) :
    Summable fun n : ℕ => η / ((n : ℝ) + 1) - Real.arctan (η / ((n : ℝ) + 1)) :=
  .of_norm_bounded (summable_div_natCast_add_one_pow_three _) (norm_div_add_one_sub_arctan_le η)

/-- **Complementary angles, in quotient form.**  When `u / v` is positive (for instance when `u`
and `v` are both positive) the angles `arctan (u / v)` and `arctan (v / u)` are complementary. -/
theorem arctan_div_add_arctan_div {u v : ℝ} (h : 0 < u / v) :
    arctan (u / v) + arctan (v / u) = π / 2 := by
  rw [← inv_div u v, arctan_inv_of_pos h]
  ring

/-- `arctan x / x → 1` as `x → 0`: the derivative of the arctangent at `0` is `1`. -/
theorem tendsto_arctan_div_nhdsNE_zero : Tendsto (fun x : ℝ ↦ arctan x / x) (𝓝[≠] 0) (𝓝 1) := by
  simpa [div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_arctan 0)

/-- If `f → c ≠ 0` and `g → 0⁺` along a filter `l`, then `arctan (f / g)` tends to `π / 2` times
the sign of `c` along `l`. -/
theorem tendsto_arctan_div_of_tendsto_nhdsGT_zero {ι : Type*} {l : Filter ι} {f g : ι → ℝ}
    {c : ℝ} (hf : Tendsto f l (𝓝 c)) (hc : c ≠ 0) (hg : Tendsto g l (𝓝[>] 0)) :
    Tendsto (fun t => arctan (f t / g t)) l (𝓝 (π / 2 * Real.sign c)) := by
  simp_rw [div_eq_mul_inv]
  rcases hc.lt_or_gt with hc | hc
  · rw [Real.sign_of_neg hc, mul_neg_one]
    exact (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (hf.neg_mul_atTop hc (tendsto_inv_nhdsGT_zero.comp hg))
  · rw [Real.sign_of_pos hc, mul_one]
    exact (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (hf.pos_mul_atTop hc (tendsto_inv_nhdsGT_zero.comp hg))

/-- As `η → 0⁺`, `arctan (c / η)` tends to `π / 2` times the sign of `c`. -/
theorem tendsto_arctan_div_nhdsGT_zero (c : ℝ) :
    Tendsto (fun η : ℝ => arctan (c / η)) (𝓝[>] 0) (𝓝 (π / 2 * Real.sign c)) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact tendsto_arctan_div_of_tendsto_nhdsGT_zero tendsto_const_nhds hc tendsto_id

/-- A real number whose cosine does not vanish differs from the arctangent of its tangent by an
integer multiple of `π`. -/
theorem exists_int_eq_arctan_tan_add {t : ℝ} (h : cos t ≠ 0) :
    ∃ k : ℤ, t = arctan (tan t) + k * π := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = ⌊t / π + 1 / 2⌋ := ⟨_, rfl⟩
  have h1 := Int.floor_le (t / π + 1 / 2)
  have h2 := Int.lt_floor_add_one (t / π + 1 / 2)
  rw [← hk] at h1 h2
  have hlo : -(π / 2) ≤ t - k * π := by
    have h := mul_le_mul_of_nonneg_right h1 pi_pos.le
    rw [add_mul, div_mul_cancel₀ _ pi_ne_zero] at h
    linarith
  have hhi : t - k * π < π / 2 := by
    have h := mul_lt_mul_of_pos_right h2 pi_pos
    rw [add_mul, add_mul, div_mul_cancel₀ _ pi_ne_zero] at h
    linarith
  have hne : -(π / 2) ≠ t - k * π := fun he ↦ h <| by
    rw [show t = -(π / 2) + k * π by linarith, cos_add_int_mul_pi, cos_neg, cos_pi_div_two,
      mul_zero]
  refine ⟨k, ?_⟩
  rw [← tan_periodic.sub_int_mul_eq k, arctan_tan (lt_of_le_of_ne hlo hne) hhi]
  ring

/-- The cosine of the arctangent of a signed leg over a positive leg is the ratio of the
positive leg to the hypotenuse. -/
theorem cos_arctan_div {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (a : ℝ)
    (hsq : r ^ 2 = b ^ 2 + a ^ 2) : cos (arctan (a / b)) = b / r := by
  rw [cos_arctan, sqrt_one_add_div_sq hb a, ← hsq, sqrt_sq hr.le]
  field_simp

/-- The sine of the arctangent of a signed leg over a positive leg is the ratio of the
signed leg to the hypotenuse. -/
theorem sin_arctan_div {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (a : ℝ)
    (hsq : r ^ 2 = b ^ 2 + a ^ 2) : sin (arctan (a / b)) = a / r := by
  rw [sin_arctan, sqrt_one_add_div_sq hb a, ← hsq, sqrt_sq hr.le]
  field_simp

end Real

namespace TauCeti

/-- **The corner angles of a rectangle sum to a full turn.**  For a rectangle with vertical sides at
`-B < 0 < c` and horizontal sides at heights `±T`, the four angles subtended at the origin combine
to `2π i`. -/
theorem arctan_corner_sum_eq_two_mul_pi_mul_I {c B T : ℝ} (hc : 0 < c) (hB : 0 < B)
    (hT : 0 < T) :
    2 * I * ((Real.arctan (c / T) : ℂ) - (Real.arctan (-B / T) : ℂ))
      + I * (2 * (Real.arctan (T / c) : ℂ)) - I * (2 * (Real.arctan (T / -B) : ℂ))
      = 2 * π * I := by
  have hc' : (Real.arctan (c / T) : ℂ) + Real.arctan (T / c) = π / 2 :=
    mod_cast Real.arctan_div_add_arctan_div (div_pos hc hT)
  have hB' : (Real.arctan (B / T) : ℂ) + Real.arctan (T / B) = π / 2 :=
    mod_cast Real.arctan_div_add_arctan_div (div_pos hB hT)
  rw [neg_div, Real.arctan_neg, div_neg, Real.arctan_neg]
  push_cast
  linear_combination (2 * I) * hc' + (2 * I) * hB'

open scoped ContDiff in
/-- The coordinatewise rescaled arctangent `s ↦ (2 ε / π) arctan (s i)` is an analytic map of
`ι → ℝ` onto the ball `‖t‖ < ε` of the sup norm whose derivative is onto at every point. It turns a
family of maps that is submersive in the parameters on that ball into one that is submersive at
every parameter. -/
theorem exists_contDiff_range_eq_ball_surjective_fderiv {ι : Type*} [Fintype ι] {ε : ℝ}
    (hε : 0 < ε) :
    ∃ σ : (ι → ℝ) → ι → ℝ, ContDiff ℝ ω σ ∧ Set.range σ = Metric.ball 0 ε ∧
      ∀ s, Function.Surjective (fderiv ℝ σ s) := by
  set c : ℝ := 2 * ε / π with hc_def
  have hcpos : 0 < c := by positivity
  have hcε : c * (π / 2) = ε := by
    have := Real.pi_ne_zero
    rw [hc_def]
    field_simp
  -- `σ s = (c arctan (s i))ᵢ` and its diagonal derivative `L s`, with entries `c / (1 + s i ^ 2)`.
  let σ : (ι → ℝ) → ι → ℝ := fun s i ↦ c * Real.arctan (s i)
  let L : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ := fun s ↦
    ContinuousLinearMap.pi fun i ↦ (c * (1 + s i ^ 2)⁻¹) • ContinuousLinearMap.proj i
  have hσL (s : ι → ℝ) : HasFDerivAt σ (L s) s := hasFDerivAt_pi.2 fun i ↦ by
    -- Elaborated without the expected type, which would split `c * arctan (s i)` at the product.
    have h :=
      ((Real.hasDerivAt_arctan' (s i)).const_mul c).comp_hasFDerivAt s
        (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι ↦ ℝ) i s)
    exact h
  -- `σ` takes values in the ball, and every time in the ball is `σ` of its rescaled tangent.
  have hσball (s : ι → ℝ) : σ s ∈ Metric.ball 0 ε := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hε]
    intro i
    rw [Real.norm_eq_abs, abs_lt]
    have h₁ := Real.neg_pi_div_two_lt_arctan (s i)
    have h₂ := Real.arctan_lt_pi_div_two (s i)
    constructor <;> nlinarith
  refine ⟨σ, contDiff_pi.2 fun i ↦ contDiff_const.mul
    (Real.contDiff_arctan.comp (contDiff_apply ℝ (fun _ ↦ ℝ) i)),
    (Set.range_subset_iff.2 hσball).antisymm fun t ht ↦ ?_, fun s w ↦ ?_⟩
  · refine ⟨fun i ↦ Real.tan (t i / c), funext fun i ↦ ?_⟩
    have hti := (pi_norm_lt_iff hε).1 (mem_ball_zero_iff.1 ht) i
    rw [Real.norm_eq_abs, abs_lt] at hti
    simp only [σ]
    rw [Real.arctan_tan (by rw [lt_div_iff₀ hcpos]; nlinarith)
      (by rw [div_lt_iff₀ hcpos]; nlinarith)]
    field_simp
  · rw [(hσL s).fderiv]
    exact ⟨fun i ↦ (c * (1 + s i ^ 2)⁻¹)⁻¹ * w i, funext fun i ↦ by
      have : c * (1 + s i ^ 2)⁻¹ ≠ 0 := by positivity
      exact mul_inv_cancel_left₀ this (w i)⟩

end TauCeti

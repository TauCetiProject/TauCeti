/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.EllipticSecondKindThetaIdentity
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Heat-equation identities for the elliptic second-kind theta formula

This file isolates the higher theta derivatives used in the cusp-local Gauss equation.
-/

public section

open Complex
open Topology
open scoped Manifold MatrixGroups Real UpperHalfPlane

namespace TauCeti.ModularForm

open Filter
open PowerSeries

/-- The second elliptic-variable logarithmic derivatives of theta-two and theta-three differ
by the fourth power of theta-four. -/
theorem thetaTwo_second_ratio_sub_thetaThree_second_ratio {τ : ℂ}
    (hτ : 0 < τ.im) :
    iteratedDeriv 2 (fun z ↦ jacobiThetaTwo z τ) 0 / jacobiThetaTwo 0 τ -
        iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) 0 / jacobiThetaThree 0 τ =
      -jacobiThetaFour 0 τ ^ 4 := by
  let θ₁ : ℂ → ℂ := fun z ↦ jacobiThetaOne z τ
  let θ₂ : ℂ → ℂ := fun z ↦ jacobiThetaTwo z τ
  let θ₃ : ℂ → ℂ := fun z ↦ jacobiThetaThree z τ
  let θ₄ : ℂ → ℂ := fun z ↦ jacobiThetaFour z τ
  have c₁ : ContDiffAt ℂ 2 θ₁ 0 := (differentiable_jacobiThetaOne hτ).contDiff.contDiffAt
  have c₂ : ContDiffAt ℂ 2 θ₂ 0 := (differentiable_jacobiThetaTwo hτ).contDiff.contDiffAt
  have c₃ : ContDiffAt ℂ 2 θ₃ 0 := (differentiable_jacobiThetaThree hτ).contDiff.contDiffAt
  have hEq : (fun z ↦ θ₄ 0 ^ 2 * (θ₁ z * θ₁ z)) =
      fun z ↦ θ₂ 0 ^ 2 * (θ₃ z * θ₃ z) - θ₃ 0 ^ 2 * (θ₂ z * θ₂ z) := by
    funext z
    have h := jacobiThetaOne_add_mul_jacobiThetaOne_sub z 0 τ
    simp only [add_zero, sub_zero] at h
    dsimp only [θ₁, θ₂, θ₃, θ₄]
    linear_combination h
  have cR1 : ContDiffAt ℂ 2 (fun z ↦ θ₂ 0 ^ 2 * (θ₃ z * θ₃ z)) 0 := by fun_prop
  have cR2 : ContDiffAt ℂ 2 (fun z ↦ θ₃ 0 ^ 2 * (θ₂ z * θ₂ z)) 0 := by fun_prop
  have hsquare (f : ℂ → ℂ) (C : ℂ) (cf : ContDiffAt ℂ 2 f 0) :
      iteratedDeriv 2 (fun z ↦ C * (f z * f z)) 0 =
        C * (2 * f 0 * iteratedDeriv 2 f 0 + 2 * deriv f 0 ^ 2) := by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_two_fun_mul cf cf]
    ring
  have h := congrArg (fun f : ℂ → ℂ ↦ iteratedDeriv 2 f 0) hEq
  rw [hsquare θ₁ (θ₄ 0 ^ 2) c₁, iteratedDeriv_fun_sub cR1 cR2,
    hsquare θ₃ (θ₂ 0 ^ 2) c₃, hsquare θ₂ (θ₃ 0 ^ 2) c₂] at h
  have e₂ : Function.Even θ₂ := fun z ↦ jacobiThetaTwo_neg z τ
  have e₃ : Function.Even θ₃ := fun z ↦ jacobiThetaThree_neg z τ
  have hd₂ : deriv θ₂ 0 = 0 := e₂.deriv_zero
  have hd₃ : deriv θ₃ 0 = 0 := e₃.deriv_zero
  have hθ₁ : θ₁ 0 = 0 := jacobiThetaOne_zero τ
  have hd₁ : deriv θ₁ 0 = θ₂ 0 * θ₃ 0 * θ₄ 0 := by
    simpa only [θ₁, θ₂, θ₃, θ₄] using deriv_jacobiThetaOne_zero τ
  rw [hd₂, hd₃, hθ₁, hd₁] at h
  have h2 := jacobiThetaTwo_zero_ne_zero hτ
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  dsimp only [θ₁, θ₂, θ₃, θ₄] at h
  field_simp [h2, h3]
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero h2) h3)
  ring_nf at h ⊢
  linear_combination h

private theorem iteratedDeriv_two_thetaThree_shift_mul {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    iteratedDeriv 2 (fun z ↦ jacobiThetaThree (z + w) τ * jacobiThetaThree (z - w) τ) 0 =
      2 * jacobiThetaThree w τ * iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) w -
        2 * deriv (fun z ↦ jacobiThetaThree z τ) w ^ 2 := by
  let θ₃ : ℂ → ℂ := fun z ↦ jacobiThetaThree z τ
  have c₃ : ContDiff ℂ 2 θ₃ := (differentiable_jacobiThetaThree hτ).contDiff
  have e₃ : Function.Even θ₃ := fun z ↦ jacobiThetaThree_neg z τ
  have cp : ContDiffAt ℂ 2 (fun z ↦ θ₃ (z + w)) 0 := c₃.contDiffAt.comp 0 (by fun_prop)
  have cm : ContDiffAt ℂ 2 (fun z ↦ θ₃ (z - w)) 0 := c₃.contDiffAt.comp 0 (by fun_prop)
  change iteratedDeriv 2 (fun z ↦ θ₃ (z + w) * θ₃ (z - w)) 0 = _
  rw [iteratedDeriv_two_fun_mul cp cm]
  simp only [zero_add, zero_sub, iteratedDeriv_comp_add_const,
    iteratedDeriv_comp_sub_const, deriv_comp_add_const, deriv_comp_sub_const]
  have hderiv : deriv θ₃ (-w) = -deriv θ₃ w :=
    TauCeti.deriv_neg_eq_neg_of_eventually_even (Filter.Eventually.of_forall e₃)
  have e₃d : Function.Odd (deriv θ₃) := fun x ↦
    TauCeti.deriv_neg_eq_neg_of_eventually_even (Filter.Eventually.of_forall e₃)
  have hsecond : iteratedDeriv 2 θ₃ (-w) = iteratedDeriv 2 θ₃ w := by
    simp only [iteratedDeriv_succ]
    exact TauCeti.deriv_neg_eq_of_eventually_odd (Filter.Eventually.of_forall e₃d)
  rw [e₃ w, hderiv, hsecond]
  ring

private theorem iteratedDeriv_two_fun_sq (f : ℂ → ℂ) (cf : ContDiffAt ℂ 2 f 0) :
    iteratedDeriv 2 (fun z ↦ f z ^ 2) 0 =
      2 * f 0 * iteratedDeriv 2 f 0 + 2 * deriv f 0 ^ 2 := by
  simp only [pow_two]
  rw [iteratedDeriv_two_fun_mul cf cf]
  ring

private theorem thetaThree_second_derivative_function_identity {τ : ℂ} (hτ : 0 < τ.im) :
    (fun w ↦ jacobiThetaFour 0 τ ^ 2 *
      (2 * jacobiThetaThree w τ * iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) w -
        2 * deriv (fun z ↦ jacobiThetaThree z τ) w ^ 2)) =
    fun w ↦
      (2 * jacobiThetaFour 0 τ * iteratedDeriv 2 (fun z ↦ jacobiThetaFour z τ) 0) *
          jacobiThetaThree w τ ^ 2 -
        (2 * deriv (fun z ↦ jacobiThetaOne z τ) 0 ^ 2) * jacobiThetaTwo w τ ^ 2 := by
  let θ₁ : ℂ → ℂ := fun z ↦ jacobiThetaOne z τ
  let θ₂ : ℂ → ℂ := fun z ↦ jacobiThetaTwo z τ
  let θ₃ : ℂ → ℂ := fun z ↦ jacobiThetaThree z τ
  let θ₄ : ℂ → ℂ := fun z ↦ jacobiThetaFour z τ
  have hEq : (fun w z ↦ θ₃ (z + w) * θ₃ (z - w) * θ₄ 0 ^ 2) =
      fun w z ↦ θ₄ z ^ 2 * θ₃ w ^ 2 - θ₁ z ^ 2 * θ₂ w ^ 2 := by
    funext w z
    exact jacobiThetaThree_add_mul_jacobiThetaThree_sub z w τ
  have c₁ : ContDiff ℂ 2 θ₁ := (differentiable_jacobiThetaOne hτ).contDiff
  have c₄ : ContDiff ℂ 2 θ₄ := (differentiable_jacobiThetaFour hτ).contDiff
  have e₄ : Function.Even θ₄ := fun z ↦ jacobiThetaFour_neg z τ
  have hd₄ : deriv θ₄ 0 = 0 := e₄.deriv_zero
  have hθ₁ : θ₁ 0 = 0 := jacobiThetaOne_zero τ
  funext w
  have h := congrArg (fun F : ℂ → ℂ ↦ iteratedDeriv 2 F 0) (congrFun hEq w)
  rw [iteratedDeriv_mul_const_field, iteratedDeriv_two_thetaThree_shift_mul hτ w,
    iteratedDeriv_fun_sub ((c₄.contDiffAt.pow 2).mul contDiffAt_const)
      ((c₁.contDiffAt.pow 2).mul contDiffAt_const),
    iteratedDeriv_mul_const_field, iteratedDeriv_mul_const_field,
    iteratedDeriv_two_fun_sq θ₄ c₄.contDiffAt,
    iteratedDeriv_two_fun_sq θ₁ c₁.contDiffAt, hd₄, hθ₁] at h
  simp only [zero_mul, mul_zero, zero_add] at h
  dsimp only [θ₁, θ₂, θ₃, θ₄] at h ⊢
  linear_combination h

private theorem iteratedDeriv_two_thetaThree_heat_term {τ : ℂ} (hτ : 0 < τ.im) :
    iteratedDeriv 2 (fun w ↦
      2 * jacobiThetaThree w τ * iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) w -
        2 * deriv (fun z ↦ jacobiThetaThree z τ) w ^ 2) 0 =
      2 * jacobiThetaThree 0 τ * iteratedDeriv 4 (fun z ↦ jacobiThetaThree z τ) 0 -
        2 * iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) 0 ^ 2 := by
  let θ₃ : ℂ → ℂ := fun z ↦ jacobiThetaThree z τ
  have c₃ : ContDiff ℂ 2 θ₃ := (differentiable_jacobiThetaThree hτ).contDiff
  have e₃ : Function.Even θ₃ := fun z ↦ jacobiThetaThree_neg z τ
  have hd₃ : deriv θ₃ 0 = 0 := e₃.deriv_zero
  have a₃ : AnalyticAt ℂ θ₃ 0 := (differentiable_jacobiThetaThree hτ).analyticAt 0
  have cd₂ : ContDiffAt ℂ 2 (iteratedDeriv 2 θ₃) 0 :=
    by simpa only [iteratedDeriv_eq_iterate] using (a₃.iterated_deriv 2).contDiffAt (n := 2)
  have cd₁ : ContDiffAt ℂ 2 (deriv θ₃) 0 := a₃.deriv.contDiffAt
  change iteratedDeriv 2
    (fun w ↦ 2 * θ₃ w * iteratedDeriv 2 θ₃ w - 2 * deriv θ₃ w ^ 2) 0 = _
  rw [iteratedDeriv_fun_sub ((contDiffAt_const.mul c₃.contDiffAt).mul cd₂)
      (contDiffAt_const.mul (cd₁.pow 2)),
    show (fun x ↦ 2 * θ₃ x * iteratedDeriv 2 θ₃ x) =
      fun x ↦ 2 * (θ₃ x * iteratedDeriv 2 θ₃ x) by funext x; ring,
    iteratedDeriv_const_mul_field, iteratedDeriv_two_fun_mul c₃.contDiffAt cd₂,
    iteratedDeriv_const_mul_field, iteratedDeriv_two_fun_sq (deriv θ₃) cd₁, hd₃]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, zero_mul, mul_zero, zero_add]
  ring

theorem thetaThree_fourth_derivative_identity {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaThree 0 τ * iteratedDeriv 4 (fun z ↦ jacobiThetaThree z τ) 0 -
        3 * iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) 0 ^ 2 =
      2 * jacobiThetaThree 0 τ ^ 2 * jacobiThetaTwo 0 τ ^ 4 *
        jacobiThetaFour 0 τ ^ 4 := by
  let θ₁ : ℂ → ℂ := fun z ↦ jacobiThetaOne z τ
  let θ₂ : ℂ → ℂ := fun z ↦ jacobiThetaTwo z τ
  let θ₃ : ℂ → ℂ := fun z ↦ jacobiThetaThree z τ
  let θ₄ : ℂ → ℂ := fun z ↦ jacobiThetaFour z τ
  have c₃ : ContDiff ℂ 2 θ₃ :=
    (differentiable_jacobiThetaThree hτ).contDiff
  have c₂ : ContDiff ℂ 2 θ₂ :=
    (differentiable_jacobiThetaTwo hτ).contDiff
  have e₂ : Function.Even θ₂ := fun z ↦ jacobiThetaTwo_neg z τ
  have e₃ : Function.Even θ₃ := fun z ↦ jacobiThetaThree_neg z τ
  have hd₁ : deriv θ₁ 0 = θ₂ 0 * θ₃ 0 * θ₄ 0 := by
    simpa only [θ₁, θ₂, θ₃, θ₄] using deriv_jacobiThetaOne_zero τ
  have hd₂ : deriv θ₂ 0 = 0 := e₂.deriv_zero
  have hd₃ : deriv θ₃ 0 = 0 := e₃.deriv_zero
  have hz := thetaThree_second_derivative_function_identity hτ
  change (fun w ↦ θ₄ 0 ^ 2 *
      (2 * θ₃ w * iteratedDeriv 2 θ₃ w - 2 * deriv θ₃ w ^ 2)) =
    (fun w ↦ (2 * θ₄ 0 * iteratedDeriv 2 θ₄ 0) * θ₃ w ^ 2 -
      (2 * deriv θ₁ 0 ^ 2) * θ₂ w ^ 2) at hz
  have h := congrArg (fun f : ℂ → ℂ ↦ iteratedDeriv 2 f 0) hz
  have hleft := iteratedDeriv_two_thetaThree_heat_term hτ
  change iteratedDeriv 2
      (fun w ↦ 2 * θ₃ w * iteratedDeriv 2 θ₃ w - 2 * deriv θ₃ w ^ 2) 0 =
    2 * θ₃ 0 * iteratedDeriv 4 θ₃ 0 - 2 * iteratedDeriv 2 θ₃ 0 ^ 2 at hleft
  rw [iteratedDeriv_const_mul_field, hleft,
    iteratedDeriv_fun_sub
      (contDiffAt_const.mul (c₃.contDiffAt.pow 2))
      (contDiffAt_const.mul (c₂.contDiffAt.pow 2)),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_two_fun_sq θ₃ c₃.contDiffAt,
    iteratedDeriv_two_fun_sq θ₂ c₂.contDiffAt, hd₂, hd₃] at h
  have h43 := thetaFour_second_ratio_sub_thetaThree_second_ratio hτ
  have h23 := thetaTwo_second_ratio_sub_thetaThree_second_ratio hτ
  have h2 := jacobiThetaTwo_zero_ne_zero hτ
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  dsimp only [θ₁, θ₂, θ₃, θ₄] at h hd₁ h43 h23 ⊢
  rw [hd₁] at h
  field_simp [h2, h3, h4] at h43 h23
  apply mul_left_cancel₀ (pow_ne_zero 2 h4)
  linear_combination h / 2 +
    2 * jacobiThetaFour 0 τ * iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) 0 * h43 -
    2 * jacobiThetaThree 0 τ * jacobiThetaTwo 0 τ ^ 3 * jacobiThetaFour 0 τ ^ 2 * h23

private noncomputable def thetaWeightedSeries (τ : ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℤ, (2 * I * n) ^ k * jacobiTheta₂_term n (z / π) τ

private theorem norm_thetaWeightedSeries_deriv_term_le {τ w : ℂ} {T S : ℝ}
    (hT : 0 < T) (hTτ : T < τ.im) (hw : |w.im| < π * S) (k : ℕ) (n : ℤ) :
    ‖(2 * I * n) ^ (k + 1) * jacobiTheta₂_term n (w / π) τ‖ ≤
      2 ^ (k + 1) * (|n| ^ (k + 1) * Real.exp (-π * (T * n ^ 2 - 2 * S * |n|))) := by
  have hc : ‖(2 * I * (n : ℂ)) ^ (k + 1)‖ = 2 ^ (k + 1) * |n| ^ (k + 1) := by
    rw [norm_pow, norm_mul, norm_mul, norm_ofNat, norm_I]
    simp only [mul_one, Complex.norm_intCast, Int.cast_abs]
    exact mul_pow _ _ _
  rw [norm_mul, hc]
  have hw' : |(w / π).im| ≤ S := by
    have him : (w / (π : ℂ)).im = w.im / π := by
      rw [div_im, ofReal_re, ofReal_im, mul_zero, normSq_ofReal]
      field_simp [Real.pi_ne_zero]
      ring
    rw [him, abs_div, abs_of_pos Real.pi_pos]
    exact (div_le_iff₀ Real.pi_pos).2 (by simpa [mul_comm] using hw.le)
  simpa only [Int.cast_abs, mul_assoc] using mul_le_mul_of_nonneg_left
    (norm_jacobiTheta₂_term_le hT hw' hTτ.le n)
    (show 0 ≤ (2 : ℝ) ^ (k + 1) * (|n| : ℝ) ^ (k + 1) by positivity)

private theorem summable_thetaWeightedSeries_term {τ z : ℂ} {T S : ℝ}
    (hT : 0 < T) (hTτ : T < τ.im) (hSz : |(z / π).im| < S) (k : ℕ) :
    Summable fun n : ℤ ↦ (2 * I * n) ^ k * jacobiTheta₂_term n (z / π) τ := by
  refine ((summable_pow_mul_jacobiTheta₂_term_bound S hT k).mul_left (2 ^ k)).of_norm_bounded ?_
  intro n
  have hc : ‖(2 * I * (n : ℂ)) ^ k‖ = 2 ^ k * |n| ^ k := by
    rw [norm_pow, norm_mul, norm_mul, norm_ofNat, norm_I]
    simp only [mul_one, Complex.norm_intCast, Int.cast_abs]
    exact mul_pow _ _ _
  rw [norm_mul, hc]
  simpa only [Int.cast_abs, mul_assoc] using mul_le_mul_of_nonneg_left
    (norm_jacobiTheta₂_term_le hT hSz.le hTτ.le n)
    (show 0 ≤ (2 : ℝ) ^ k * (|n| : ℝ) ^ k by positivity)

set_option maxHeartbeats 800000 in
-- Elaborating the locally uniform derivative bound has a large coercion-normalization term.
private theorem hasDerivAt_thetaWeightedSeries {τ z : ℂ} (hτ : 0 < τ.im) (k : ℕ) :
    HasDerivAt (thetaWeightedSeries τ k) (thetaWeightedSeries τ (k + 1) z) z := by
  change HasDerivAt
    (fun w ↦ ∑' n : ℤ, (2 * I * n) ^ k * jacobiTheta₂_term n (w / π) τ)
    (∑' n : ℤ, (2 * I * n) ^ (k + 1) * jacobiTheta₂_term n (z / π) τ) z
  obtain ⟨T, hT, hTτ⟩ := exists_between hτ
  obtain ⟨S, hSz⟩ := exists_gt |(z / π).im|
  let V : Set ℂ := {w | |w.im| < π * S}
  let g : ℤ → ℂ → ℂ := fun n w ↦
    (2 * I * n) ^ k * jacobiTheta₂_term n (w / π) τ
  let g' : ℤ → ℂ → ℂ := fun n w ↦
    (2 * I * n) ^ (k + 1) * jacobiTheta₂_term n (w / π) τ
  let u : ℤ → ℝ := fun n ↦
    2 ^ (k + 1) * (|n| ^ (k + 1) * Real.exp (-π * (T * n ^ 2 - 2 * S * |n|)))
  have hVo : IsOpen V :=
    ((_root_.continuous_abs.comp continuous_im).isOpen_preimage _ isOpen_Iio)
  have hVp : IsPreconnected V := by
    rw [show V = {w : ℂ | -(π * S) < w.im} ∩ {w : ℂ | w.im < π * S} by
      ext w
      simp only [V, Set.mem_ofPred_eq, abs_lt, Set.mem_inter_iff]]
    exact ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)).isPreconnected
  have hg (n : ℤ) (w : ℂ) (_hw : w ∈ V) : HasDerivAt (g n) (g' n w) w := by
    dsimp only [g, g']
    have ha := ((((hasDerivAt_id w).div_const π).const_mul (2 * π * I * n)).add_const
      (π * I * n ^ 2 * τ)).cexp
    convert ha.const_mul ((2 * I * n) ^ k) using 1
    · simp only [jacobiTheta₂_term, id_eq]
    · simp only [jacobiTheta₂_term, id_eq]
      field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]
      ring
  have hbound (n : ℤ) (w : ℂ) (hw : w ∈ V) : ‖g' n w‖ ≤ u n := by
    dsimp only [g', u]
    exact norm_thetaWeightedSeries_deriv_term_le hT hTτ hw k n
  have hus : Summable u := by
    dsimp only [u]
    exact (summable_pow_mul_jacobiTheta₂_term_bound S hT (k + 1)).mul_left _
  have hbase : Summable fun n : ℤ ↦ g n z := by
    dsimp only [g]
    exact summable_thetaWeightedSeries_term hT hTτ hSz k
  have hzV : z ∈ V := by
    dsimp only [V, Set.mem_ofPred_eq]
    have him : (z / (π : ℂ)).im = z.im / π := by
      rw [div_im, ofReal_re, ofReal_im, mul_zero, normSq_ofReal]
      field_simp [Real.pi_ne_zero]
      ring
    rw [him, abs_div, abs_of_pos Real.pi_pos] at hSz
    exact (by simpa [mul_comm] using (div_lt_iff₀ Real.pi_pos).1 hSz)
  exact hasDerivAt_tsum_of_isPreconnected hus hVo hVp hg hbound hzV hbase hzV

private theorem iteratedDeriv_four_jacobiThetaThree_eq_weighted {τ : ℂ} (hτ : 0 < τ.im) :
    iteratedDeriv 4 (fun z ↦ jacobiThetaThree z τ) 0 = thetaWeightedSeries τ 4 0 := by
  have hzero : (fun z ↦ jacobiThetaThree z τ) = thetaWeightedSeries τ 0 := by
    funext z
    rw [thetaWeightedSeries]
    simp only [pow_zero, one_mul, TauCeti.jacobiThetaThree_def, jacobiTheta₂]
  rw [hzero]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  have hd (j : ℕ) : deriv (thetaWeightedSeries τ j) = thetaWeightedSeries τ (j + 1) := by
    funext z
    exact (hasDerivAt_thetaWeightedSeries hτ j).deriv
  rw [hd 0, hd 1, hd 2, hd 3]

private noncomputable def thetaNomeWeightedSeries (k : ℕ) (τ : ℂ) : ℂ :=
  ∑' n : ℤ, (π * I * n ^ 2) ^ k * cexp (π * I * n ^ 2 * τ)

private theorem norm_thetaNomeWeightedSeries_deriv_term_le {w : ℂ} {T : ℝ}
    (hT : 0 < T) (hw : T < w.im) (k : ℕ) (n : ℤ) :
    ‖(π * I * n ^ 2) ^ (k + 1) * cexp (π * I * n ^ 2 * w)‖ ≤
      π ^ (k + 1) * (|n| ^ (2 * (k + 1)) *
        Real.exp (-π * (T * n ^ 2 - 2 * 0 * |n|))) := by
  have hc : ‖(π * I * (n : ℂ) ^ 2) ^ (k + 1)‖ =
      π ^ (k + 1) * |n| ^ (2 * (k + 1)) := by
    rw [norm_pow, norm_mul, norm_mul, Complex.norm_of_nonneg Real.pi_pos.le,
      norm_I, mul_one, norm_pow, norm_intCast, Int.cast_abs, mul_pow, ← pow_mul]
  rw [norm_mul, hc]
  have he : cexp (π * I * (n : ℂ) ^ 2 * w) = jacobiTheta₂_term n 0 w := by
    unfold jacobiTheta₂_term
    congr 1
    ring
  rw [he]
  simpa only [Int.cast_abs, mul_assoc] using mul_le_mul_of_nonneg_left
    (norm_jacobiTheta₂_term_le (S := 0) (z := (0 : ℂ)) (τ := w) hT
      (by norm_num) hw.le n)
    (show 0 ≤ π ^ (k + 1) * (|n| : ℝ) ^ (2 * (k + 1)) by positivity)

private theorem summable_thetaNomeWeightedSeries_term {τ : ℂ} {T : ℝ}
    (hT : 0 < T) (hTτ : T < τ.im) (k : ℕ) :
    Summable fun n : ℤ ↦ (π * I * n ^ 2) ^ k * cexp (π * I * n ^ 2 * τ) := by
  refine ((summable_pow_mul_jacobiTheta₂_term_bound 0 hT (2 * k)).mul_left
    (π ^ k)).of_norm_bounded ?_
  intro n
  have hc : ‖(π * I * (n : ℂ) ^ 2) ^ k‖ = π ^ k * |n| ^ (2 * k) := by
    rw [norm_pow, norm_mul, norm_mul, Complex.norm_of_nonneg Real.pi_pos.le,
      norm_I, mul_one, norm_pow, norm_intCast, Int.cast_abs, mul_pow, ← pow_mul]
  rw [norm_mul, hc]
  have he : cexp (π * I * (n : ℂ) ^ 2 * τ) = jacobiTheta₂_term n 0 τ := by
    unfold jacobiTheta₂_term
    congr 1
    ring
  rw [he]
  simpa only [Int.cast_abs, mul_assoc] using mul_le_mul_of_nonneg_left
    (norm_jacobiTheta₂_term_le (S := 0) (z := (0 : ℂ)) (τ := τ) hT
      (by norm_num) hTτ.le n)
    (show 0 ≤ π ^ k * (|n| : ℝ) ^ (2 * k) by positivity)

set_option maxHeartbeats 800000 in
-- The second nome derivative uses the same locally uniform bound with a doubled exponent.
private theorem hasDerivAt_thetaNomeWeightedSeries {τ : ℂ} (hτ : 0 < τ.im) (k : ℕ) :
    HasDerivAt (thetaNomeWeightedSeries k) (thetaNomeWeightedSeries (k + 1) τ) τ := by
  change HasDerivAt
    (fun w ↦ ∑' n : ℤ, (π * I * n ^ 2) ^ k * cexp (π * I * n ^ 2 * w))
    (∑' n : ℤ, (π * I * n ^ 2) ^ (k + 1) * cexp (π * I * n ^ 2 * τ)) τ
  obtain ⟨T, hT, hTτ⟩ := exists_between hτ
  let V : Set ℂ := {w | T < w.im}
  let g : ℤ → ℂ → ℂ := fun n w ↦
    (π * I * n ^ 2) ^ k * cexp (π * I * n ^ 2 * w)
  let g' : ℤ → ℂ → ℂ := fun n w ↦
    (π * I * n ^ 2) ^ (k + 1) * cexp (π * I * n ^ 2 * w)
  let u : ℤ → ℝ := fun n ↦
    π ^ (k + 1) * (|n| ^ (2 * (k + 1)) *
      Real.exp (-π * (T * n ^ 2 - 2 * 0 * |n|)))
  have hVo : IsOpen V := continuous_im.isOpen_preimage _ isOpen_Ioi
  have hVp : IsPreconnected V := (convex_halfSpace_im_gt T).isPreconnected
  have hg (n : ℤ) (w : ℂ) (_hw : w ∈ V) : HasDerivAt (g n) (g' n w) w := by
    dsimp only [g, g']
    convert (((hasDerivAt_id w).const_mul (π * I * n ^ 2)).cexp.const_mul
      ((π * I * n ^ 2) ^ k)) using 1
    · simp only [id_eq]
    · simp only [id_eq]
      ring
  have hbound (n : ℤ) (w : ℂ) (hw : w ∈ V) : ‖g' n w‖ ≤ u n := by
    dsimp only [g', u]
    exact norm_thetaNomeWeightedSeries_deriv_term_le hT hw k n
  have hus : Summable u := by
    dsimp only [u]
    exact (summable_pow_mul_jacobiTheta₂_term_bound 0 hT (2 * (k + 1))).mul_left _
  have hbase : Summable fun n : ℤ ↦ g n τ := by
    dsimp only [g]
    exact summable_thetaNomeWeightedSeries_term hT hTτ k
  have hτV : τ ∈ V := hTτ
  exact hasDerivAt_tsum_of_isPreconnected hus hVo hVp hg hbound hτV hbase hτV

theorem deriv_deriv_jacobiTheta_eq_fourth {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (deriv jacobiTheta) τ =
      (π * I) ^ 2 / 16 * iteratedDeriv 4 (fun z ↦ jacobiThetaThree z τ) 0 := by
  have hzero : jacobiTheta = thetaNomeWeightedSeries 0 := by
    funext z
    simp only [thetaNomeWeightedSeries, pow_zero, one_mul, jacobiTheta]
  have hdd : deriv (deriv jacobiTheta) τ = thetaNomeWeightedSeries 2 τ := by
    rw [hzero]
    have hu : ∀ᶠ z in 𝓝 τ, 0 < z.im :=
      continuousAt_const.eventually_lt continuous_im.continuousAt hτ
    have hd01 : deriv (thetaNomeWeightedSeries 0) =ᶠ[𝓝 τ]
        thetaNomeWeightedSeries 1 := by
      filter_upwards [hu] with z hz
      exact (hasDerivAt_thetaNomeWeightedSeries hz 0).deriv
    calc
      deriv (deriv (thetaNomeWeightedSeries 0)) τ =
          deriv (thetaNomeWeightedSeries 1) τ := hd01.deriv_eq
      _ = thetaNomeWeightedSeries 2 τ :=
        (hasDerivAt_thetaNomeWeightedSeries hτ 1).deriv
  rw [hdd, iteratedDeriv_four_jacobiThetaThree_eq_weighted hτ]
  simp only [thetaNomeWeightedSeries, thetaWeightedSeries, zero_div, jacobiTheta₂_term,
    mul_zero, zero_add]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [show (n : ℂ) ^ 2 = n ^ 2 by norm_cast]
  ring_nf
  norm_num [I_sq]


end TauCeti.ModularForm


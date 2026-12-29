/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Taylor.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Module
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Taylor expansions from towers of derivatives

If functions `F n` satisfy `(F n)′ = F (n + 1)` on an open disc about `c`, then `F 0` is the sum
of its Taylor series `∑ₙ F n c (z − c)ⁿ / n!` on that disc. Two changes of variable turn a tower
of Euler-operator relations into such a tower. Write `θ = z d/dz`.

* If `(θ + σ − n) H n = H (n + 1)` on the disc `‖w − x‖ < ‖x‖`, the Taylor expansion of
  `(1 + t)^σ H 0 (x (1 + t))` in `t` gives
  `H 0 (x + y) = (1 + y/x)^{−σ} ∑ₙ (y/x)ⁿ / n! H n x` for `‖y‖ < ‖x‖`.
* If `(θ + s + n) H n = H (n + 1)` on the half-plane `‖w − x‖ < ‖w‖`, the Taylor expansion of
  `(1 − v)^{−s} H 0 (x / (1 − v))` in `v` gives
  `H 0 (x + y) = (x/(x + y))^s ∑ₙ (y/(x + y))ⁿ / n! H n x` for `‖y‖ < ‖x + y‖`.

The powers are principal since `1 + t` and `1 − v` lie in the slit plane on the unit disc.

## Main results

* `Complex.hasSum_of_derivative_tower`: the Taylor expansion of the zeroth member of a tower of
  derivatives on an open disc.
* `Complex.hasSum_one_add_div_cpow_smul_of_euler_tower`,
  `Complex.hasSum_div_add_cpow_smul_of_euler_tower`: the two expansions above.

The disc coordinate `v ↦ x / (1 − v)` and the Taylor argument along it are adapted from
`mobius_taylor` in `DLMF/Confluent/MobiusTaylor.lean` of B. Braams, `lean-DLMF`,
<https://github.com/bjbraams/lean-DLMF>.
-/

public section

open Metric
open scoped Nat

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Taylor expansion along `t ↦ x (1 + t)`.** Let the functions `H n` be differentiable on a set
`U` containing the disc `‖w − x‖ < ‖x‖`, with `(σ − n) H n + z (H n)′ = H (n + 1)` on `U`. Then
`H 0 (x + y) = (1 + y/x)^{−σ} ∑ₙ (y/x)ⁿ / n! • H n x` for `‖y‖ < ‖x‖`, with the principal
power. -/
theorem hasSum_one_add_div_cpow_smul_of_euler_tower {H : ℕ → ℂ → E} {U : Set ℂ} {σ x y : ℂ}
    (hU : ball x ‖x‖ ⊆ U) (hH : ∀ n : ℕ, ∀ z ∈ U, DifferentiableAt ℂ (H n) z)
    (hrel : ∀ n : ℕ, ∀ z ∈ U, (σ - n) • H n z + z • deriv (H n) z = H (n + 1) z)
    (hy : ‖y‖ < ‖x‖) :
    HasSum (fun n : ℕ => (1 + y / x) ^ (-σ) • ((n ! : ℂ)⁻¹ • (y / x) ^ n • H n x))
      (H 0 (x + y)) := by
  have hx₀ : x ≠ 0 := norm_pos_iff.mp ((norm_nonneg y).trans_lt hy)
  have hmem (t : ℂ) (ht : ‖t‖ < 1) : x * (1 + t) ∈ U := hU <| by
    rwa [mem_ball, dist_eq, mul_one_add, add_sub_cancel_left, norm_mul, mul_lt_iff_lt_one_right
      (norm_pos_iff.mpr hx₀)]
  let F : ℕ → ℂ → E := fun n w => (1 + w) ^ (σ - n) • H n (x * (1 + w))
  have hF (n : ℕ) (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : HasDerivAt (F n) (F (n + 1) w) w := by
    rw [mem_ball_zero_iff] at hw
    have h₀ : 1 + w ≠ 0 := slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one hw)
    have hp := ((hasDerivAt_id w).const_add 1).cpow_const (c := σ - n)
      (mem_slitPlane_of_norm_lt_one hw)
    have hq := (hH n _ (hmem w hw)).hasDerivAt.scomp w
      (((hasDerivAt_id' w).const_add 1).const_mul x)
    refine (hp.smul hq).congr_deriv ?_
    simp only [F, ← hrel n _ (hmem w hw), Nat.cast_succ, sub_add_eq_sub_sub, smul_add, smul_smul,
      id_eq, mul_one, Function.comp_apply, cpow_sub _ 1 h₀, cpow_one]
    field_simp
    module
  have ht : ‖y / x‖ < 1 := by rwa [norm_div, div_lt_one (norm_pos_iff.mpr hx₀)]
  have h₀ : 1 + y / x ≠ 0 := slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one ht)
  convert (hasSum_of_derivative_tower hF (mem_ball_zero_iff.mpr ht)).const_smul
    ((1 + y / x) ^ (-σ)) using 1
  · simp [F]
  · simp only [F, CharP.cast_eq_zero, sub_zero, smul_smul, ← cpow_add _ _ h₀, neg_add_cancel,
      cpow_zero, one_smul, mul_one_add, mul_div_cancel₀ _ hx₀]

/-- **Taylor expansion along `v ↦ x / (1 − v)`.** Let the functions `H n` be differentiable on a
set `U` containing the half-plane `‖w − x‖ < ‖w‖`, with `(s + n) H n + z (H n)′ = H (n + 1)` on
`U`. Then `H 0 (x + y) = (x/(x + y))^s ∑ₙ (y/(x + y))ⁿ / n! • H n x` for `‖y‖ < ‖x + y‖`, with
the principal power. -/
theorem hasSum_div_add_cpow_smul_of_euler_tower {H : ℕ → ℂ → E} {U : Set ℂ} {s x y : ℂ}
    (hU : {w | ‖w - x‖ < ‖w‖} ⊆ U) (hH : ∀ n : ℕ, ∀ z ∈ U, DifferentiableAt ℂ (H n) z)
    (hrel : ∀ n : ℕ, ∀ z ∈ U, (s + n) • H n z + z • deriv (H n) z = H (n + 1) z)
    (hy : ‖y‖ < ‖x + y‖) :
    HasSum (fun n : ℕ => (x / (x + y)) ^ s • ((n ! : ℂ)⁻¹ • (y / (x + y)) ^ n • H n x))
      (H 0 (x + y)) := by
  have hx₀ : x ≠ 0 := by
    rintro rfl
    simp at hy
  have hxy : x + y ≠ 0 := norm_pos_iff.mp ((norm_nonneg y).trans_lt hy)
  have hmem (v : ℂ) (hv : ‖v‖ < 1) : x / (1 - v) ∈ U := hU <| by
    have h₀ := slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one hv)
    have hx : x / (1 - v) - x = v * (x / (1 - v)) := by
      rw [div_sub' h₀, ← mul_div_assoc, sub_mul, one_mul, sub_sub_cancel]
    rw [Set.mem_ofPred_eq, hx, norm_mul]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr (div_ne_zero hx₀ h₀)) hv
  let F : ℕ → ℂ → E := fun n w => (1 - w) ^ (-s - n) • H n (x / (1 - w))
  have hF (n : ℕ) (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : HasDerivAt (F n) (F (n + 1) w) w := by
    rw [mem_ball_zero_iff] at hw
    have h₀ := slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one hw)
    have hp := ((hasDerivAt_id w).const_sub 1).cpow_const (c := -s - n)
      (one_sub_mem_slitPlane_of_norm_lt_one hw)
    have hq := (hH n _ (hmem w hw)).hasDerivAt.scomp w
      ((hasDerivAt_const w x).div ((hasDerivAt_id w).const_sub 1) h₀)
    refine (hp.smul hq).congr_deriv ?_
    simp only [F, ← hrel n _ (hmem w hw), Nat.cast_succ, sub_add_eq_sub_sub, smul_add, smul_smul,
      id_eq, Function.comp_apply, Pi.div_apply, cpow_sub _ 1 h₀, cpow_one]
    field_simp
    module
  have hv : ‖y / (x + y)‖ < 1 := by rwa [norm_div, div_lt_one (norm_pos_iff.mpr hxy)]
  have h₁ : 1 - y / (x + y) = x / (x + y) := by
    rw [one_sub_div hxy, add_sub_cancel_right]
  have h₂ : x / (x / (x + y)) = x + y := div_div_cancel₀ hx₀
  convert (hasSum_of_derivative_tower hF (mem_ball_zero_iff.mpr hv)).const_smul
    ((x / (x + y)) ^ s) using 1
  · simp [F]
  · simp only [F, h₁, h₂, CharP.cast_eq_zero, sub_zero, smul_smul,
      ← cpow_add _ _ (div_ne_zero hx₀ hxy), add_neg_cancel, cpow_zero, one_smul]

end Complex

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.Analysis.SpecialFunctions.Heun.LocalSolution
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.InnerProductSpace.Apollonius
import TauCeti.Analysis.SpecialFunctions.Heun.Moebius

/-!
# Equivalent expressions of the local Heun function

The homographies of Heun's equation that fix the singular point `0` and its exponent `0` send the
local Heun function `Hl(a, q; α, β, γ, δ; z)` of `TauCeti.heunLocal` to a multiple of a local Heun
function with other parameters. This file proves the two expressions of `Hl` that generate them,
belonging to `z ↦ z/a` and to `z ↦ z/(z - 1)` (DLMF 31.3.12–31.3.13).

For `z ↦ z/a` the two Maclaurin series agree term by term, because the coefficients satisfy
`cⱼ(a⁻¹, q/a; α, β, γ, ε) = aʲ cⱼ(a, q; α, β, γ, δ)`; the identity therefore holds for all
parameters and every `z`, including the junk values of `TauCeti.heunLocal` outside its disc of
convergence. For `z ↦ z/(z - 1)` both sides are solutions of Heun's equation that are analytic at
`0` with value `1`, so they agree near `0` by the uniqueness of the local solution, and then on the
set where `‖z‖ < min 1 ‖a‖` and `‖z/(z - 1)‖ < min 1 ‖a/(a - 1)‖` by the identity theorem: this
set is the intersection of a disc with a disc or a half-plane, hence convex.

## Main results

* `TauCeti.heunLocalCoeff_inv`: the coefficients of `Hl(a⁻¹, q/a; α, β, γ, ε; ·)` are `aʲ` times
  those of `Hl(a, q; α, β, γ, δ; ·)`.
* `TauCeti.heunLocal_zero_left`: `Hl(0, q; α, β, γ, δ; z) = 1`, a junk value.
* `TauCeti.heunLocal_eq_div`: `Hl(a, q; α, β, γ, δ; z) = Hl(a⁻¹, q/a; α, β, γ, ε; z/a)`
  (DLMF 31.3.12).
* `TauCeti.heunLocal_eq_div_sub_one`: for `γ ∉ {0, -1, -2, …}`, `‖z‖ < min 1 ‖a‖` and
  `‖z/(z - 1)‖ < min 1 ‖a/(a - 1)‖`, `Hl(a, q; α, β, γ, δ; z)` equals
  `(1 - z) ^ (-α) Hl(a/(a - 1), -(q - aαγ)/(a - 1); α, α + 1 - δ, γ, α + 1 - β; z/(z - 1))`
  (DLMF 31.3.13).

## References

* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A, §3.4,
  (3.4.3), p. 37, and (3.4.5)–(3.4.11), pp. 38–39.
* *NIST Digital Library of Mathematical Functions*, 31.3.12–31.3.13.

The coefficient identity and the argument for `z ↦ z/(z - 1)` are adapted from B. Braams,
`lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Heun/LocalSolutions.lean`
(`heunLocalCoeff_inv`, `heunLocal_eq_heunLocal_inv`, `heunLocal_eq_pfaff`).
-/

public section

open Complex Filter Metric
open scoped Topology

namespace TauCeti

variable {a q α β γ δ : ℂ}

/-! ### The homography `z ↦ z/a` -/

/-- The coefficients of `Hl(a⁻¹, q/a; α, β, γ, ε; ·)`, with `ε = α + β + 1 - γ - δ`, are `aʲ`
times those of `Hl(a, q; α, β, γ, δ; ·)`. This holds for all parameters, with Lean's `x / 0 = 0`
in the coefficients. -/
theorem heunLocalCoeff_inv (a q α β γ δ : ℂ) (j : ℕ) :
    heunLocalCoeff a⁻¹ (q / a) α β γ (heunEps α β γ δ) j =
      a ^ j * heunLocalCoeff a q α β γ δ j := by
  rcases eq_or_ne a 0 with rfl | ha
  · rcases j with _ | j
    · simp only [heunLocalCoeff_zero, pow_zero, mul_one]
    · simp only [inv_zero, heunLocalCoeff_zero_left_succ, pow_succ, mul_zero]
  induction j using Nat.twoStepInduction with
  | zero => simp only [heunLocalCoeff_zero, pow_zero, mul_one]
  | one =>
    simp only [heunLocalCoeff_one, pow_one]
    rcases eq_or_ne γ 0 with rfl | hγ
    · simp only [mul_zero, div_zero]
    · field_simp
  | more k ih₀ ih₁ =>
    have hQ : heunQ a⁻¹ α β γ (heunEps α β γ δ) (k + 1) = heunQ a α β γ δ (k + 1) / a := by
      simp only [heunQ_def, heunEps_heunEps]
      field_simp
      ring
    have hR : heunR a⁻¹ γ (k + 1) = heunR a γ (k + 1) / a ^ 2 := by
      simp only [heunR_def]
      field_simp
    rw [heunLocalCoeff_add_two, heunLocalCoeff_add_two, ih₁, ih₀, hQ, hR, div_div_eq_mul_div,
      mul_div_assoc']
    congr 1
    field_simp
    ring

/-- For `a = 0` every coefficient of `Hl` of positive index is `x / 0 = 0`, so
`Hl(0, q; α, β, γ, δ; z) = 1` for every `z`. -/
@[simp] theorem heunLocal_zero_left (q α β γ δ z : ℂ) : heunLocal 0 q α β γ δ z = 1 := by
  rw [heunLocal_def, tsum_eq_single 0 fun j hj ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [heunLocalCoeff_zero_left_succ, zero_mul]]
  rw [heunLocalCoeff_zero, pow_zero, mul_one]

/-- **`Hl` under `z ↦ z/a`** (DLMF 31.3.12; Ronveaux Part A, (3.4.3)):
`Hl(a, q; α, β, γ, δ; z) = Hl(a⁻¹, q/a; α, β, γ, ε; z/a)` with `ε = α + β + 1 - γ - δ`. The two
series agree term by term, so the identity holds for all parameters and every `z`: both sides are
`1` for `a = 0`, and both are the junk value of a divergent series where one of them is. -/
theorem heunLocal_eq_div (a q α β γ δ z : ℂ) :
    heunLocal a q α β γ δ z = heunLocal a⁻¹ (q / a) α β γ (heunEps α β γ δ) (z / a) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [inv_zero, heunLocal_zero_left]
  rw [heunLocal_def, heunLocal_def]
  refine tsum_congr fun j ↦ ?_
  rw [heunLocalCoeff_inv, div_pow]
  field_simp

/-! ### The homography `z ↦ z/(z - 1)` -/

/-- For `r ≤ 1`, the set of the `z` with `‖z‖ < r` and `‖z/(z - 1)‖ < s` is the intersection of
the disc `‖z‖ < r` with the region `‖z‖ < s ‖z - 1‖`. -/
private theorem setOf_norm_lt_and_norm_div_sub_one_lt {r : ℝ} (hr : r ≤ 1) (s : ℝ) :
    {z : ℂ | ‖z‖ < r ∧ ‖z / (z - 1)‖ < s} = ball 0 r ∩ {z | ‖z - 0‖ < s * ‖z - 1‖} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_ball_zero_iff, sub_zero]
  refine and_congr_right fun hz ↦ ?_
  have hz1 : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ by
    rw [h, norm_one] at hz
    exact absurd hz (not_lt.2 hr))
  rw [norm_div, div_lt_iff₀ hz1]

/-- For `γ ∉ {0, -1, -2, …}`, the right-hand side of DLMF 31.3.13 solves Heun's equation on the
set where `‖z‖ < min 1 ‖a‖` and `‖z/(z - 1)‖ < min 1 ‖a/(a - 1)‖`, minus `0`. For `a = 0` and
`a = 1` this set is empty. -/
private theorem isHeunSolutionOn_heunLocal_div_sub_one (hγ : ∀ n : ℕ, γ ≠ -n) :
    IsHeunSolutionOn a q α β γ δ
      (fun z ↦ (1 - z) ^ (-α) * heunLocal (a / (a - 1)) (-(q - a * α * γ) / (a - 1)) α
        (α + 1 - δ) γ (α + 1 - β) (z / (z - 1)))
      ({z : ℂ | ‖z‖ < min 1 ‖a‖ ∧ ‖z / (z - 1)‖ < min 1 ‖a / (a - 1)‖} \ {0}) := by
  rcases eq_or_ne a 1 with rfl | ha
  · have hempty (z : ℂ) : ¬ ‖z / (z - 1)‖ < min 1 ‖(1 : ℂ) / (1 - 1)‖ := by
      rw [sub_self, div_zero, norm_zero, min_eq_right zero_le_one]
      exact not_lt.2 (norm_nonneg _)
    exact isHeunSolutionOn_iff.2 ⟨fun z hz ↦ absurd hz.1.2 (hempty z),
      fun z hz ↦ absurd hz.1.2 (hempty z)⟩
  have hopen : IsOpen {z : ℂ | ‖z‖ < min 1 ‖a‖ ∧ ‖z / (z - 1)‖ < min 1 ‖a / (a - 1)‖} := by
    rw [setOf_norm_lt_and_norm_div_sub_one_lt (min_le_left _ _)]
    exact isOpen_ball.inter (isOpen_lt (by fun_prop) (by fun_prop))
  refine heun_moebius_div_sub_one ha (hopen.sdiff isClosed_singleton) (fun z hz ↦ ?_)
    (fun z hz ↦ ?_) ((isHeunSolutionOn_heunLocal hγ).mono ?_)
  · have hzb : z ∈ ball (0 : ℂ) (min 1 ‖a‖) := mem_ball_zero_iff.2 hz.1.1
    exact ⟨hz.2, ne_of_mem_of_not_mem hzb (by simp)⟩
  · refine mem_slitPlane_iff.2 (Or.inl ?_)
    have h := (re_le_norm z).trans_lt (hz.1.1.trans_le (min_le_left _ _))
    rw [sub_re, one_re]
    linarith
  · rintro _ ⟨z, hz, rfl⟩
    have hz1 : z ≠ 1 := ne_of_mem_of_not_mem (mem_ball_zero_iff.2 hz.1.1 :
      z ∈ ball (0 : ℂ) (min 1 ‖a‖)) (by simp)
    exact ⟨mem_ball_zero_iff.2 hz.1.2, div_ne_zero hz.2 (sub_ne_zero.2 hz1)⟩

/-- **`Hl` under `z ↦ z/(z - 1)`** (DLMF 31.3.13; Ronveaux Part A, (3.4.5)–(3.4.11)): for
`γ ∉ {0, -1, -2, …}`, `‖z‖ < min 1 ‖a‖` and `‖z/(z - 1)‖ < min 1 ‖a/(a - 1)‖`,
`Hl(a, q; α, β, γ, δ; z) =
(1 - z) ^ (-α) Hl(a/(a - 1), -(q - aαγ)/(a - 1); α, α + 1 - δ, γ, α + 1 - β; z/(z - 1))`.
The power is principal. The two bounds make both series converge, and they exclude `a = 0` and
`a = 1`, for which one of the two discs is empty. -/
theorem heunLocal_eq_div_sub_one (hγ : ∀ n : ℕ, γ ≠ -n) {z : ℂ} (hz : ‖z‖ < min 1 ‖a‖)
    (hz' : ‖z / (z - 1)‖ < min 1 ‖a / (a - 1)‖) :
    heunLocal a q α β γ δ z = (1 - z) ^ (-α) *
      heunLocal (a / (a - 1)) (-(q - a * α * γ) / (a - 1)) α (α + 1 - δ) γ (α + 1 - β)
        (z / (z - 1)) := by
  have ha₀ : a ≠ 0 := by
    rintro rfl
    simp only [norm_zero, min_eq_right zero_le_one] at hz
    exact absurd hz (not_lt.2 (norm_nonneg z))
  have ha₁ : a ≠ 1 := by
    rintro rfl
    simp only [sub_self, div_zero, norm_zero, min_eq_right zero_le_one] at hz'
    exact absurd hz' (not_lt.2 (norm_nonneg _))
  set D : Set ℂ := {z | ‖z‖ < min 1 ‖a‖ ∧ ‖z / (z - 1)‖ < min 1 ‖a / (a - 1)‖} with hD
  have hDeq := setOf_norm_lt_and_norm_div_sub_one_lt (min_le_left 1 ‖a‖) (min 1 ‖a / (a - 1)‖)
  have hDconv : Convex ℝ D := by
    rw [hD, hDeq]
    exact (convex_ball 0 _).inter (convex_setOf_norm_sub_lt_mul_norm_sub (min_le_left _ _) 0 1)
  have hDopen : IsOpen D := by
    rw [hD, hDeq]
    exact isOpen_ball.inter (isOpen_lt (by fun_prop) (by fun_prop))
  have h0 : (0 : ℂ) ∈ D := by
    simp only [hD, Set.mem_ofPred_eq, norm_zero, zero_div]
    exact ⟨lt_min one_pos (norm_pos_iff.2 ha₀),
      lt_min one_pos (norm_pos_iff.2 (div_ne_zero ha₀ (sub_ne_zero.2 ha₁)))⟩
  set G : ℂ → ℂ := fun z ↦ (1 - z) ^ (-α) *
    heunLocal (a / (a - 1)) (-(q - a * α * γ) / (a - 1)) α (α + 1 - δ) γ (α + 1 - β)
      (z / (z - 1)) with hG
  have hGa : AnalyticOnNhd ℂ G D := fun u hu ↦ by
    have hu1 : ‖u‖ < 1 := hu.1.trans_le (min_le_left _ _)
    have hu1' : u - 1 ≠ 0 := sub_ne_zero.2 fun h ↦ by
      rw [h, norm_one] at hu1
      exact lt_irrefl _ hu1
    have hslit : 1 - u ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by
      have h := (re_le_norm u).trans_lt hu1
      rw [sub_re, one_re]
      linarith))
    exact ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const hslit).mul
      ((analyticOnNhd_heunLocal _ (mem_ball_zero_iff.2 hu.2)).comp_of_eq
        (analyticAt_id.div (analyticAt_id.sub analyticAt_const) hu1') rfl)
  have hev : heunLocal a q α β γ δ =ᶠ[𝓝 0] G := by
    have h : G =ᶠ[𝓝 0] fun u ↦ G 0 * heunLocal a q α β γ δ u :=
      eventuallyEq_mul_heunLocal ha₀ hγ (hDopen.mem_nhds h0)
        (isHeunSolutionOn_heunLocal_div_sub_one hγ) (hGa 0 h0)
    have hG0 : G 0 = 1 := by
      simp only [hG, sub_zero, one_cpow, zero_div, heunLocal_zero, mul_one]
    filter_upwards [h] with u hu
    rw [hu, hG0, one_mul]
  exact (analyticOnNhd_heunLocal.mono fun u (hu : u ∈ D) ↦ mem_ball_zero_iff.2 hu.1)
    |>.eqOn_of_preconnected_of_eventuallyEq hGa hDconv.isPreconnected h0 hev ⟨hz, hz'⟩

end TauCeti

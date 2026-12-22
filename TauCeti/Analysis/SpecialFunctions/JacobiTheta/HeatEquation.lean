/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.NumberTheory.ModularForms.JacobiTheta.HeatEquation

/-!
# The heat equation for the theta functions

Mathlib's two-variable theta function `θ(z, τ) = jacobiTheta₂ z τ = ∑_{n∈ℤ} e^{2πinz + πin²τ}`
satisfies the heat equation `∂θ/∂τ = (4πi)⁻¹ ∂²θ/∂z²` for `0 < τ.im`
(`TauCeti.hasDerivAt_jacobiTheta₂_snd`). In the variable `z/π` of Jacobi's four theta functions
this becomes (DLMF 20.13.1)

  `∂θⱼ/∂τ (z|τ) = -(iπ/4) ∂²θⱼ/∂z² (z|τ)`,  `j = 1, 2, 3, 4`.

The functions `θ₁` and `θ₂` carry the multiplier `e^{iz + iπτ/4}` and the shift `τ/2` in the
argument; both are instances of `e^{2ibz + iπb²τ} θ(z/π + c + bτ, τ)`, which satisfies the same
equation for all complex `b` and `c` (`TauCeti.hasDerivAt_cexp_mul_jacobiTheta₂_snd`).

The equations are stated for `τ.im ≠ 0`: for `τ.im < 0` all these functions are Mathlib's junk
value `0` near `τ`, so both sides vanish, while on the real axis `σ ↦ θ(0, σ)` is not even
continuous (it is `0` at `σ = 0` and at least `1` at `σ = it`, `t > 0`).

## Main results

* `TauCeti.hasDerivAt_jacobiThetaOne_snd`, …, `TauCeti.hasDerivAt_jacobiThetaFour_snd`: the heat
  equation for `θ₁, …, θ₄` (DLMF 20.13.1).
* `TauCeti.deriv_deriv_jacobiTheta_eq_iteratedDeriv_four_jacobiThetaThree`: the iterated heat
  equation for the theta constant, `θ′′(τ) = ((π i)² / 16) θ₃⁽⁴⁾(0|τ)`, where `θ = jacobiTheta`.
  Both sides are computed by termwise differentiation of the defining series, in `τ` and in `z`
  respectively.

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §21.4.
* K. Chandrasekharan, *Elliptic Functions*, Ch. V, (4.1).
* NIST *Digital Library of Mathematical Functions*, 20.13.1.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-- **The heat equation for `θ₃`** (DLMF 20.13.1): for `τ.im ≠ 0`,
`∂θ₃/∂τ (z|τ) = -(iπ/4) ∂²θ₃/∂z² (z|τ)`. -/
theorem hasDerivAt_jacobiThetaThree_snd (z : ℂ) {τ : ℂ} (hτ : τ.im ≠ 0) :
    HasDerivAt (fun σ ↦ jacobiThetaThree z σ)
      (-(I * π / 4) * deriv^[2] (fun w ↦ jacobiThetaThree w τ) z) τ := by
  simpa [jacobiThetaThree_def] using hasDerivAt_cexp_mul_jacobiTheta₂_snd 0 0 z hτ

/-- **The heat equation for `θ₄`** (DLMF 20.13.1): for `τ.im ≠ 0`,
`∂θ₄/∂τ (z|τ) = -(iπ/4) ∂²θ₄/∂z² (z|τ)`. -/
theorem hasDerivAt_jacobiThetaFour_snd (z : ℂ) {τ : ℂ} (hτ : τ.im ≠ 0) :
    HasDerivAt (fun σ ↦ jacobiThetaFour z σ)
      (-(I * π / 4) * deriv^[2] (fun w ↦ jacobiThetaFour w τ) z) τ := by
  simpa [jacobiThetaFour_def] using
    hasDerivAt_cexp_mul_jacobiTheta₂_snd 0 (1 / 2) z hτ

/-- `θ₂` as the shifted theta function `e^{2ibz + iπb²τ} θ(z/π + c + bτ, τ)` with `b = 1/2`,
`c = 0`. -/
private theorem jacobiThetaTwo_eq_cexp_mul (z τ : ℂ) :
    jacobiThetaTwo z τ = cexp (2 * I * (1 / 2) * z + π * I * (1 / 2) ^ 2 * τ) *
      jacobiTheta₂ (z / π + 0 + 1 / 2 * τ) τ := by
  rw [jacobiThetaTwo_def, thetaMultiplier_def]
  congr 2 <;> ring

/-- **The heat equation for `θ₂`** (DLMF 20.13.1): for `τ.im ≠ 0`,
`∂θ₂/∂τ (z|τ) = -(iπ/4) ∂²θ₂/∂z² (z|τ)`. -/
theorem hasDerivAt_jacobiThetaTwo_snd (z : ℂ) {τ : ℂ} (hτ : τ.im ≠ 0) :
    HasDerivAt (fun σ ↦ jacobiThetaTwo z σ)
      (-(I * π / 4) * deriv^[2] (fun w ↦ jacobiThetaTwo w τ) z) τ := by
  simp only [jacobiThetaTwo_eq_cexp_mul]
  exact hasDerivAt_cexp_mul_jacobiTheta₂_snd (1 / 2) 0 z hτ

/-- **The heat equation for `θ₁`** (DLMF 20.13.1): for `τ.im ≠ 0`,
`∂θ₁/∂τ (z|τ) = -(iπ/4) ∂²θ₁/∂z² (z|τ)`. -/
theorem hasDerivAt_jacobiThetaOne_snd (z : ℂ) {τ : ℂ} (hτ : τ.im ≠ 0) :
    HasDerivAt (fun σ ↦ jacobiThetaOne z σ)
      (-(I * π / 4) * deriv^[2] (fun w ↦ jacobiThetaOne w τ) z) τ := by
  -- `θ₁` is `-i` times the shifted theta function with `b = c = 1/2`
  have h (w σ : ℂ) : jacobiThetaOne w σ = -I * (cexp (2 * I * (1 / 2) * w +
      π * I * (1 / 2) ^ 2 * σ) * jacobiTheta₂ (w / π + 1 / 2 + 1 / 2 * σ) σ) := by
    rw [jacobiThetaOne_def, thetaMultiplier_def, mul_assoc]
    congr 3 <;> ring
  simp only [h, Function.iterate_succ_apply', Function.iterate_zero_apply, deriv_const_mul_field']
  exact (hasDerivAt_cexp_mul_jacobiTheta₂_snd (1 / 2) (1 / 2) z hτ).const_mul (-I)
    |>.congr_deriv
    (by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; ring)

/-! ### The iterated heat equation for the theta constant -/

/-- The series `∑ₙ (2 i n)ᵏ e^{2 i n z + π i n² τ}`, the `k`-th `z`-derivative of
`θ₃(z|τ) = θ(z/π, τ)` computed termwise. -/
private noncomputable def thetaWeightedSeries (τ : ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℤ, (2 * I * n) ^ k * jacobiTheta₂_term n (z / π) τ

private theorem norm_thetaWeightedSeries_term_le {τ w : ℂ} {T S : ℝ}
    (hT : 0 < T) (hTτ : T < τ.im) (hw : |(w / π).im| ≤ S) (k : ℕ) (n : ℤ) :
    ‖(2 * I * n) ^ k * jacobiTheta₂_term n (w / π) τ‖ ≤
      2 ^ k * (|n| ^ k * Real.exp (-π * (T * n ^ 2 - 2 * S * |n|))) := by
  have hc : ‖(2 * I * (n : ℂ)) ^ k‖ = 2 ^ k * |n| ^ k := by
    rw [norm_pow, norm_mul, norm_mul, norm_ofNat, norm_I]
    simp only [mul_one, Complex.norm_intCast, Int.cast_abs]
    exact mul_pow _ _ _
  rw [norm_mul, hc]
  simpa only [Int.cast_abs, mul_assoc] using mul_le_mul_of_nonneg_left
    (norm_jacobiTheta₂_term_le hT hw hTτ.le n)
    (show 0 ≤ (2 : ℝ) ^ k * (|n| : ℝ) ^ k by positivity)

/-- Termwise differentiation of `thetaWeightedSeries` in `z`. -/
private theorem hasDerivAt_thetaWeightedSeries {τ z : ℂ} (hτ : 0 < τ.im) (k : ℕ) :
    HasDerivAt (thetaWeightedSeries τ k) (thetaWeightedSeries τ (k + 1) z) z := by
  unfold thetaWeightedSeries
  -- a horizontal strip `V` around `z` on which the derivatives of the terms are bounded by `u`
  obtain ⟨T, hT, hTτ⟩ := exists_between hτ
  obtain ⟨S, hSz⟩ := exists_gt |(z / π).im|
  let V : Set ℂ := {w | |w.im| < π * S}
  let u : ℤ → ℝ := fun n ↦
    2 ^ (k + 1) * (|n| ^ (k + 1) * Real.exp (-π * (T * n ^ 2 - 2 * S * |n|)))
  have hVo : IsOpen V :=
    ((_root_.continuous_abs.comp continuous_im).isOpen_preimage _ isOpen_Iio)
  have hVp : IsPreconnected V := by
    rw [show V = {w : ℂ | -(π * S) < w.im} ∩ {w : ℂ | w.im < π * S} by
      ext w
      simp only [V, Set.mem_ofPred_eq, abs_lt, Set.mem_inter_iff]]
    exact ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)).isPreconnected
  have hmem {w : ℂ} (hw : w ∈ V) : |(w / π).im| ≤ S := by
    rw [Complex.div_ofReal_im, abs_div, abs_of_pos Real.pi_pos]
    exact (div_le_iff₀ Real.pi_pos).2 (by simpa [mul_comm] using (show |w.im| < π * S from hw).le)
  have hzV : z ∈ V := by
    rw [Complex.div_ofReal_im, abs_div, abs_of_pos Real.pi_pos] at hSz
    simp only [V, Set.mem_ofPred_eq]
    rw [mul_comm]
    exact (div_lt_iff₀ Real.pi_pos).1 hSz
  -- the termwise derivative
  have hg (n : ℤ) (w : ℂ) (_hw : w ∈ V) :
      HasDerivAt (fun w ↦ (2 * I * n) ^ k * jacobiTheta₂_term n (w / π) τ)
        ((2 * I * n) ^ (k + 1) * jacobiTheta₂_term n (w / π) τ) w := by
    have ha := ((((hasDerivAt_id w).div_const π).const_mul (2 * π * I * n)).add_const
      (π * I * n ^ 2 * τ)).cexp
    convert ha.const_mul ((2 * I * n) ^ k) using 1
    · simp only [jacobiTheta₂_term, id_eq]
    · simp only [jacobiTheta₂_term, id_eq]
      field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]
      ring
  have hus : Summable u := (summable_pow_mul_jacobiTheta₂_term_bound S hT (k + 1)).mul_left _
  have hbase : Summable fun n : ℤ ↦ (2 * I * n) ^ k * jacobiTheta₂_term n (z / π) τ :=
    ((summable_pow_mul_jacobiTheta₂_term_bound S hT k).mul_left (2 ^ k)).of_norm_bounded
      (norm_thetaWeightedSeries_term_le hT hTτ hSz.le k)
  exact hasDerivAt_tsum_of_isPreconnected hus hVo hVp hg
    (fun n w hw ↦ norm_thetaWeightedSeries_term_le hT hTτ (hmem hw) (k + 1) n) hzV hbase hzV

private theorem iteratedDeriv_four_jacobiThetaThree_eq_weighted {τ : ℂ} (hτ : 0 < τ.im) :
    iteratedDeriv 4 (fun z ↦ jacobiThetaThree z τ) 0 = thetaWeightedSeries τ 4 0 := by
  have hzero : (fun z ↦ jacobiThetaThree z τ) = thetaWeightedSeries τ 0 := by
    funext z
    simp only [thetaWeightedSeries, pow_zero, one_mul, jacobiThetaThree_def, jacobiTheta₂]
  have hd (j : ℕ) : deriv (thetaWeightedSeries τ j) = thetaWeightedSeries τ (j + 1) := by
    funext z
    exact (hasDerivAt_thetaWeightedSeries hτ j).deriv
  rw [hzero]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd]

/-- The series `∑ₙ (π i n²)ᵏ e^{π i n² τ}`, the `k`-th derivative of `θ(τ)` computed
termwise. -/
private noncomputable def thetaNomeWeightedSeries (k : ℕ) (τ : ℂ) : ℂ :=
  ∑' n : ℤ, (π * I * n ^ 2) ^ k * cexp (π * I * n ^ 2 * τ)

private theorem norm_thetaNomeWeightedSeries_term_le {w : ℂ} {T : ℝ}
    (hT : 0 < T) (hw : T ≤ w.im) (k : ℕ) (n : ℤ) :
    ‖(π * I * n ^ 2) ^ k * cexp (π * I * n ^ 2 * w)‖ ≤
      π ^ k * (|n| ^ (2 * k) * Real.exp (-π * (T * n ^ 2 - 2 * 0 * |n|))) := by
  have hc : ‖(π * I * (n : ℂ) ^ 2) ^ k‖ = π ^ k * |n| ^ (2 * k) := by
    rw [norm_pow, norm_mul, norm_mul, Complex.norm_of_nonneg Real.pi_pos.le,
      norm_I, mul_one, norm_pow, norm_intCast, Int.cast_abs, mul_pow, ← pow_mul]
  rw [norm_mul, hc]
  have he : cexp (π * I * (n : ℂ) ^ 2 * w) = jacobiTheta₂_term n 0 w := by
    unfold jacobiTheta₂_term
    congr 1
    ring
  rw [he]
  simpa only [Int.cast_abs, mul_assoc] using mul_le_mul_of_nonneg_left
    (norm_jacobiTheta₂_term_le (S := 0) (z := (0 : ℂ)) (τ := w) hT (by norm_num) hw n)
    (show 0 ≤ π ^ k * (|n| : ℝ) ^ (2 * k) by positivity)

/-- Termwise differentiation of `thetaNomeWeightedSeries` in `τ`, on the half-plane
`T < im τ`. -/
private theorem hasDerivAt_thetaNomeWeightedSeries {τ : ℂ} (hτ : 0 < τ.im) (k : ℕ) :
    HasDerivAt (thetaNomeWeightedSeries k) (thetaNomeWeightedSeries (k + 1) τ) τ := by
  unfold thetaNomeWeightedSeries
  obtain ⟨T, hT, hTτ⟩ := exists_between hτ
  let u : ℤ → ℝ := fun n ↦
    π ^ (k + 1) * (|n| ^ (2 * (k + 1)) * Real.exp (-π * (T * n ^ 2 - 2 * 0 * |n|)))
  have hg (n : ℤ) (w : ℂ) (_hw : w ∈ {w : ℂ | T < w.im}) :
      HasDerivAt (fun w ↦ (π * I * n ^ 2) ^ k * cexp (π * I * n ^ 2 * w))
        ((π * I * n ^ 2) ^ (k + 1) * cexp (π * I * n ^ 2 * w)) w := by
    convert (((hasDerivAt_id w).const_mul (π * I * n ^ 2)).cexp.const_mul
      ((π * I * n ^ 2) ^ k)) using 1
    · simp only [id_eq]
    · simp only [id_eq]
      ring
  have hus : Summable u := (summable_pow_mul_jacobiTheta₂_term_bound 0 hT (2 * (k + 1))).mul_left _
  have hbase : Summable fun n : ℤ ↦ (π * I * n ^ 2) ^ k * cexp (π * I * n ^ 2 * τ) :=
    ((summable_pow_mul_jacobiTheta₂_term_bound 0 hT (2 * k)).mul_left (π ^ k)).of_norm_bounded
      (norm_thetaNomeWeightedSeries_term_le hT hTτ.le k)
  exact hasDerivAt_tsum_of_isPreconnected hus (continuous_im.isOpen_preimage _ isOpen_Ioi)
    (convex_halfSpace_im_gt T).isPreconnected hg
    (fun n w hw ↦ norm_thetaNomeWeightedSeries_term_le hT (le_of_lt hw) (k + 1) n) hTτ hbase hTτ

/-- **The iterated heat equation for the theta constant**: for `0 < τ.im`, the second derivative
of `θ = jacobiTheta` at `τ` is `((π i)² / 16) θ₃⁽⁴⁾(0|τ)`. -/
theorem deriv_deriv_jacobiTheta_eq_iteratedDeriv_four_jacobiThetaThree {τ : ℂ}
    (hτ : 0 < τ.im) :
    deriv (deriv jacobiTheta) τ =
      (π * I) ^ 2 / 16 * iteratedDeriv 4 (fun z ↦ jacobiThetaThree z τ) 0 := by
  have hzero : jacobiTheta = thetaNomeWeightedSeries 0 := by
    funext z
    simp only [thetaNomeWeightedSeries, pow_zero, one_mul, jacobiTheta]
  have hd01 : deriv (thetaNomeWeightedSeries 0) =ᶠ[nhds τ] thetaNomeWeightedSeries 1 := by
    filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hτ] with z hz
    exact (hasDerivAt_thetaNomeWeightedSeries hz 0).deriv
  rw [hzero, hd01.deriv_eq, (hasDerivAt_thetaNomeWeightedSeries hτ 1).deriv,
    iteratedDeriv_four_jacobiThetaThree_eq_weighted hτ]
  simp only [thetaNomeWeightedSeries, thetaWeightedSeries, zero_div, jacobiTheta₂_term,
    mul_zero, zero_add]
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  -- termwise: `(π i n²)² = ((π i)² / 16) (2 i n)⁴`
  linear_combination (π ^ 2 * (n : ℂ) ^ 4 * cexp (π * I * n ^ 2 * τ) * I ^ 2 * (1 - I ^ 2)) * I_sq

end TauCeti

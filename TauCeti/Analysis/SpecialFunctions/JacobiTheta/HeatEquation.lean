/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.Calculus.PeriodicDeriv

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

DLMF 20.13.1 lists `z` as real in its physical application. The general definitions in
DLMF 20.2.1–20.2.4 use complex `z`, and §20.2(ii) states that each theta function is entire in
`z`. That section describes analyticity for `Im τ > 0` and the natural boundary `Im τ = 0`
for `θ₃`, `θ₄`, `θ₁/sin z` and `θ₂/cos z`. Thus complex `z` is supported by the general source
convention; the derivative equations here are proved independently by the native series API.
The negative-half-plane totalization is not a classical analytic continuation across that
natural boundary.

The functions `θ₁` and `θ₂` carry the multiplier `e^{iz + iπτ/4}` and the shift `τ/2` in the
argument; both are instances of `e^{2ibz + iπb²τ} θ(z/π + c + bτ, τ)`, which satisfies the same
equation for all complex `b` and `c` (`TauCeti.hasDerivAt_cexp_mul_jacobiTheta₂_snd`).

The first-order equations are stated for `τ.im ≠ 0`: for `τ.im < 0` all these functions take
Mathlib's totalized
value `0` near `τ`, so both sides vanish. This lower-half-plane identity concerns the totalized
functions. On the real axis `σ ↦ θ(0, σ)` is not even
continuous (it is `0` at `σ = 0` and at least `1` at `σ = it`, `t > 0`).

The nome operator `nomeDeriv = (π i)⁻¹ d/dτ` has sum, product and period rules,
and its theta heat equation.

## Main results

* `TauCeti.hasDerivAt_jacobiThetaOne_snd`, …, `TauCeti.hasDerivAt_jacobiThetaFour_snd`: the heat
  equation for `θ₁, …, θ₄` (DLMF 20.13.1).
* `TauCeti.deriv_deriv_jacobiThetaThree_eq_iteratedDeriv_four`: for every `z : ℂ` and
  `τ.im ≠ 0`, the second `τ` derivative of `θ₃(z|τ)` is `(π i)² / 16` times its fourth
  `z` derivative. One weighted series supplies the derivatives in both variables.
* `TauCeti.deriv_deriv_jacobiTheta_eq_iteratedDeriv_four_jacobiThetaThree`: the `z = 0`
  specialization for the theta constant, also under `τ.im ≠ 0`.

* `TauCeti.nomeDeriv`, `nomeDeriv_add`, `nomeDeriv_mul`, `Function.Periodic.nomeDeriv`:
  the nome operator and its calculus rules.
* `TauCeti.nomeDeriv_jacobiThetaThree_zero`: the theta-constant nome heat equation.

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §21.4.
* K. Chandrasekharan, *Elliptic Functions*, Ch. V, (4.1).
* NIST *Digital Library of Mathematical Functions*, §§20.2(i)–20.2(iii), 20.13.1.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-- **The heat equation for `θ₃`** (DLMF 20.13.1): for `τ.im ≠ 0`,
`∂θ₃/∂τ (z|τ) = -(iπ/4) ∂²θ₃/∂z² (z|τ)`. For negative `τ.im` this is
a native totalization identity, not a classical lower-half-plane continuation. -/
theorem hasDerivAt_jacobiThetaThree_snd (z : ℂ) {τ : ℂ} (hτ : τ.im ≠ 0) :
    HasDerivAt (fun σ ↦ jacobiThetaThree z σ)
      (-(I * π / 4) * deriv^[2] (fun w ↦ jacobiThetaThree w τ) z) τ := by
  simpa [jacobiThetaThree_def] using hasDerivAt_cexp_mul_jacobiTheta₂_snd 0 0 z hτ

/-- **The heat equation for `θ₄`** (DLMF 20.13.1): for `τ.im ≠ 0`,
`∂θ₄/∂τ (z|τ) = -(iπ/4) ∂²θ₄/∂z² (z|τ)`. For negative `τ.im` this is
a native totalization identity, not a classical lower-half-plane continuation. -/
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
`∂θ₂/∂τ (z|τ) = -(iπ/4) ∂²θ₂/∂z² (z|τ)`. For negative `τ.im` this is
a native totalization identity, not a classical lower-half-plane continuation. -/
theorem hasDerivAt_jacobiThetaTwo_snd (z : ℂ) {τ : ℂ} (hτ : τ.im ≠ 0) :
    HasDerivAt (fun σ ↦ jacobiThetaTwo z σ)
      (-(I * π / 4) * deriv^[2] (fun w ↦ jacobiThetaTwo w τ) z) τ := by
  simp only [jacobiThetaTwo_eq_cexp_mul]
  exact hasDerivAt_cexp_mul_jacobiTheta₂_snd (1 / 2) 0 z hτ

/-- **The heat equation for `θ₁`** (DLMF 20.13.1): for `τ.im ≠ 0`,
`∂θ₁/∂τ (z|τ) = -(iπ/4) ∂²θ₁/∂z² (z|τ)`. For negative `τ.im` this is
a native totalization identity, not a classical lower-half-plane continuation. -/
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

private theorem iteratedDeriv_four_jacobiThetaThree_eq_weighted {z τ : ℂ} (hτ : 0 < τ.im) :
    iteratedDeriv 4 (fun w ↦ jacobiThetaThree w τ) z = thetaWeightedSeries τ 4 z := by
  have hzero : (fun z ↦ jacobiThetaThree z τ) = thetaWeightedSeries τ 0 := by
    funext z
    simp only [thetaWeightedSeries, pow_zero, one_mul, jacobiThetaThree_def, jacobiTheta₂]
  have hd (j : ℕ) : deriv (thetaWeightedSeries τ j) = thetaWeightedSeries τ (j + 1) := by
    funext z
    exact (hasDerivAt_thetaWeightedSeries hτ j).deriv
  rw [hzero]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd]

/-- Termwise differentiation of `thetaWeightedSeries` in `τ`. -/
private theorem hasDerivAt_thetaWeightedSeries_snd {z τ : ℂ} (hτ : 0 < τ.im) (k : ℕ) :
    HasDerivAt (fun σ ↦ thetaWeightedSeries σ k z)
      (-(I * π / 4) * thetaWeightedSeries τ (k + 2) z) τ := by
  unfold thetaWeightedSeries
  obtain ⟨T, hT, hTτ⟩ := exists_between hτ
  obtain ⟨S, hSz⟩ := exists_gt |(z / π).im|
  let u : ℤ → ℝ := fun n ↦
    π * 2 ^ k * (|n| ^ (k + 2) * Real.exp (-π * (T * n ^ 2 - 2 * S * |n|)))
  have hg (n : ℤ) (w : ℂ) (_hw : w ∈ {w : ℂ | T < w.im}) :
      HasDerivAt (fun w ↦ (2 * I * n) ^ k * jacobiTheta₂_term n (z / π) w)
        (-(I * π / 4) * ((2 * I * n) ^ (k + 2) * jacobiTheta₂_term n (z / π) w)) w := by
    have ha := ((((hasDerivAt_id w).const_mul (π * I * n ^ 2)).add_const
      (2 * π * I * n * (z / π))).cexp.const_mul ((2 * I * n) ^ k))
    convert ha using 1
    · simp only [jacobiTheta₂_term, id_eq, add_comm]
    · simp only [jacobiTheta₂_term, id_eq, pow_add, mul_pow, Complex.I_sq]
      field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]
      congr 2 <;> ring
  have hus : Summable u :=
    (summable_pow_mul_jacobiTheta₂_term_bound S hT (k + 2)).mul_left (π * 2 ^ k)
  have hbase : Summable fun n : ℤ ↦
      (2 * I * n) ^ k * jacobiTheta₂_term n (z / π) τ :=
    ((summable_pow_mul_jacobiTheta₂_term_bound S hT k).mul_left (2 ^ k)).of_norm_bounded
      (norm_thetaWeightedSeries_term_le hT hTτ hSz.le k)
  have hbound (n : ℤ) (w : ℂ) (hw : w ∈ {w : ℂ | T < w.im}) :
      ‖-(I * π / 4) * ((2 * I * n) ^ (k + 2) * jacobiTheta₂_term n (z / π) w)‖ ≤ u n := by
    rw [norm_mul, norm_neg, norm_div, norm_mul, norm_I, one_mul, norm_ofNat,
      Complex.norm_of_nonneg Real.pi_pos.le]
    have h := norm_thetaWeightedSeries_term_le hT hw hSz.le (k + 2) n
    dsimp only [u]
    convert mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ π / 4) using 1
    simp [pow_add]
    ring
  simpa only [tsum_mul_left] using hasDerivAt_tsum_of_isPreconnected hus
    (continuous_im.isOpen_preimage _ isOpen_Ioi) (convex_halfSpace_im_gt T).isPreconnected hg
    hbound hTτ hbase hTτ

/-- **The iterated heat equation for `θ₃`**: for `τ.im ≠ 0` and every `z`, the second
`τ`-derivative of `θ₃(z|τ)` is `((π i)² / 16) θ₃⁽⁴⁾(z|τ)`. -/
theorem deriv_deriv_jacobiThetaThree_eq_iteratedDeriv_four (z : ℂ) {τ : ℂ}
    (hτ : τ.im ≠ 0) :
    deriv (deriv fun σ ↦ jacobiThetaThree z σ) τ =
      (π * I) ^ 2 / 16 * iteratedDeriv 4 (fun w ↦ jacobiThetaThree w τ) z := by
  rcases hτ.lt_or_gt with hτ | hτ
  · have hzero : (fun σ ↦ jacobiThetaThree z σ) =ᶠ[nhds τ] 0 := by
      filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hτ] with σ hσ
      simpa only [jacobiThetaThree_def, Pi.zero_apply] using
        jacobiTheta₂_undef (z / π) hσ.le
    have hz : (fun w ↦ jacobiThetaThree w τ) = 0 := by
      funext w
      simpa only [jacobiThetaThree_def, Pi.zero_apply] using
        jacobiTheta₂_undef (w / π) hτ.le
    rw [hzero.deriv.deriv_eq, hz]
    simp
  · have hzero : (fun σ ↦ jacobiThetaThree z σ) =
        fun σ ↦ thetaWeightedSeries σ 0 z := by
      funext σ
      simp only [thetaWeightedSeries, pow_zero, one_mul, jacobiThetaThree_def, jacobiTheta₂]
    have hd01 : deriv (fun σ ↦ thetaWeightedSeries σ 0 z) =ᶠ[nhds τ]
        fun σ ↦ -(I * π / 4) * thetaWeightedSeries σ 2 z := by
      filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hτ] with σ hσ
      exact (hasDerivAt_thetaWeightedSeries_snd hσ 0).deriv
    rw [hzero, hd01.deriv_eq]
    rw [(hasDerivAt_thetaWeightedSeries_snd hτ 2).const_mul (-(I * π / 4)) |>.deriv,
      iteratedDeriv_four_jacobiThetaThree_eq_weighted hτ]
    ring

/-- The `z = 0` specialization of the iterated heat equation, written using
`jacobiTheta τ = jacobiThetaThree 0 τ`. -/
theorem deriv_deriv_jacobiTheta_eq_iteratedDeriv_four_jacobiThetaThree {τ : ℂ}
    (hτ : τ.im ≠ 0) :
    deriv (deriv jacobiTheta) τ =
      (π * I) ^ 2 / 16 * iteratedDeriv 4 (fun z ↦ jacobiThetaThree z τ) 0 := by
  simpa only [jacobiThetaThree_zero] using
    deriv_deriv_jacobiThetaThree_eq_iteratedDeriv_four 0 hτ

/-! ### The Euler operator in the nome -/

/-- **The Euler operator in the nome** `q = e^{π i τ}`: `q d/dq = (π i)⁻¹ d/dτ`. -/
noncomputable def nomeDeriv (f : ℂ → ℂ) (τ : ℂ) : ℂ :=
  (π * I)⁻¹ * deriv f τ

/-- The defining formula of `TauCeti.nomeDeriv`. -/
theorem nomeDeriv_def (f : ℂ → ℂ) (τ : ℂ) : nomeDeriv f τ = (π * I)⁻¹ * deriv f τ := (rfl)

/-- If `f` has derivative `f′` at `τ`, its Euler derivative in the nome is `(π i)⁻¹ f′`. -/
theorem _root_.HasDerivAt.nomeDeriv_eq {f : ℂ → ℂ} {f' τ : ℂ} (h : HasDerivAt f f' τ) :
    nomeDeriv f τ = (π * I)⁻¹ * f' := by
  rw [nomeDeriv_def, h.deriv]

/-- The Euler operator commutes with multiplication by constants. -/
theorem nomeDeriv_const_mul (c : ℂ) (f : ℂ → ℂ) (τ : ℂ) :
    nomeDeriv (fun σ ↦ c * f σ) τ = c * nomeDeriv f τ := by
  rw [nomeDeriv_def, nomeDeriv_def, deriv_const_mul_field']
  ring

/-- The nome derivative distributes over the sum of differentiable functions. -/
theorem nomeDeriv_add {f g : ℂ → ℂ} {τ : ℂ}
    (hf : DifferentiableAt ℂ f τ) (hg : DifferentiableAt ℂ g τ) :
    nomeDeriv (f + g) τ = nomeDeriv f τ + nomeDeriv g τ := by
  simp only [nomeDeriv_def, deriv_add hf hg, mul_add]

/-- The nome derivative satisfies the product rule for differentiable functions. -/
theorem nomeDeriv_mul {f g : ℂ → ℂ} {τ : ℂ}
    (hf : DifferentiableAt ℂ f τ) (hg : DifferentiableAt ℂ g τ) :
    nomeDeriv (f * g) τ = nomeDeriv f τ * g τ + f τ * nomeDeriv g τ := by
  simp only [nomeDeriv_def, deriv_mul hf hg]
  ring

/-- The Euler operator preserves periods. -/
theorem _root_.Function.Periodic.nomeDeriv {f : ℂ → ℂ} {c : ℂ} (hf : Function.Periodic f c) :
    Function.Periodic (nomeDeriv f) c := fun τ ↦ by
  rw [nomeDeriv_def, nomeDeriv_def, hf.deriv τ]

/-- **The heat equation in the nome**: for `τ.im ≠ 0`, `q d/dq θ₃(0|τ) = -θ₃′′(0|τ)/4`, the
second derivative being taken in the first variable. -/
theorem nomeDeriv_jacobiThetaThree_zero {τ : ℂ} (hτ : τ.im ≠ 0) :
    nomeDeriv (fun σ ↦ jacobiThetaThree 0 σ) τ =
      -iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) 0 / 4 := by
  rw [(hasDerivAt_jacobiThetaThree_snd 0 hτ).nomeDeriv_eq, iteratedDeriv_eq_iterate]
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Heisenberg's uncertainty inequality

Let `V` be a real inner product space of finite dimension `n ≥ 1`, and let `f` be a Schwartz
function on `V` with values in a complex Hilbert space. Heisenberg's inequality bounds the mass
`∫ ‖f‖²` by the second moments of `‖f‖²` about any point `y` and of `‖𝓕 f‖²` about any point `z`:
`(∫ ‖f‖²)² ≤ (4π/n)² (∫ ‖x - y‖² ‖f(x)‖² dx) (∫ ‖ξ - z‖² ‖𝓕 f(ξ)‖² dξ)`.

The proof gives a sharper statement for each direction `v`, with the moments of `⟪x - y, v⟫` and
`⟪ξ - z, v⟫`. Let `X f = ⟪· - y, v⟫ f` and `D f = ∂_v f - 2πi ⟪z, v⟫ f`. Integrating by parts in the
direction `v` gives `‖v‖² ∫ ‖f‖² = -2 Re ∫ ⟪X f, D f⟫`: the term of `D f` with the centre `z` does
not contribute, because `⟪f, 2πi ⟪z, v⟫ f⟫` is purely imaginary. By the Cauchy–Schwarz inequality
this is at most `2 ‖X f‖₂ ‖D f‖₂`. The Fourier transform of `D f` is `2πi ⟪ξ - z, v⟫ 𝓕 f(ξ)`, so
Plancherel's theorem turns `‖D f‖₂` into a moment of `𝓕 f`. The inequality in dimension `n` is the
sum over an orthonormal basis. No translation or modulation of `f` is needed.

## Main results

* `SchwartzMap.sq_norm_sq_mul_integral_norm_sq_le`: the inequality in one direction,
  `(‖v‖² ∫ ‖f‖²)² ≤ (4π)² (∫ ⟪x - y, v⟫² ‖f(x)‖² dx) (∫ ⟪ξ - z, v⟫² ‖𝓕 f(ξ)‖² dξ)`.
* `SchwartzMap.sq_integral_norm_sq_le`: Heisenberg's inequality in dimension `n ≥ 1`.

## References

* E. M. Stein and R. Shakarchi, *Fourier Analysis: An Introduction*, Chapter 5, Theorem 4.1, p. 158
  (dimension one), and Chapter 6, Exercise 6, p. 209 (dimension `n`).
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Exercise 2.2.13, pp. 118–119.
* The proof by integration by parts in the directions of an orthonormal basis is adapted from
  B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>), file
  `SFIT/Fourier/Uncertainty.lean`.
-/

public section

open MeasureTheory Module
open scoped FourierTransform LineDeriv Real SchwartzMap InnerProductSpace

namespace SchwartzMap

variable {V F H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The Schwartz function `x ↦ ⟪x - y, v⟫ f(x)`, written `X f` below. -/
private noncomputable def position (v y : V) (f : 𝓢(V, F)) : 𝓢(V, F) :=
  smulLeftCLM F (fun x ↦ ⟪x - y, v⟫_ℝ) f

/-- The defining formula of `position`. -/
private theorem position_apply (v y : V) (f : 𝓢(V, F)) (x : V) :
    position v y f x = ⟪x - y, v⟫_ℝ • f x :=
  smulLeftCLM_apply_apply (by simp only [inner_sub_left]; fun_prop) f x

/-- The pointwise square of the norm of `position v y f`. -/
private theorem norm_position_apply_sq (v y : V) (f : 𝓢(V, F)) (x : V) :
    ‖position v y f x‖ ^ 2 = ⟪x - y, v⟫_ℝ ^ 2 * ‖f x‖ ^ 2 := by
  rw [position_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The Schwartz function `∂_v f - 2πi ⟪z, v⟫ f`, written `D f` below. -/
private noncomputable def momentum (v z : V) (f : 𝓢(V, F)) : 𝓢(V, F) :=
  ∂_{v} f - (2 * π * Complex.I * ⟪z, v⟫_ℝ : ℂ) • f

/-- The defining formula of `momentum`. -/
private theorem momentum_apply (v z : V) (f : 𝓢(V, F)) (x : V) :
    momentum v z f x = fderiv ℝ f x v - (2 * π * Complex.I * ⟪z, v⟫_ℝ : ℂ) • f x := by
  rw [momentum, sub_apply, smul_apply, lineDerivOp_apply_eq_fderiv]

/-- The directional derivative of `x ↦ ⟪x - y, v⟫ ‖f(x)‖²` is
`‖v‖² ‖f‖² + 2 Re ⟪X f, D f⟫`, for every centre `z` in `D f`. -/
private theorem fderiv_inner_mul_norm_sq_apply (f : 𝓢(V, H)) (v y z x : V) :
    fderiv ℝ (fun x ↦ ⟪x - y, v⟫_ℝ * ‖f x‖ ^ 2) x v =
      ‖v‖ ^ 2 * ‖f x‖ ^ 2 + 2 * (⟪position v y f x, momentum v z f x⟫_ℂ).re := by
  let _ : InnerProductSpace ℝ H := .rclikeToReal ℂ H
  have h₁ : HasFDerivAt (fun x ↦ ⟪x - y, v⟫_ℝ) (innerSL ℝ v) x := by
    have h := (innerSL ℝ v).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
    simpa [Function.comp_def, real_inner_comm] using h
  have h₂ : HasFDerivAt (fun x ↦ ⟪x - y, v⟫_ℝ * ‖f x‖ ^ 2) _ x := h₁.mul (f.hasFDerivAt x).norm_sq
  rw [h₂.fderiv]
  -- The term with `z` is `⟪x - y, v⟫ · 2πi ⟪z, v⟫ ‖f x‖²`, with zero real part.
  have hD : (⟪position v y f x, momentum v z f x⟫_ℂ).re =
      ⟪x - y, v⟫_ℝ * (⟪f x, fderiv ℝ f x v⟫_ℂ).re := by
    rw [position_apply, momentum_apply, ← Complex.coe_smul, inner_smul_left, inner_sub_right,
      inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  rw [hD]
  simp [real_inner_eq_re_inner ℂ]
  ring

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The squared norm of `position v y f` is integrable. -/
private theorem integrable_inner_sq_mul_norm_sq (f : 𝓢(V, F)) (v y : V) :
    Integrable fun x ↦ ⟪x - y, v⟫_ℝ ^ 2 * ‖f x‖ ^ 2 := by
  simpa [norm_position_apply_sq] using (position v y f).integrable_norm_pow_mul_norm_sq
    (μ := volume) 0

/-- **Integration by parts.** `‖v‖² ∫ ‖f‖² = -2 Re ∫ ⟪X f, D f⟫`. -/
private theorem norm_sq_mul_integral_norm_sq_eq (f : 𝓢(V, H)) (v y z : V) :
    ‖v‖ ^ 2 * ∫ x, ‖f x‖ ^ 2 =
      -(2 * (⟪(position v y f).toLp 2, (momentum v z f).toLp 2⟫_ℂ).re) := by
  -- `u = ⟪· - y, v⟫ ‖f‖²` has integrable directional derivative `‖v‖² ‖f‖² + 2 Re ⟪X f, D f⟫`.
  have hf : Integrable fun x ↦ ‖v‖ ^ 2 * ‖f x‖ ^ 2 := by
    simpa using (f.integrable_norm_pow_mul_norm_sq (μ := volume) 0).const_mul (‖v‖ ^ 2)
  have hXD : Integrable fun x ↦ ⟪position v y f x, momentum v z f x⟫_ℂ :=
    integrable_inner (μ := volume) (position v y f) (momentum v z f)
  have hu : Integrable fun x ↦ ⟪x - y, v⟫_ℝ * ‖f x‖ ^ 2 := by
    refine (integrable_inner (𝕜 := ℂ) (μ := volume) (position v y f) f).re.congr
      (.of_forall fun x ↦ ?_)
    simp only [position_apply, ← Complex.coe_smul, inner_smul_left, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have h0 := TauCeti.integral_fderiv_apply_eq_zero_of_integrable (v := v)
    (by let _ : InnerProductSpace ℝ H := .rclikeToReal ℂ H
        exact ((differentiable_id.sub_const y).inner ℝ (differentiable_const v)).mul
          (f.differentiable.norm_sq ℝ)) hu (by
      simp_rw [fderiv_inner_mul_norm_sq_apply f v y z]
      exact hf.add (hXD.re.const_mul 2))
  simp_rw [fderiv_inner_mul_norm_sq_apply f v y z] at h0
  have hre : ∫ x, (⟪position v y f x, momentum v z f x⟫_ℂ).re =
      (∫ x, ⟪position v y f x, momentum v z f x⟫_ℂ).re := integral_re hXD
  have hadd := integral_add hf (hXD.re.const_mul 2)
  simp only [RCLike.re_eq_complex_re, integral_const_mul] at hadd
  rw [inner_toL2_toL2_eq _ _ volume, ← hre]
  linarith

/-- **Plancherel's theorem** for `D f`. -/
private theorem integral_norm_sq_momentum [CompleteSpace H] (f : 𝓢(V, H)) (v z : V) :
    ∫ x, ‖momentum v z f x‖ ^ 2 =
      (2 * π) ^ 2 * ∫ ξ, ⟪ξ - z, v⟫_ℝ ^ 2 * ‖𝓕 f ξ‖ ^ 2 := by
  have h (ξ : V) : 𝓕 (momentum v z f) ξ = (2 * π * Complex.I : ℂ) • position v z (𝓕 f) ξ := by
    have hg : (⟪·, v⟫_ℝ).HasTemperateGrowth := Function.hasTemperateGrowth_inner_left v
    simp [momentum, fourier_lineDerivOp_eq, position_apply, inner_sub_left, sub_smul,
      smul_sub, mul_smul, smulLeftCLM_apply_apply hg, FourierTransform.fourier_sub,
      FourierTransform.fourier_smul]
  rw [← integral_norm_sq_fourier, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp [h, norm_smul, mul_pow, norm_position_apply_sq, abs_of_pos Real.pi_pos]

/-- **Heisenberg's inequality in one direction.** For a Schwartz function `f` with values in a
complex Hilbert space, a direction `v` and centres `y` and `z`,
`(‖v‖² ∫ ‖f‖²)² ≤ (4π)² (∫ ⟪x - y, v⟫² ‖f(x)‖² dx) (∫ ⟪ξ - z, v⟫² ‖𝓕 f(ξ)‖² dξ)`. -/
theorem sq_norm_sq_mul_integral_norm_sq_le [CompleteSpace H] (f : 𝓢(V, H)) (v y z : V) :
    (‖v‖ ^ 2 * ∫ x, ‖f x‖ ^ 2) ^ 2 ≤ (4 * π) ^ 2 * (∫ x, ⟪x - y, v⟫_ℝ ^ 2 * ‖f x‖ ^ 2) *
      ∫ ξ, ⟪ξ - z, v⟫_ℝ ^ 2 * ‖𝓕 f ξ‖ ^ 2 := by
  set X := (position v y f).toLp 2 with hX
  set D := (momentum v z f).toLp 2 with hD
  have hXsq : ‖X‖ ^ 2 = ∫ x, ⟪x - y, v⟫_ℝ ^ 2 * ‖f x‖ ^ 2 := by
    simp [hX, norm_toLp_sq, norm_position_apply_sq]
  have hDsq : ‖D‖ ^ 2 = (2 * π) ^ 2 * ∫ ξ, ⟪ξ - z, v⟫_ℝ ^ 2 * ‖𝓕 f ξ‖ ^ 2 := by
    rw [hD, norm_toLp_sq, integral_norm_sq_momentum]
  calc (‖v‖ ^ 2 * ∫ x, ‖f x‖ ^ 2) ^ 2 = 4 * (⟪X, D⟫_ℂ).re ^ 2 := by
        rw [norm_sq_mul_integral_norm_sq_eq f v y z]
        ring
    _ ≤ 4 * (‖X‖ * ‖D‖) ^ 2 := by
        rw [← sq_abs]
        gcongr
        exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm X D)
    _ = _ := by
        rw [mul_pow, hXsq, hDsq]
        ring

/-- The second moment of `‖f‖²` about `y` is the sum of its moments in the directions of an
orthonormal basis. -/
private theorem sum_integral_inner_sq_mul_norm_sq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (f : 𝓢(V, F)) (y : V) :
    ∑ i, ∫ x, ⟪x - y, b i⟫_ℝ ^ 2 * ‖f x‖ ^ 2 = ∫ x, ‖x - y‖ ^ 2 * ‖f x‖ ^ 2 := by
  rw [← integral_finsetSum _ fun i _ ↦ integrable_inner_sq_mul_norm_sq f (b i) y]
  simp_rw [← Finset.sum_mul, b.sum_sq_inner_left]

/-- **Heisenberg's uncertainty inequality.** For a Schwartz function `f` on a real inner product
space of finite dimension `n ≥ 1`, with values in a complex Hilbert space, and for any `y` and `z`,
`(∫ ‖f‖²)² ≤ (4π/n)² (∫ ‖x - y‖² ‖f(x)‖² dx) (∫ ‖ξ - z‖² ‖𝓕 f(ξ)‖² dξ)`. -/
theorem sq_integral_norm_sq_le [Nontrivial V] [CompleteSpace H] (f : 𝓢(V, H)) (y z : V) :
    (∫ x, ‖f x‖ ^ 2) ^ 2 ≤ (4 * π / finrank ℝ V) ^ 2 *
      (∫ x, ‖x - y‖ ^ 2 * ‖f x‖ ^ 2) * (∫ ξ, ‖ξ - z‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2) := by
  let b := stdOrthonormalBasis ℝ V
  let A (i : Fin (finrank ℝ V)) : ℝ := ∫ x, ⟪x - y, b i⟫_ℝ ^ 2 * ‖f x‖ ^ 2
  let B (i : Fin (finrank ℝ V)) : ℝ := ∫ ξ, ⟪ξ - z, b i⟫_ℝ ^ 2 * ‖𝓕 f ξ‖ ^ 2
  have hA (i) : 0 ≤ A i := integral_nonneg fun _ ↦ by positivity
  have hB (i) : 0 ≤ B i := integral_nonneg fun _ ↦ by positivity
  have hn : (0 : ℝ) < finrank ℝ V := mod_cast finrank_pos
  have hdir (i) : ∫ x, ‖f x‖ ^ 2 ≤ 4 * π * (√(A i) * √(B i)) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    simpa [A, B, mul_pow, Real.sq_sqrt (hA i), Real.sq_sqrt (hB i), mul_assoc] using
      sq_norm_sq_mul_integral_norm_sq_le f (b i) y z
  have hsum : finrank ℝ V * ∫ x, ‖f x‖ ^ 2 ≤ 4 * π * (√(∑ i, A i) * √(∑ i, B i)) :=
    calc finrank ℝ V * ∫ x, ‖f x‖ ^ 2 = ∑ _i : Fin (finrank ℝ V), ∫ x, ‖f x‖ ^ 2 := by simp
      _ ≤ ∑ i, 4 * π * (√(A i) * √(B i)) := Finset.sum_le_sum fun i _ ↦ hdir i
      _ ≤ 4 * π * (√(∑ i, A i) * √(∑ i, B i)) := by
        rw [← Finset.mul_sum]
        gcongr
        exact Real.sum_sqrt_mul_sqrt_le _ hA hB
  rw [sum_integral_inner_sq_mul_norm_sq b f y, sum_integral_inner_sq_mul_norm_sq b (𝓕 f) z,
    ← le_div_iff₀' hn] at hsum
  have hf : 0 ≤ ∫ x, ‖x - y‖ ^ 2 * ‖f x‖ ^ 2 := integral_nonneg fun _ ↦ by positivity
  have hg : 0 ≤ ∫ ξ, ‖ξ - z‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2 := integral_nonneg fun _ ↦ by positivity
  refine (pow_le_pow_left₀ (integral_nonneg fun _ ↦ by positivity) hsum 2).trans_eq ?_
  linear_combination (4 * π / finrank ℝ V) ^ 2 * (
    √(∫ ξ, ‖ξ - z‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2) ^ 2 * Real.sq_sqrt hf +
      (∫ x, ‖x - y‖ ^ 2 * ‖f x‖ ^ 2) * Real.sq_sqrt hg)

end SchwartzMap

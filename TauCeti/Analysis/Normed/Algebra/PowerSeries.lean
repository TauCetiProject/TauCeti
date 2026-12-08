/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Calculus.FDeriv.Pow

/-!
# Power series in a Banach algebra

For scalar coefficients `a : ℕ → 𝕜` and an element `x` of a normed `𝕜`-algebra `𝔸`, this file
treats the power series `∑ₖ aₖ xᵏ`, for `‖x‖` below the radius of convergence of the scalar
series `∑ₖ aₖ zᵏ` (the radius of `FormalMultilinearSeries.ofScalars 𝕜 a`).

If `‖1‖ = 1`, then `‖∑ₖ aₖ xᵏ‖ ≤ ∑ₖ ‖aₖ‖ ‖x‖ᵏ`. If `𝔸` is complete and `𝕜` is `ℝ` or `ℂ`, the
function `y ↦ ∑ₖ aₖ yᵏ` is differentiable at `x`, with derivative
`E ↦ ∑ₖ aₖ₊₁ ∑_{j ≤ k} xʲ E xᵏ⁻ʲ` of norm at most `∑ₖ (k + 1) ‖aₖ₊₁‖ ‖x‖ᵏ`; this bound holds
for every submultiplicative norm, also when `‖1‖ ≠ 1`. The algebra need not be commutative. For
matrices, the derivative is the Frechet derivative of the matrix function `∑ₖ aₖ Aᵏ`.

## Main results

* `TauCeti.norm_tsum_smul_pow_le`: the value bound `‖∑ₖ aₖ xᵏ‖ ≤ ∑ₖ ‖aₖ‖ ‖x‖ᵏ` if `‖1‖ = 1`.
* `TauCeti.differentiableAt_tsum_smul_pow`, `TauCeti.fderiv_tsum_smul_pow_apply`,
  `TauCeti.norm_fderiv_tsum_smul_pow_le`: the power series is differentiable below the radius of
  convergence, with the derivative and the norm bound above.
* `TauCeti.hasFDerivAt_tsum_smul_pow`: these three statements together, for some derivative.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008: Problem 3.6,
  p. 70, and Theorem 4.7, p. 76.
-/

public section

open Finset FormalMultilinearSeries
open scoped ENNReal NNReal

namespace TauCeti

section Value

/-- **The value bound for a power series**: in a normed algebra with `‖1‖ = 1`,
`‖∑ₖ aₖ xᵏ‖ ≤ ∑ₖ ‖aₖ‖ ‖x‖ᵏ` if the series on the right converges. Completeness is not needed:
if the series on the left does not converge, its sum is `0` by convention. -/
theorem norm_tsum_smul_pow_le_of_summable {𝕜 𝔸 : Type*} [NormedField 𝕜] [SeminormedRing 𝔸]
    [NormedSpace 𝕜 𝔸] [NormOneClass 𝔸] (a : ℕ → 𝕜) {x : 𝔸}
    (hx : Summable fun k ↦ ‖a k‖ * ‖x‖ ^ k) :
    ‖∑' k, a k • x ^ k‖ ≤ ∑' k, ‖a k‖ * ‖x‖ ^ k := by
  have hle (k : ℕ) : ‖a k • x ^ k‖ ≤ ‖a k‖ * ‖x‖ ^ k := by
    rw [norm_smul]
    gcongr
    exact norm_pow_le x k
  have hs : Summable fun k ↦ ‖a k • x ^ k‖ := hx.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hle hx)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- **The value bound for a power series**: in a normed algebra with `‖1‖ = 1`,
`‖∑ₖ aₖ xᵏ‖ ≤ ∑ₖ ‖aₖ‖ ‖x‖ᵏ` for `‖x‖` below the radius of convergence of the scalar series
`∑ₖ aₖ zᵏ`. -/
theorem norm_tsum_smul_pow_le {𝔸 : Type*} [SeminormedRing 𝔸] [NormedSpace 𝕜 𝔸] [NormOneClass 𝔸]
    (a : ℕ → 𝕜) {x : 𝔸} (hx : (‖x‖₊ : ℝ≥0∞) < (ofScalars 𝕜 a).radius) :
    ‖∑' k, a k • x ^ k‖ ≤ ∑' k, ‖a k‖ * ‖x‖ ^ k :=
  norm_tsum_smul_pow_le_of_summable a
    (by simpa only [ofScalars_norm, coe_nnNorm] using (ofScalars 𝕜 a).summable_norm_mul_pow hx)

/-- Below the radius of convergence of the scalar series `∑ₖ aₖ zᵏ`, the series
`∑ₖ (k + 1) ‖aₖ₊₁‖ rᵏ` of the termwise derivative converges. -/
private theorem summable_succ_mul_norm_mul_pow_of_lt_radius (a : ℕ → 𝕜) {r : ℝ≥0}
    (hr : (r : ℝ≥0∞) < (ofScalars 𝕜 a).radius) :
    Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖a (k + 1)‖ * (r : ℝ) ^ k := by
  obtain ⟨r', hrr', hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
  have hrr' : (r : ℝ) < r' := by exact_mod_cast hrr'
  have hr'0 : (0 : ℝ) < r' := r.coe_nonneg.trans_lt hrr'
  obtain ⟨C, -, hle⟩ := (ofScalars 𝕜 a).norm_mul_pow_le_of_lt_radius hr'
  have hq : ‖(r : ℝ) / r'‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity), div_lt_one hr'0]
    exact hrr'
  have hgeom : Summable fun k : ℕ ↦ ((k : ℝ) + 1) * ((r : ℝ) / r') ^ k := by
    simpa only [pow_one, add_mul, one_mul] using
      (summable_pow_mul_geometric_of_norm_lt_one 1 hq).add (summable_geometric_of_norm_lt_one hq)
  refine (hgeom.mul_left (C / r')).of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
  have h1 := hle (k + 1)
  rw [ofScalars_norm] at h1
  rw [Nat.cast_add_one]
  calc ((k : ℝ) + 1) * ‖a (k + 1)‖ * (r : ℝ) ^ k
    _ = ((k : ℝ) + 1) * (‖a (k + 1)‖ * (r' : ℝ) ^ (k + 1)) *
          ((r : ℝ) ^ k / (r' : ℝ) ^ (k + 1)) := by
        field_simp
    _ ≤ ((k : ℝ) + 1) * C * ((r : ℝ) ^ k / (r' : ℝ) ^ (k + 1)) := by gcongr
    _ = C / r' * (((k : ℝ) + 1) * ((r : ℝ) / r') ^ k) := by
        rw [div_pow, pow_succ]
        field_simp

/-- The majorant series `∑ₙ n ‖aₙ‖ rⁿ⁻¹` of the termwise derivative, with the term `n = 0`. -/
private theorem summable_natCast_mul_norm_mul_pow_pred (a : ℕ → 𝕜) {r : ℝ≥0}
    (hr : (r : ℝ≥0∞) < (ofScalars 𝕜 a).radius) :
    Summable fun n : ℕ ↦ (n : ℝ) * ‖a n‖ * (r : ℝ) ^ (n - 1) := by
  refine (summable_nat_add_iff 1).mp ?_
  simpa only [add_tsub_cancel_right] using summable_succ_mul_norm_mul_pow_of_lt_radius a hr

/-- The majorant series of the termwise derivative, without its vanishing term `n = 0`. -/
private theorem tsum_natCast_mul_norm_mul_pow_pred (a : ℕ → 𝕜) {r : ℝ≥0}
    (hr : (r : ℝ≥0∞) < (ofScalars 𝕜 a).radius) :
    ∑' n : ℕ, (n : ℝ) * ‖a n‖ * (r : ℝ) ^ (n - 1) =
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ‖a (k + 1)‖ * (r : ℝ) ^ k := by
  rw [(summable_natCast_mul_norm_mul_pow_pred a hr).tsum_eq_zero_add, Nat.cast_zero, zero_mul,
    zero_mul, zero_add]
  simp only [add_tsub_cancel_right]

end Value

section Deriv

variable {𝕜 𝔸 : Type*} [NontriviallyNormedField 𝕜] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]

/-- The derivative of the term `c yⁿ` has norm at most `n ‖c‖ ‖x‖ⁿ⁻¹`. -/
private theorem norm_smul_fderiv_pow_le (c : 𝕜) (n : ℕ) (x : 𝔸) :
    ‖c • fderiv 𝕜 (fun y : 𝔸 ↦ y ^ n) x‖ ≤ (n : ℝ) * ‖c‖ * ‖x‖ ^ (n - 1) := by
  rw [norm_smul, mul_comm (n : ℝ), mul_assoc]
  gcongr
  exact norm_fderiv_pow_le n x

/-- The series of the derivatives of the terms `aₖ yᵏ` converges absolutely below the radius of
convergence. -/
private theorem summable_norm_smul_fderiv_pow (a : ℕ → 𝕜) {x : 𝔸}
    (hx : (‖x‖₊ : ℝ≥0∞) < (ofScalars 𝕜 a).radius) :
    Summable fun k : ℕ ↦ ‖a k • fderiv 𝕜 (fun y : 𝔸 ↦ y ^ k) x‖ :=
  (summable_natCast_mul_norm_mul_pow_pred a hx).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun k ↦ norm_smul_fderiv_pow_le (a k) k x

variable [IsRCLikeNormedField 𝕜] [CompleteSpace 𝔸]

/-- Termwise differentiation of a power series in a Banach algebra, below the radius of
convergence. -/
private theorem hasFDerivAt_tsum_smul_pow_aux (a : ℕ → 𝕜) {x : 𝔸}
    (hx : (‖x‖₊ : ℝ≥0∞) < (ofScalars 𝕜 a).radius) :
    HasFDerivAt (fun y : 𝔸 ↦ ∑' k, a k • y ^ k)
      (∑' k, a k • fderiv 𝕜 (fun y : 𝔸 ↦ y ^ k) x) x := by
  obtain ⟨r, hxr, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hx
  have hxr : ‖x‖ < r := by exact_mod_cast hxr
  have hf : ∀ (n : ℕ) (y : 𝔸), y ∈ Metric.ball (0 : 𝔸) r →
      HasFDerivAt (fun y : 𝔸 ↦ a n • y ^ n) (a n • fderiv 𝕜 (fun y : 𝔸 ↦ y ^ n) y) y :=
    fun n y _ ↦ (differentiableAt_pow n).hasFDerivAt.const_smul (a n)
  have hf' : ∀ (n : ℕ) (y : 𝔸), y ∈ Metric.ball (0 : 𝔸) r →
      ‖a n • fderiv 𝕜 (fun y : 𝔸 ↦ y ^ n) y‖ ≤ (n : ℝ) * ‖a n‖ * (r : ℝ) ^ (n - 1) := by
    intro n y hy
    rw [mem_ball_zero_iff] at hy
    exact (norm_smul_fderiv_pow_le (a n) n y).trans (by gcongr)
  have hf0 : Summable fun n : ℕ ↦ a n • (0 : 𝔸) ^ n := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rw [zero_pow (by simpa using hn), smul_zero]
  -- The ball is convex for the real structure underlying `𝕜`, hence preconnected.
  have hpre : IsPreconnected (Metric.ball (0 : 𝔸) r) := by
    let _ : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
    let _ : NormedSpace ℝ 𝔸 := NormedSpace.restrictScalars ℝ 𝕜 𝔸
    exact (convex_ball (0 : 𝔸) r).isPreconnected
  exact hasFDerivAt_tsum_of_isPreconnected (f := fun (n : ℕ) (y : 𝔸) ↦ a n • y ^ n)
    (f' := fun (n : ℕ) (y : 𝔸) ↦ a n • fderiv 𝕜 (fun y : 𝔸 ↦ y ^ n) y)
    (summable_natCast_mul_norm_mul_pow_pred a hr) Metric.isOpen_ball hpre hf hf'
    (Metric.mem_ball_self ((norm_nonneg x).trans_lt hxr)) hf0 (mem_ball_zero_iff.mpr hxr)

/-- In a Banach algebra over `ℝ` or `ℂ`, the power series `y ↦ ∑ₖ aₖ yᵏ` is differentiable at
every `x` with `‖x‖` below the radius of convergence of the scalar series. -/
theorem differentiableAt_tsum_smul_pow (a : ℕ → 𝕜) {x : 𝔸}
    (hx : (‖x‖₊ : ℝ≥0∞) < (ofScalars 𝕜 a).radius) :
    DifferentiableAt 𝕜 (fun y : 𝔸 ↦ ∑' k, a k • y ^ k) x :=
  (hasFDerivAt_tsum_smul_pow_aux a hx).differentiableAt

/-- **The derivative of a power series** in a Banach algebra over `ℝ` or `ℂ`: for `‖x‖` below
the radius of convergence, the derivative of `y ↦ ∑ₖ aₖ yᵏ` at `x` is
`E ↦ ∑ₖ aₖ₊₁ ∑_{j ≤ k} xʲ E xᵏ⁻ʲ`. -/
theorem fderiv_tsum_smul_pow_apply (a : ℕ → 𝕜) {x : 𝔸}
    (hx : (‖x‖₊ : ℝ≥0∞) < (ofScalars 𝕜 a).radius) (v : 𝔸) :
    fderiv 𝕜 (fun y : 𝔸 ↦ ∑' k, a k • y ^ k) x v =
      ∑' k, a (k + 1) • ∑ j ∈ range (k + 1), x ^ j * v * x ^ (k - j) := by
  have hs := (summable_norm_smul_fderiv_pow a hx).of_norm
  have happ : (∑' k, a k • fderiv 𝕜 (fun y : 𝔸 ↦ y ^ k) x) v =
      ∑' k, (a k • fderiv 𝕜 (fun y : 𝔸 ↦ y ^ k) x) v := by
    simpa only [ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply 𝕜 𝔸 v).map_tsum hs
  have hsv : Summable fun k : ℕ ↦ (a k • fderiv 𝕜 (fun y : 𝔸 ↦ y ^ k) x) v := by
    simpa only [ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply 𝕜 𝔸 v).summable hs
  rw [(hasFDerivAt_tsum_smul_pow_aux a hx).fderiv, happ, hsv.tsum_eq_zero_add]
  simp only [_root_.smul_apply, fderiv_pow_apply, range_zero, sum_empty, smul_zero, zero_add,
    add_tsub_cancel_right]

/-- **The norm of the derivative of a power series** in a Banach algebra over `ℝ` or `ℂ`: for
`‖x‖` below the radius of convergence, the derivative of `y ↦ ∑ₖ aₖ yᵏ` at `x` has norm at most
`∑ₖ (k + 1) ‖aₖ₊₁‖ ‖x‖ᵏ`. The norm need not satisfy `‖1‖ = 1`. -/
theorem norm_fderiv_tsum_smul_pow_le (a : ℕ → 𝕜) {x : 𝔸}
    (hx : (‖x‖₊ : ℝ≥0∞) < (ofScalars 𝕜 a).radius) :
    ‖fderiv 𝕜 (fun y : 𝔸 ↦ ∑' k, a k • y ^ k) x‖ ≤
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ‖a (k + 1)‖ * ‖x‖ ^ k := by
  have hs := summable_norm_smul_fderiv_pow a hx
  have hu := summable_natCast_mul_norm_mul_pow_pred a hx
  have h := tsum_natCast_mul_norm_mul_pow_pred a hx
  rw [coe_nnNorm] at h hu
  rw [(hasFDerivAt_tsum_smul_pow_aux a hx).fderiv, ← h]
  exact (norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum (fun k ↦ norm_smul_fderiv_pow_le (a k) k x) hu)

/-- **The derivative of a power series** in a Banach algebra over `ℝ` or `ℂ`: for `‖x‖` below
the radius of convergence of the scalar series `∑ₖ aₖ zᵏ`, the map `y ↦ ∑ₖ aₖ yᵏ` has a
derivative `L` at `x`, with `L E = ∑ₖ aₖ₊₁ ∑_{j ≤ k} xʲ E xᵏ⁻ʲ` and
`‖L‖ ≤ ∑ₖ (k + 1) ‖aₖ₊₁‖ ‖x‖ᵏ`. The derivative is `fderiv`: see `fderiv_tsum_smul_pow_apply`
and `norm_fderiv_tsum_smul_pow_le`. -/
theorem hasFDerivAt_tsum_smul_pow (a : ℕ → 𝕜) {x : 𝔸}
    (hx : (‖x‖₊ : ℝ≥0∞) < (ofScalars 𝕜 a).radius) :
    ∃ L : 𝔸 →L[𝕜] 𝔸, HasFDerivAt (fun y ↦ ∑' k, a k • y ^ k) L x ∧
      (∀ E, L E = ∑' k, a (k + 1) • ∑ j ∈ range (k + 1), x ^ j * E * x ^ (k - j)) ∧
      ‖L‖ ≤ ∑' k, ((k + 1 : ℕ) : ℝ) * ‖a (k + 1)‖ * ‖x‖ ^ k :=
  ⟨_, (differentiableAt_tsum_smul_pow a hx).hasFDerivAt, fderiv_tsum_smul_pow_apply a hx,
    norm_fderiv_tsum_smul_pow_le a hx⟩

end Deriv

end TauCeti

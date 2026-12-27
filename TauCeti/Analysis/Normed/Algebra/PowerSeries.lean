/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Calculus.FDeriv.Pow
import TauCeti.RingTheory.PowerSeries.EvalAt
import TauCeti.RingTheory.PowerSeries.Radius

/-!
# Power series in a Banach algebra

For scalar coefficients `a : ℕ → 𝕜` and an element `x` of a normed `𝕜`-algebra `𝔸`, this file
treats the power series `∑ₖ aₖ xᵏ`, for `‖x‖` below the radius of convergence of the scalar
series `∑ₖ aₖ zᵏ` (the radius of `FormalMultilinearSeries.ofScalars 𝕜 a`).

If `‖1‖ = 1`, then `‖∑ₖ aₖ xᵏ‖ ≤ ∑ₖ ‖aₖ‖ ‖x‖ᵏ`. If `𝔸` is complete, the
function `y ↦ ∑ₖ aₖ yᵏ` is differentiable at `x`, with derivative
`E ↦ ∑ₖ aₖ₊₁ ∑_{j ≤ k} xʲ E xᵏ⁻ʲ` of norm at most `∑ₖ (k + 1) ‖aₖ₊₁‖ ‖x‖ᵏ`; this bound holds
for every submultiplicative norm, also when `‖1‖ ≠ 1`. The algebra need not be commutative. For
matrices, the derivative is the Frechet derivative of the matrix function `∑ₖ aₖ Aᵏ`.

## Main results

* `TauCeti.norm_tsum_smul_pow_le`: the value bound `‖∑ₖ aₖ xᵏ‖ ≤ ∑ₖ ‖aₖ‖ ‖x‖ᵏ` if `‖1‖ = 1`.
* `TauCeti.differentiableAt_tsum_smul_pow`, `TauCeti.fderiv_tsum_smul_pow_apply`,
  `TauCeti.norm_fderiv_tsum_smul_pow_le`: the power series is differentiable below the radius of
  convergence, with the derivative and the norm bound above.
* `TauCeti.hasFDerivAt_tsum_smul_pow_of_lt_radius`: the derivative as a convergent operator sum.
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

/-- **The value bound for a power series**: in a seminormed ring with a bounded scalar action
and `‖1‖ = 1`,
`‖∑ₖ aₖ xᵏ‖ ≤ ∑ₖ ‖aₖ‖ ‖x‖ᵏ` if the series on the right converges. Completeness is not needed:
if the series on the left does not converge, its sum is `0` by convention. -/
theorem norm_tsum_smul_pow_le_of_summable {R 𝔸 : Type*} [SeminormedAddGroup R]
    [SeminormedRing 𝔸] [SMulZeroClass R 𝔸] [IsBoundedSMul R 𝔸] [NormOneClass 𝔸] (a : ℕ → R) {x : 𝔸}
    (hx : Summable fun k ↦ ‖a k‖ * ‖x‖ ^ k) :
    ‖∑' k, a k • x ^ k‖ ≤ ∑' k, ‖a k‖ * ‖x‖ ^ k := by
  have hle (k : ℕ) : ‖a k • x ^ k‖ ≤ ‖a k‖ * ‖x‖ ^ k := by
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_pow_le x k) (norm_nonneg _))
  have hs : Summable fun k ↦ ‖a k • x ^ k‖ := hx.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hle hx)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- **The value bound for a power series**: in a seminormed ring with a bounded scalar action
and `‖1‖ = 1`,
`‖∑ₖ aₖ xᵏ‖ ≤ ∑ₖ ‖aₖ‖ ‖x‖ᵏ` for `‖x‖` below the radius of convergence of the scalar series
`∑ₖ aₖ zᵏ`. -/
theorem norm_tsum_smul_pow_le {𝔸 : Type*} [SeminormedRing 𝔸] [SMulZeroClass 𝕜 𝔸]
    [IsBoundedSMul 𝕜 𝔸] [NormOneClass 𝔸]
    (a : ℕ → 𝕜) {x : 𝔸} (hx : (‖x‖₊ : ℝ≥0∞) < (ofScalars 𝕜 a).radius) :
    ‖∑' k, a k • x ^ k‖ ≤ ∑' k, ‖a k‖ * ‖x‖ ^ k :=
  norm_tsum_smul_pow_le_of_summable a
    (by simpa only [ofScalars_norm, coe_nnNorm] using (ofScalars 𝕜 a).summable_norm_mul_pow hx)

end Value

section Deriv

variable {𝕜 𝔸 : Type*} [NontriviallyNormedField 𝕜] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]

/-- The series of the derivatives of the terms `aₖ yᵏ` converges absolutely below the radius of
convergence. -/
theorem summable_norm_smul_fderiv_pow (a : ℕ → 𝕜) {x : 𝔸}
    (hx : (‖x‖₊ : ℝ≥0∞) < (ofScalars 𝕜 a).radius) :
    Summable fun k : ℕ ↦ ‖a k • fderiv 𝕜 (fun y : 𝔸 ↦ y ^ k) x‖ :=
  (summable_natCast_mul_norm_mul_pow_pred a hx).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun k ↦ norm_smul_fderiv_pow_le (a k) k x

variable [CompleteSpace 𝔸]

/-- Termwise differentiation of a power series in a Banach algebra, below the radius of
convergence. -/
theorem hasFDerivAt_tsum_smul_pow_of_lt_radius (a : ℕ → 𝕜) {x : 𝔸}
    (hx : (‖x‖₊ : ℝ≥0∞) < (ofScalars 𝕜 a).radius) :
    HasFDerivAt (fun y : 𝔸 ↦ ∑' k, a k • y ^ k)
      (∑' k, a k • fderiv 𝕜 (fun y : 𝔸 ↦ y ^ k) x) x := by
  -- The radius of the scalar series is at most that of the same series in `𝔸`.
  have hrad := (PowerSeries.radius_eq_radius_ofScalars 𝕜 (PowerSeries.mk a)).symm.trans_le
    (PowerSeries.radius_le_radius_ofScalars 𝔸 (PowerSeries.mk a))
  simp only [PowerSeries.coeff_mk] at hrad
  have hxA := hx.trans_le hrad
  have h := (ofScalars 𝔸 a).hasFDerivAt_sum hxA
  have hderiv : (ofScalars 𝔸 a).derivSeries.sum x =
      ∑' n, a (n + 1) • fderiv 𝕜 (fun y : 𝔸 ↦ y ^ (n + 1)) x :=
    tsum_congr fun n ↦ derivSeries_ofScalars_apply a x n
  rw [hderiv] at h
  have hs := (summable_norm_smul_fderiv_pow a hx).of_norm
  have hzero : a 0 • fderiv 𝕜 (fun y : 𝔸 ↦ y ^ 0) x = 0 := by
    ext v
    simp
  rw [hs.tsum_eq_zero_add, hzero, zero_add]
  exact h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ (ofScalars_sum_eq a y).symm)

/-- In a Banach algebra over a nontrivially normed field, the power series `y ↦ ∑ₖ aₖ yᵏ` is
differentiable at every `x` with `‖x‖` below the radius of convergence of the scalar series. -/
theorem differentiableAt_tsum_smul_pow (a : ℕ → 𝕜) {x : 𝔸}
    (hx : (‖x‖₊ : ℝ≥0∞) < (ofScalars 𝕜 a).radius) :
    DifferentiableAt 𝕜 (fun y : 𝔸 ↦ ∑' k, a k • y ^ k) x :=
  (hasFDerivAt_tsum_smul_pow_of_lt_radius a hx).differentiableAt

/-- **The derivative of a power series** in a Banach algebra over a nontrivially normed field:
for `‖x‖` below the radius of convergence, the derivative of `y ↦ ∑ₖ aₖ yᵏ` at `x` is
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
  rw [(hasFDerivAt_tsum_smul_pow_of_lt_radius a hx).fderiv, happ, hsv.tsum_eq_zero_add]
  simp only [_root_.smul_apply, fderiv_pow_ring_apply, range_zero, sum_empty, smul_zero, zero_add,
    add_tsub_cancel_right]

/-- **The norm of the derivative of a power series** in a Banach algebra over a nontrivially
normed field: for `‖x‖` below the radius of convergence, the derivative of `y ↦ ∑ₖ aₖ yᵏ` at `x`
has norm at most `∑ₖ (k + 1) ‖aₖ₊₁‖ ‖x‖ᵏ`. The norm need not satisfy `‖1‖ = 1`. -/
theorem norm_fderiv_tsum_smul_pow_le (a : ℕ → 𝕜) {x : 𝔸}
    (hx : (‖x‖₊ : ℝ≥0∞) < (ofScalars 𝕜 a).radius) :
    ‖fderiv 𝕜 (fun y : 𝔸 ↦ ∑' k, a k • y ^ k) x‖ ≤
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ‖a (k + 1)‖ * ‖x‖ ^ k := by
  have hs := summable_norm_smul_fderiv_pow a hx
  have hu := summable_natCast_mul_norm_mul_pow_pred a hx
  rw [coe_nnNorm] at hu
  have hle := (norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum (fun k ↦ norm_smul_fderiv_pow_le (a k) k x) hu)
  rw [(hasFDerivAt_tsum_smul_pow_of_lt_radius a hx).fderiv]
  simpa only [hu.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_add,
    add_tsub_cancel_right] using hle

/-- **The derivative of a power series** in a Banach algebra over a nontrivially normed field:
for `‖x‖` below the radius of convergence of the scalar series `∑ₖ aₖ zᵏ`, the map
`y ↦ ∑ₖ aₖ yᵏ` has a derivative `L` at `x`, with `L E = ∑ₖ aₖ₊₁ ∑_{j ≤ k} xʲ E xᵏ⁻ʲ` and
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

namespace PowerSeries

variable {R A : Type*} [CommSemiring R] [NormedRing A] [Algebra R A] [CompleteSpace A]

/-- Multiply two prescribed sums by evaluating the formal product.
Absolute convergence is only required at the given element. -/
theorem hasSum_coeff_mul_smul_pow {x : A} {p q : PowerSeries R} {u v : A}
    (hp : HasSum (fun i ↦ coeff i p • x ^ i) u)
    (hq : HasSum (fun i ↦ coeff i q • x ^ i) v)
    (hp' : Summable fun i ↦ ‖coeff i p • x ^ i‖)
    (hq' : Summable fun i ↦ ‖coeff i q • x ^ i‖) :
    HasSum (fun i ↦ coeff i (p * q) • x ^ i) (u * v) := by
  rw [hp.unique (hasSum_evalAt_of_summable_norm hp'),
    hq.unique (hasSum_evalAt_of_summable_norm hq'), ← evalAt_mul_of_summable_norm hp' hq']
  exact hasSum_evalAt_of_summable_norm (summable_norm_coeff_mul_smul_pow hp' hq')

/-- The coefficient series of a polynomial sums to its algebraic evaluation. -/
theorem hasSum_coeff_coe_smul_pow (p : Polynomial R) (x : A) :
    HasSum (fun i ↦ coeff i (p : PowerSeries R) • x ^ i) (Polynomial.aeval x p) := by
  rw [← evalAt_coe]
  exact hasSum_evalAt_of_summable_norm (summable_norm_coeff_coe_smul_pow p x)

end PowerSeries

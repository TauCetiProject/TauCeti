/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Generating functions of the matrix elements `𝔓^τ_{mn}(cosh t)` and the degree

For fixed `τ ∈ ℂ` and real `n`, `t`, the functions `𝔓^τ_{n+k,n}(cosh t)`, `k ∈ ℤ`, are the
Fourier coefficients of `θ ↦ A_t(-θ)^{τ+n} A_t(θ)^{τ-n}`, where
`A_t(θ) = cosh(t/2) + sinh(t/2) e^{iθ}` (`TauCeti.SU11.fourierCoeffOn_boostFactor_cpow_mul`). That
function is smooth and `2π`-periodic, so its Fourier series converges absolutely to it. This file
draws the consequences for the matrix elements: their generating function, the sums of a row, and
the behaviour under a change of the degree `τ`.

## Main declarations

* `TauCeti.SU11.hasSum_boostMatrixElement_fourier`: the generating function
  `Σ_k 𝔓^τ_{n+k,n}(cosh t) e^{-ikθ} = A_t(θ)^{τ+n} A_t(-θ)^{τ-n}`.
* `TauCeti.SU11.boostMatrixElement_eq_iteratedDeriv`: at the degree `-k/2`, `k ∈ ℤ`, the matrix
  elements `𝔓^{-k/2}_{k/2+j', k/2+j}(cosh t)` with `j', j ∈ ℕ` are the Taylor coefficients at `0` of
  `z ↦ (cosh(t/2) z + sinh(t/2))^j (sinh(t/2) z + cosh(t/2))^{-k-j}`.
* `TauCeti.SU11.hasSum_boostMatrixElement_row` and
  `TauCeti.SU11.hasSum_boostMatrixElement_row_alternating`: the row sums
  `Σ_k 𝔓^τ_{n+k,n}(cosh t) = e^{τt}` and `Σ_k (-1)^k 𝔓^τ_{n+k,n}(cosh t) = e^{-τt}`.
* `TauCeti.SU11.summable_boostMatrixElement_row`: each row `k ↦ 𝔓^τ_{n+k,n}(cosh t)` is summable.
* `TauCeti.SU11.hasSum_boostMatrixElement_zero_mul_exp`: in the first column,
  `Σ_k 𝔓^τ_{k0}(cosh t) e^{ikθ} = (cosh t + sinh t cos θ)^τ` for every real `θ`.
* `TauCeti.SU11.hasSum_I_zpow_mul_boostMatrixElement` and
  `TauCeti.SU11.hasSum_neg_I_zpow_mul_boostMatrixElement`: its cases `θ = ±π/2`,
  `Σ_k i^k 𝔓^τ_{k0}(cosh t) = Σ_k (-i)^k 𝔓^τ_{k0}(cosh t) = cosh^τ t`.
* `TauCeti.SU11.hasSum_boostMatrixElement_degree`: the convolution in the degree,
  `𝔓^{τ₁+τ₂}_{n₁+n₂+j, n₁+n₂} = Σ_k 𝔓^{τ₁}_{n₁+k, n₁} 𝔓^{τ₂}_{n₂+j-k, n₂}`.
* `TauCeti.SU11.boostMatrixElement_degree_shift`: the shift of the degree by `1/2`,
  `𝔓^{τ+1/2}_{m, n+1/2} = cosh(t/2) 𝔓^τ_{m-1/2, n} + sinh(t/2) 𝔓^τ_{m+1/2, n}` for
  `m ∈ n + 1/2 + ℤ`.

## Implementation notes

On the unit circle the generating function is `w ↦ (c + s w⁻¹)^{τ+n} (c + s w)^{τ-n}` with
`c = cosh(t/2)`, `s = sinh(t/2)`, which is `θ ↦ A_t(-θ)^{τ+n} A_t(θ)^{τ-n}` at `w = e^{iθ}`. Its
Fourier coefficients are summable because it is `C²` in `θ`
(`TauCeti.summable_fourierCoeffOn_circleMap_of_contDiff`), so its Fourier series converges at every
point (`TauCeti.hasSum_fourierCoeffOn_circleMap_mul_zpow`); evaluating at `w = e^{-iθ}` gives the
generating function, and the row sums are the cases `θ = 0`, `θ = π`, where `A_t(0) = e^{t/2}` and
`A_t(π) = e^{-t/2}`. The bases have positive real part, so the powers of the same base add, and the
generating function of degree `τ₁ + τ₂` is the product of those of degrees `τ₁` and `τ₂`; the
convolution is the formula for the Fourier coefficients of a product
(`MeasureTheory.MemLp.hasSum_fourierCoeff_mul`). The shift of the degree is read off from the
integral directly: raising the degree and the second index by `1/2` multiplies the integrand by
`A_t(θ) = cosh(t/2) + sinh(t/2) e^{iθ}`.

The same targets are formalized, under the same names, in lean-SFVK
(<https://github.com/bjbraams/lean-SFVK>, `SFVK/SU11/MatrixElements.lean`); the proofs here were
written independently.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.7.1 (6)–(13).
* J. Dieudonné, *Special Functions and Linear Representations of Lie Groups*, CBMS Regional
  Conference Series in Mathematics 42, AMS, 1980, §14 (171)–(172).
-/

public section

noncomputable section

open Complex MeasureTheory intervalIntegral
open scoped Real

namespace TauCeti.SU11

local instance generatingFunctionTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### The generating function on the unit circle -/

/-- The function `w ↦ (c + s w⁻¹)^{τ+n} (c + s w)^{τ-n}`, `c = cosh(t/2)`, `s = sinh(t/2)`, whose
Fourier coefficients on the unit circle are `𝔓^τ_{n+k,n}(cosh t)`. -/
private def generator (τ : ℂ) (n t : ℝ) (w : ℂ) : ℂ :=
  ((Real.cosh (t / 2) : ℂ) + Real.sinh (t / 2) * w⁻¹) ^ (τ + n) *
    ((Real.cosh (t / 2) : ℂ) + Real.sinh (t / 2) * w) ^ (τ - n)

private theorem generator_circleMap (τ : ℂ) (n t θ : ℝ) :
    generator τ n t (circleMap 0 1 θ) =
      boostFactor t (-θ) ^ (τ + n) * boostFactor t θ ^ (τ - n) := by
  simp only [generator, circleMap_zero, ofReal_one, one_mul, boostFactor_def, ofReal_neg, neg_mul,
    exp_neg]

private theorem contDiff_generator_circleMap (τ : ℂ) (n t : ℝ) :
    ContDiff ℝ 2 fun θ => generator τ n t (circleMap 0 1 θ) := by
  simpa only [generator_circleMap] using contDiff_boostFactor_cpow_mul τ n t

private theorem fourierCoeffOn_generator_circleMap (τ : ℂ) (n t : ℝ) (k : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ => generator τ n t (circleMap 0 1 θ)) k =
      boostMatrixElement τ (n + k) n t := by
  simp only [generator_circleMap, fourierCoeffOn_boostFactor_cpow_mul]

/-- **Generating function.** `Σ_k 𝔓^τ_{n+k,n}(cosh t) e^{-ikθ} = A_t(θ)^{τ+n} A_t(-θ)^{τ-n}`, the
series converging for every real `n`, `t` and `θ`. -/
theorem hasSum_boostMatrixElement_fourier (τ : ℂ) (n t θ : ℝ) :
    HasSum (fun k : ℤ => boostMatrixElement τ (n + k) n t * exp (-(((k * θ : ℝ) : ℂ) * I)))
      (boostFactor t θ ^ (τ + n) * boostFactor t (-θ) ^ (τ - n)) := by
  have hw : exp (-(θ * I)) ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I]
  have h := hasSum_fourierCoeffOn_circleMap_mul_zpow (contDiff_generator_circleMap τ n t).continuous
    (summable_fourierCoeffOn_circleMap_of_contDiff (contDiff_generator_circleMap τ n t)) hw
  simp only [fourierCoeffOn_generator_circleMap] at h
  convert h using 1
  · ext k
    rw [← exp_intCast_mul]
    push_cast
    ring_nf
  · simp only [generator, boostFactor_def, ← exp_neg, neg_neg, ofReal_neg, neg_mul]

/-! ### Taylor coefficients -/

/-- **Matrix elements as Taylor coefficients.** At the degree `-k/2`, `k ∈ ℤ`, and the second index
`k/2 + j`, `j ∈ ℕ`, the matrix elements with first index `k/2 + j'`, `j' ∈ ℕ`, are the Taylor
coefficients at `0` of the generating function
`z ↦ (cosh(t/2) z + sinh(t/2))^j (sinh(t/2) z + cosh(t/2))^{-k-j}`. -/
theorem boostMatrixElement_eq_iteratedDeriv (k : ℤ) (j' j : ℕ) (t : ℝ) :
    boostMatrixElement (-(k : ℂ) / 2) (k / 2 + j') (k / 2 + j) t =
      iteratedDeriv j' (fun z : ℂ ↦ ((Real.cosh (t / 2) : ℂ) * z + Real.sinh (t / 2)) ^ j *
        ((Real.sinh (t / 2) : ℂ) * z + Real.cosh (t / 2)) ^ (-(k + j))) 0 / j'.factorial := by
  set B : ℂ → ℂ := fun z ↦ ((Real.cosh (t / 2) : ℂ) * z + Real.sinh (t / 2)) ^ j *
    ((Real.sinh (t / 2) : ℂ) * z + Real.cosh (t / 2)) ^ (-(k + j)) with hB
  -- The second base does not vanish on the closed unit disc.
  have hne {z : ℂ} (hz : ‖z‖ ≤ 1) : (Real.sinh (t / 2) : ℂ) * z + Real.cosh (t / 2) ≠ 0 := by
    intro h
    have hn := congrArg norm (eq_neg_of_add_eq_zero_left h)
    rw [norm_neg, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.cosh_pos _)] at hn
    exact ((mul_le_of_le_one_right (abs_nonneg _) hz).trans_lt
      (Real.abs_sinh_lt_cosh _)).ne hn
  have hd : DifferentiableOn ℂ B (Metric.closedBall 0 1) :=
    DifferentiableOn.mul (by fun_prop) (DifferentiableOn.zpow (by fun_prop)
      (Or.inl fun z hz ↦ hne (mem_closedBall_zero_iff.1 hz)))
  -- The `j'`-th Fourier coefficient of `B` on the unit circle is its Taylor coefficient.
  have hTaylor := (hd.diffContOnCl_ball subset_rfl).fourierCoeffOn_circleMap_eq_of_hasSum
    (a := fun n ↦ iteratedDeriv n B 0 / n.factorial) (fun z hz ↦ by
      simpa [div_eq_inv_mul, mul_left_comm] using
        hasSum_taylorSeries_on_ball (hd.mono Metric.ball_subset_closedBall) hz) j'
  -- On the unit circle the function with coefficients `𝔓` is `w ^ (-j) * B w`.
  have hgen (θ : ℝ) : generator (-(k : ℂ) / 2) (k / 2 + j) t (circleMap 0 1 θ) =
      circleMap 0 1 θ ^ (-(j : ℤ)) * B (circleMap 0 1 θ) := by
    have hw : circleMap 0 1 θ ≠ 0 := circleMap_ne_center one_ne_zero
    have hfac : circleMap 0 1 θ ^ (-(j : ℤ)) *
        ((Real.cosh (t / 2) : ℂ) * circleMap 0 1 θ + Real.sinh (t / 2)) ^ j =
          ((Real.cosh (t / 2) : ℂ) + Real.sinh (t / 2) * (circleMap 0 1 θ)⁻¹) ^ j := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow, mul_add, mul_left_comm,
        inv_mul_cancel₀ hw, mul_one, mul_comm _ (Real.sinh (t / 2) : ℂ)]
    simp only [generator, hB]
    rw [show -(k : ℂ) / 2 + ((k / 2 + j : ℝ) : ℂ) = (j : ℕ) by push_cast; ring,
      show -(k : ℂ) / 2 - ((k / 2 + j : ℝ) : ℂ) = ((-(k + j) : ℤ) : ℂ) by push_cast; ring,
      cpow_natCast, cpow_intCast, ← mul_assoc, hfac,
      add_comm ((Real.sinh (t / 2) : ℂ) * circleMap 0 1 θ)]
  rw [← hTaylor, show ((k : ℝ) / 2 + j') = k / 2 + j + ((j' - j : ℤ) : ℝ) by push_cast; ring,
    ← fourierCoeffOn_generator_circleMap]
  have h₁ := intervalIntegral_circleMap_zpow_mul (generator (-(k : ℂ) / 2) (k / 2 + j) t) (j - j')
  have h₂ := intervalIntegral_circleMap_zpow_mul B (-j')
  rw [neg_sub] at h₁
  rw [neg_neg] at h₂
  refine mul_left_cancel₀ (by simp [Real.pi_ne_zero] : (2 * π : ℂ) ≠ 0) ?_
  rw [← h₁, ← h₂]
  refine integral_congr fun θ _ ↦ ?_
  simp only [hgen]
  rw [← mul_assoc, ← zpow_add₀ (circleMap_ne_center one_ne_zero)]
  congr 2
  ring

/-! ### Row sums -/

/-- **Row sum.** `Σ_k 𝔓^τ_{n+k,n}(cosh t) = e^{τt}`, the case `θ = 0` of the generating
function. -/
theorem hasSum_boostMatrixElement_row (τ : ℂ) (n t : ℝ) :
    HasSum (fun k : ℤ => boostMatrixElement τ (n + k) n t) (exp (τ * t)) := by
  have h := hasSum_boostMatrixElement_fourier τ n t 0
  simp only [mul_zero, ofReal_zero, zero_mul, neg_zero, exp_zero, mul_one,
    boostFactor_zero_right] at h
  rw [← cpow_add _ _ (exp_ne_zero _),
    exp_cpow (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])] at h
  convert h using 2
  ring

/-- **Summability of a row.** For fixed `τ`, `n`, `t`, the matrix elements
`k ↦ 𝔓^τ_{n+k,n}(cosh t)` form a summable family. -/
theorem summable_boostMatrixElement_row (τ : ℂ) (n t : ℝ) :
    Summable fun k : ℤ => boostMatrixElement τ (n + k) n t :=
  (hasSum_boostMatrixElement_row τ n t).summable

/-- **Alternating row sum.** `Σ_k (-1)^k 𝔓^τ_{n+k,n}(cosh t) = e^{-τt}`, the case `θ = π` of the
generating function. -/
theorem hasSum_boostMatrixElement_row_alternating (τ : ℂ) (n t : ℝ) :
    HasSum (fun k : ℤ => (-1 : ℂ) ^ k * boostMatrixElement τ (n + k) n t)
      (exp (-(τ * t))) := by
  have h := hasSum_boostMatrixElement_fourier τ n t π
  rw [← periodic_boostFactor t (-π), show -π + 2 * π = π by ring, boostFactor_pi,
    ← cpow_add _ _ (exp_ne_zero _),
    exp_cpow (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])] at h
  convert h using 1
  · ext k
    rw [mul_comm, show -(((k * π : ℝ) : ℂ) * I) = ((-k : ℤ) : ℂ) * (π * I) by push_cast; ring,
      exp_intCast_mul, exp_pi_mul_I, zpow_neg, ← inv_zpow, inv_neg, inv_one]
  · congr 1
    ring

/-- **First column.** At second index zero the generating function is a principal power of
`cosh t + sinh t cos θ`: `Σ_k 𝔓^τ_{k0}(cosh t) e^{ikθ} = (cosh t + sinh t cos θ)^τ` for every
real `θ`. -/
theorem hasSum_boostMatrixElement_zero_mul_exp (τ : ℂ) (t θ : ℝ) :
    HasSum (fun k : ℤ => boostMatrixElement τ k 0 t * exp (k * θ * I))
      (((Real.cosh t + Real.sinh t * Real.cos θ : ℝ) : ℂ) ^ τ) := by
  have h := hasSum_boostMatrixElement_fourier τ 0 t (-θ)
  simp only [zero_add, ofReal_zero, add_zero, sub_zero, neg_neg] at h
  rw [mul_comm (boostFactor t (-θ) ^ τ), boostFactor_cpow_mul_boostFactor_neg_cpow] at h
  refine h.congr_fun fun k => ?_
  push_cast
  ring_nf

/-- **First column at `θ = π/2`.** `Σ_k i^k 𝔓^τ_{k0}(cosh t) = cosh^τ t`, the case `θ = π/2` of
`hasSum_boostMatrixElement_zero_mul_exp`. -/
theorem hasSum_I_zpow_mul_boostMatrixElement (τ : ℂ) (t : ℝ) :
    HasSum (fun k : ℤ => I ^ k * boostMatrixElement τ k 0 t) (((Real.cosh t : ℝ) : ℂ) ^ τ) := by
  have h := hasSum_boostMatrixElement_zero_mul_exp τ t (π / 2)
  simp only [Real.cos_pi_div_two, mul_zero, add_zero] at h
  refine h.congr_fun fun k => ?_
  rw [mul_comm, show (k : ℂ) * ((π / 2 : ℝ) : ℂ) * I = k * (π / 2 * I) by push_cast; ring,
    exp_intCast_mul, exp_pi_div_two_mul_I]

/-- **First column at `θ = -π/2`.** `Σ_k (-i)^k 𝔓^τ_{k0}(cosh t) = cosh^τ t`, the case
`θ = -π/2` of `hasSum_boostMatrixElement_zero_mul_exp`. -/
theorem hasSum_neg_I_zpow_mul_boostMatrixElement (τ : ℂ) (t : ℝ) :
    HasSum (fun k : ℤ => (-I) ^ k * boostMatrixElement τ k 0 t) (((Real.cosh t : ℝ) : ℂ) ^ τ) := by
  have h := hasSum_boostMatrixElement_zero_mul_exp τ t (-(π / 2))
  simp only [Real.cos_neg, Real.cos_pi_div_two, mul_zero, add_zero] at h
  refine h.congr_fun fun k => ?_
  rw [mul_comm, show (k : ℂ) * ((-(π / 2) : ℝ) : ℂ) * I = k * (-π / 2 * I) by push_cast; ring,
    exp_intCast_mul, exp_neg_pi_div_two_mul_I]

/-! ### The degree -/

/-- The generating functions multiply: the bases have positive real part, so their powers add. -/
private theorem generator_mul_generator_circleMap (τ₁ τ₂ : ℂ) (n₁ n₂ t θ : ℝ) :
    generator τ₁ n₁ t (circleMap 0 1 θ) * generator τ₂ n₂ t (circleMap 0 1 θ) =
      generator (τ₁ + τ₂) (n₁ + n₂) t (circleMap 0 1 θ) := by
  simp only [generator_circleMap]
  rw [show τ₁ + τ₂ + ((n₁ + n₂ : ℝ) : ℂ) = (τ₁ + n₁) + (τ₂ + n₂) by push_cast; ring,
    show τ₁ + τ₂ - ((n₁ + n₂ : ℝ) : ℂ) = (τ₁ - n₁) + (τ₂ - n₂) by push_cast; ring,
    cpow_add (τ₁ + n₁) (τ₂ + n₂) (boostFactor_ne_zero t (-θ)),
    cpow_add (τ₁ - n₁) (τ₂ - n₂) (boostFactor_ne_zero t θ)]
  ring

/-- **Convolution in the degree.**
`𝔓^{τ₁+τ₂}_{n₁+n₂+j, n₁+n₂}(cosh t) = Σ_k 𝔓^{τ₁}_{n₁+k, n₁}(cosh t) 𝔓^{τ₂}_{n₂+j-k, n₂}(cosh t)`
for real `n₁`, `n₂`, `t` and `j ∈ ℤ`. -/
theorem hasSum_boostMatrixElement_degree (τ₁ τ₂ : ℂ) (n₁ n₂ : ℝ) (j : ℤ) (t : ℝ) :
    HasSum (fun k : ℤ => boostMatrixElement τ₁ (n₁ + k) n₁ t *
        boostMatrixElement τ₂ (n₂ + (j - k : ℤ)) n₂ t)
      (boostMatrixElement (τ₁ + τ₂) (n₁ + n₂ + j) (n₁ + n₂) t) := by
  -- The generating functions as functions on the circle `ℝ / 2πℤ`.
  set F : ℂ → ℝ → AddCircle (2 * π) → ℂ := fun τ n x => generator τ n t (AddCircle.toCircle x)
  have hcoeff (τ : ℂ) (n : ℝ) (k : ℤ) :
      AddCircle.fourierCoeff (F τ n) k = boostMatrixElement τ (n + k) n t := by
    rw [fourierCoeff_comp_toCircle, fourierCoeffOn_generator_circleMap]
  have hL2 (τ : ℂ) (n : ℝ) : MemLp (F τ n) 2 AddCircle.haarAddCircle :=
    ContinuousMap.memLp AddCircle.haarAddCircle ℂ
      ⟨F τ n, continuous_comp_toCircle (contDiff_generator_circleMap τ n t).continuous⟩
  have hmul : F τ₁ n₁ * F τ₂ n₂ = F (τ₁ + τ₂) (n₁ + n₂) := by
    ext x
    induction x using QuotientAddGroup.induction_on with | H θ => ?_
    simp only [F, Pi.mul_apply, coe_toCircle_coe_eq_circleMap, generator_mul_generator_circleMap]
  have h := (hL2 τ₁ n₁).hasSum_fourierCoeff_mul (hL2 τ₂ n₂) j
  simpa only [hmul, hcoeff] using h

/-- **Shift of the degree by `1/2`.** For real `n`, `t` and `k ∈ ℤ`,
`𝔓^{τ+1/2}_{n+1/2+k, n+1/2}(cosh t)` equals
`cosh(t/2) 𝔓^τ_{n+k,n}(cosh t) + sinh(t/2) 𝔓^τ_{n+1+k,n}(cosh t)`. -/
theorem boostMatrixElement_degree_shift (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    boostMatrixElement (τ + 1 / 2) (n + 1 / 2 + k) (n + 1 / 2) t =
      Real.cosh (t / 2) * boostMatrixElement τ (n + k) n t +
        Real.sinh (t / 2) * boostMatrixElement τ (n + 1 + k) n t := by
  have hint (m : ℝ) : IntervalIntegrable (fun θ : ℝ =>
      boostFactor t θ ^ (τ + n) * boostFactor t (-θ) ^ (τ - n) * exp (((m - n : ℝ) : ℂ) * θ * I))
      volume 0 (2 * π) :=
    (((contDiff_boostFactor_cpow t _ (k := 0)).continuous.mul
      ((contDiff_boostFactor_cpow t _ (k := 0)).continuous.comp continuous_neg)).mul
        (by fun_prop)).intervalIntegrable _ _
  -- Raising `τ` and `n` by `1/2` multiplies the integrand by
  -- `A_t(θ) = cosh(t/2) + sinh(t/2) e^{iθ}`.
  have hpt (θ : ℝ) :
      boostFactor t θ ^ (τ + 1 / 2 + ((n + 1 / 2 : ℝ) : ℂ)) *
          boostFactor t (-θ) ^ (τ + 1 / 2 - ((n + 1 / 2 : ℝ) : ℂ)) *
          exp (((n + 1 / 2 + k - (n + 1 / 2) : ℝ) : ℂ) * θ * I) =
        Real.cosh (t / 2) * (boostFactor t θ ^ (τ + n) * boostFactor t (-θ) ^ (τ - n) *
            exp (((n + k - n : ℝ) : ℂ) * θ * I)) +
          Real.sinh (t / 2) * (boostFactor t θ ^ (τ + n) * boostFactor t (-θ) ^ (τ - n) *
            exp (((n + 1 + k - n : ℝ) : ℂ) * θ * I)) := by
    rw [show τ + 1 / 2 + ((n + 1 / 2 : ℝ) : ℂ) = τ + n + 1 by push_cast; ring,
      show τ + 1 / 2 - ((n + 1 / 2 : ℝ) : ℂ) = τ - n by push_cast; ring,
      show ((n + 1 / 2 + k - (n + 1 / 2) : ℝ) : ℂ) = ((n + k - n : ℝ) : ℂ) by congr 1; ring,
      show ((n + 1 + k - n : ℝ) : ℂ) * θ * I = ((n + k - n : ℝ) : ℂ) * θ * I + θ * I by
        push_cast; ring,
      exp_add, cpow_add _ _ (boostFactor_ne_zero t θ), cpow_one]
    linear_combination (boostFactor t θ ^ (τ + n) * boostFactor t (-θ) ^ (τ - n) *
      exp (((n + k - n : ℝ) : ℂ) * θ * I)) * boostFactor_def t θ
  rw [boostMatrixElement_def, integral_congr fun θ _ => hpt θ,
    intervalIntegral.integral_add ((hint _).const_mul _) ((hint _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    boostMatrixElement_def, boostMatrixElement_def]
  ring

end TauCeti.SU11

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy

/-!
# The matrix elements `𝔓^τ_{mn}(cosh t)` of the boosts of `SU(1,1)`

For `τ ∈ ℂ` and real weights `m`, `n`, Vilenkin and Klimyk's function `𝔓^τ_{mn}(cosh t)` is the
circle integral
`(2π)⁻¹ ∫₀^{2π} A_t(θ)^{τ+n} A_t(-θ)^{τ-n} e^{i(m-n)θ} dθ`, where
`A_t(θ) = cosh(t/2) + sinh(t/2) e^{iθ}` and the powers are principal powers. Both bases have real
part at least `cosh(t/2) - |sinh(t/2)| > 0`, so the integrand is continuous and the definition
carries no junk values. It is the matrix element between weight vectors of the principal series of
`SU(1,1)` of degree `τ` on the boost of rapidity `t`, and the functions of hypergeometric type
attached to `SU(1,1)`, such as the Legendre and conical functions, appear as its special cases.

This file defines the function, as `TauCeti.SU11.boostMatrixElement τ m n t`, a function of the
rapidity `t` rather than of `cosh t`, and proves the properties read off directly from the
integral. Identities that need the difference of the weights to be an integer are stated for
`m = n + k` with `n : ℝ` and `k : ℤ`.

## Main declarations

* `TauCeti.SU11.boostFactor t θ`: the base `A_t(θ)`, with positive real part.
* `TauCeti.SU11.boostMatrixElement τ m n t`: the circle integral `𝔓^τ_{mn}(cosh t)`.
* `TauCeti.SU11.boostMatrixElement_zero`: the value `𝔓^τ_{n+k,n}(1) = δ_{k0}` at the identity.
* `TauCeti.SU11.fourierCoeffOn_boostFactor_cpow_mul`: `𝔓^τ_{n+k,n}(cosh t)` is the `k`th Fourier
  coefficient of `θ ↦ A_t(-θ)^{τ+n} A_t(θ)^{τ-n}` on `[0, 2π]`.
* `TauCeti.SU11.differentiable_boostMatrixElement_degree`: `τ ↦ 𝔓^τ_{mn}(cosh t)` is entire.
* `TauCeti.SU11.contDiff_boostMatrixElement_radius`: `t ↦ 𝔓^τ_{mn}(cosh t)` is real analytic.
* `TauCeti.SU11.boostMatrixElement_neg`: parity, `𝔓^τ_{n+k,n}` at `-t` is `(-1)^k` times its
  value at `t`.
* `TauCeti.SU11.boostMatrixElement_neg_neg`: sign reversal, `𝔓^τ_{-m,-n} = 𝔓^τ_{mn}`.
* `TauCeti.SU11.conj_boostMatrixElement`: conjugation, `conj 𝔓^τ_{mn} = 𝔓^{conj τ}_{mn}`.
* `TauCeti.SU11.boostMatrixElement_zero_zero`: Laplace's integral
  `𝔓^τ_{00}(cosh t) = π⁻¹ ∫₀^π (cosh t + sinh t cos φ)^τ dφ`.

## Implementation notes

Parity is the substitution `θ ↦ θ + π`, since `A_{-t}(θ) = A_t(θ + π)`; sign reversal and
conjugation are the substitution `θ ↦ -θ`, since `conj A_t(θ) = A_t(-θ)`; and Laplace's integral
is the definition at `m = n = 0`, where `A_t(θ) A_t(-θ) = cosh t + sinh t cos θ` and the symmetry
`θ ↦ 2π - θ` halves the range. All three substitutions use the `2π`-periodicity of the integrand,
which is where `m - n ∈ ℤ` enters. Holomorphy in the degree and real analyticity in the rapidity
both follow from the joint analyticity of the integral in the degree and in a complex rapidity
near the real axis (`TauCeti.analyticOnNhd_integral_of_dominated`); near a real rapidity the
complex bases keep a positive real part, by compactness of the circle.

The same targets are formalized, under the same names, in lean-SFVK
(<https://github.com/bjbraams/lean-SFVK>, `SFVK/SU11/MatrixElements.lean` and
`SFVK/SU11/MatrixElementSpecialFunctions.lean`); the proofs here were written independently.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.5.1–§6.5.5 and §6.5.7.
* J. Dieudonné, *Special Functions and Linear Representations of Lie Groups*, CBMS Regional
  Conference Series in Mathematics 42, AMS, 1980, §§13–14.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel / PWN, 1984, §10.2.
-/

public section

noncomputable section

open Complex MeasureTheory Set intervalIntegral
open scoped Real ComplexConjugate ContDiff

namespace TauCeti.SU11

/-! ### The base `A_t(θ)` -/

/-- The base `A_t(θ) = cosh(t/2) + sinh(t/2) e^{iθ}` of the circle integral of
`boostMatrixElement`. On the circle it is the denominator `b e^{iθ} + conj a` of the boost
`[[cosh(t/2), sinh(t/2)], [sinh(t/2), cosh(t/2)]]`. -/
def boostFactor (t θ : ℝ) : ℂ :=
  Real.cosh (t / 2) + Real.sinh (t / 2) * exp (θ * I)

/-- Unfolds `TauCeti.SU11.boostFactor`. -/
theorem boostFactor_def (t θ : ℝ) :
    boostFactor t θ = Real.cosh (t / 2) + Real.sinh (t / 2) * exp (θ * I) :=
  (rfl)

@[simp]
theorem re_boostFactor (t θ : ℝ) :
    (boostFactor t θ).re = Real.cosh (t / 2) + Real.sinh (t / 2) * Real.cos θ := by
  simp only [boostFactor_def, add_re, mul_re, ofReal_re, ofReal_im, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im]
  ring

@[simp]
theorem im_boostFactor (t θ : ℝ) : (boostFactor t θ).im = Real.sinh (t / 2) * Real.sin θ := by
  simp only [boostFactor_def, add_im, mul_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im]
  ring

/-- The base `A_t(θ)` has real part at least `cosh(t/2) - |sinh(t/2)| > 0`. -/
theorem re_boostFactor_pos (t θ : ℝ) : 0 < (boostFactor t θ).re := by
  rw [re_boostFactor]
  have h₁ : |Real.sinh (t / 2)| < Real.cosh (t / 2) := by
    rw [Real.abs_sinh, ← Real.cosh_abs (t / 2)]
    exact Real.sinh_lt_cosh _
  have h₂ : |Real.sinh (t / 2) * Real.cos θ| ≤ |Real.sinh (t / 2)| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)
  linarith [neg_abs_le (Real.sinh (t / 2) * Real.cos θ)]

theorem boostFactor_mem_slitPlane (t θ : ℝ) : boostFactor t θ ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (re_boostFactor_pos t θ))

theorem boostFactor_ne_zero (t θ : ℝ) : boostFactor t θ ≠ 0 :=
  slitPlane_ne_zero (boostFactor_mem_slitPlane t θ)

@[simp]
theorem boostFactor_zero_left (θ : ℝ) : boostFactor 0 θ = 1 := by
  simp [boostFactor_def]

@[simp]
theorem conj_boostFactor (t θ : ℝ) : conj (boostFactor t θ) = boostFactor t (-θ) := by
  simp only [boostFactor_def, map_add, map_mul, conj_ofReal, ← exp_conj, conj_I, ofReal_neg]
  ring_nf

/-- The base `A_t` is `2π`-periodic in the angle. -/
theorem periodic_boostFactor (t : ℝ) : Function.Periodic (boostFactor t) (2 * π) := fun θ => by
  simp only [boostFactor_def, ofReal_add, add_mul, exp_add, ofReal_mul, ofReal_ofNat]
  rw [exp_two_pi_mul_I, mul_one]

/-- Reversing the rapidity rotates the angle by `π`: `A_{-t}(θ) = A_t(θ + π)`. -/
theorem boostFactor_neg_left (t θ : ℝ) : boostFactor (-t) θ = boostFactor t (θ + π) := by
  simp only [boostFactor_def, neg_div, Real.cosh_neg, Real.sinh_neg, ofReal_neg, ofReal_add,
    add_mul, exp_add, exp_pi_mul_I]
  ring

/-- `A_t(θ) A_t(-θ) = |A_t(θ)|² = cosh t + sinh t cos θ`. -/
theorem boostFactor_mul_boostFactor_neg (t θ : ℝ) :
    boostFactor t θ * boostFactor t (-θ) =
      ((Real.cosh t + Real.sinh t * Real.cos θ : ℝ) : ℂ) := by
  have hc : Real.cosh t = Real.cosh (t / 2) ^ 2 + Real.sinh (t / 2) ^ 2 := by
    rw [← Real.cosh_two_mul, mul_div_cancel₀ t two_ne_zero]
  have hs : Real.sinh t = 2 * Real.sinh (t / 2) * Real.cosh (t / 2) := by
    rw [← Real.sinh_two_mul, mul_div_cancel₀ t two_ne_zero]
  apply Complex.ext
  · simp only [mul_re, re_boostFactor, im_boostFactor, ofReal_re, Real.cos_neg, Real.sin_neg,
      hc, hs]
    linear_combination Real.sinh (t / 2) ^ 2 * Real.sin_sq_add_cos_sq θ
  · simp only [mul_im, re_boostFactor, im_boostFactor, ofReal_im, Real.cos_neg, Real.sin_neg]
    ring

theorem continuous_boostFactor (t : ℝ) : Continuous (boostFactor t) := by
  unfold boostFactor
  fun_prop

/-- Conjugating a power of the base reflects the angle: `conj (A_t(θ)^s) = A_t(-θ)^{conj s}`. -/
theorem conj_boostFactor_cpow (t θ : ℝ) (s : ℂ) :
    conj (boostFactor t θ ^ s) = boostFactor t (-θ) ^ conj s := by
  rw [← conj_boostFactor, conj_cpow _ _ (slitPlane_arg_ne_pi (boostFactor_mem_slitPlane t θ)),
    conj_conj]

/-! ### The matrix elements -/

/-- Vilenkin and Klimyk's `𝔓^τ_{mn}(cosh t)` as a function of the rapidity `t`:
`(2π)⁻¹ ∫₀^{2π} A_t(θ)^{τ+n} A_t(-θ)^{τ-n} e^{i(m-n)θ} dθ` with
`A_t(θ) = cosh(t/2) + sinh(t/2) e^{iθ}` (`TauCeti.SU11.boostFactor`) and principal powers. The
bases have positive real part, so it is meaningful for every `τ ∈ ℂ` and real `m`, `n`, `t`; the
weights `m`, `n` are those of the principal series, and its matrix elements between weight
vectors, whose weights differ by an integer, are the values with `m - n ∈ ℤ`. -/
def boostMatrixElement (τ : ℂ) (m n t : ℝ) : ℂ :=
  ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
    boostFactor t θ ^ (τ + n) * boostFactor t (-θ) ^ (τ - n) * exp (((m - n : ℝ) : ℂ) * θ * I)

/-- Unfolds `TauCeti.SU11.boostMatrixElement` to its circle integral. -/
theorem boostMatrixElement_def (τ : ℂ) (m n t : ℝ) :
    boostMatrixElement τ m n t = ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
      boostFactor t θ ^ (τ + n) * boostFactor t (-θ) ^ (τ - n) *
        exp (((m - n : ℝ) : ℂ) * θ * I) :=
  (rfl)

/-- The integrand of `boostMatrixElement τ (n + k) n t`. -/
private def integrand (τ : ℂ) (n : ℝ) (k : ℤ) (t θ : ℝ) : ℂ :=
  boostFactor t θ ^ (τ + n) * boostFactor t (-θ) ^ (τ - n) * exp (k * θ * I)

private theorem boostMatrixElement_eq_integrand (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    boostMatrixElement τ (n + k) n t =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, integrand τ n k t θ := by
  simp only [boostMatrixElement_def, integrand, add_sub_cancel_left, ofReal_intCast]

private theorem periodic_integrand (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    Function.Periodic (integrand τ n k t) (2 * π) := fun θ => by
  have h : exp ((k : ℂ) * ((θ + 2 * π : ℝ) : ℂ) * I) = exp (k * θ * I) := by
    rw [show (k : ℂ) * ((θ + 2 * π : ℝ) : ℂ) * I = k * θ * I + k * (2 * π * I) by
      push_cast; ring, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  simp only [integrand, h, periodic_boostFactor t θ,
    show -(θ + 2 * π) = -θ - 2 * π by ring, (periodic_boostFactor t).sub_eq]

/-- The substitution `θ ↦ θ + π` on a period of the integrand. -/
private theorem integral_integrand_comp_add_pi (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, integrand τ n k t (θ + π) =
      ∫ θ in (0 : ℝ)..2 * π, integrand τ n k t θ := by
  rw [integral_comp_add_right, zero_add, add_comm (2 * π),
    (periodic_integrand τ n k t).intervalIntegral_add_eq π 0, zero_add]

/-- The substitution `θ ↦ -θ` on a period of the integrand. -/
private theorem integral_integrand_comp_neg (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, integrand τ n k t (-θ) =
      ∫ θ in (0 : ℝ)..2 * π, integrand τ n k t θ := by
  have h := (periodic_integrand τ n k t).intervalIntegral_add_eq (-(2 * π)) 0
  rw [neg_add_cancel, zero_add] at h
  rw [integral_comp_neg, neg_zero, h]

/-- **Value at the identity.** `𝔓^τ_{n+k,n}(1) = δ_{k0}`. -/
theorem boostMatrixElement_zero (τ : ℂ) (n : ℝ) (k : ℤ) :
    boostMatrixElement τ (n + k) n 0 = if k = 0 then 1 else 0 := by
  have hπ : ((2 * π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.two_pi_pos.ne'
  simp only [boostMatrixElement_eq_integrand, integrand, boostFactor_zero_left, one_cpow, one_mul]
  split_ifs with hk
  · simp only [hk, Int.cast_zero, zero_mul, exp_zero, intervalIntegral.integral_const, sub_zero,
      real_smul, mul_one]
    exact inv_mul_cancel₀ hπ
  · have hc : (k : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) I_ne_zero
    have h := integral_exp_mul_complex (a := 0) (b := 2 * π) hc
    simp only [show ∀ θ : ℝ, (k : ℂ) * I * θ = k * θ * I from fun θ => by ring] at h
    rw [h, show (k : ℂ) * ((2 * π : ℝ) : ℂ) * I = k * (2 * π * I) by push_cast; ring,
      exp_int_mul_two_pi_mul_I]
    simp

/-- `𝔓^τ_{n+k,n}(cosh t)` is the `k`th Fourier coefficient on `[0, 2π]` of
`θ ↦ A_t(-θ)^{τ+n} A_t(θ)^{τ-n}`, so the matrix elements with fixed `τ`, `n`, `t` determine
this function. -/
theorem fourierCoeffOn_boostFactor_cpow_mul (τ : ℂ) (n t : ℝ) (k : ℤ) :
    fourierCoeffOn Real.two_pi_pos
        (fun θ => boostFactor t (-θ) ^ (τ + n) * boostFactor t θ ^ (τ - n)) k =
      boostMatrixElement τ (n + k) n t := by
  rw [fourierCoeffOn_eq_integral, boostMatrixElement_eq_integrand,
    ← integral_integrand_comp_neg τ n k t, sub_zero, real_smul, one_div,
    ofReal_inv]
  congr 1
  refine integral_congr fun θ _ => ?_
  simp only [integrand, neg_neg, fourier_coe_apply, smul_eq_mul, Int.cast_neg,
    ofReal_neg]
  rw [show 2 * π * I * -(k : ℂ) * θ / ((2 * π : ℝ) : ℂ) = k * -θ * I by
    push_cast; field_simp]
  ring

/-- **Parity.** The value of `𝔓^τ_{n+k,n}` at `-t` is `(-1)^k` times its value at `t`. -/
theorem boostMatrixElement_neg (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    boostMatrixElement τ (n + k) n (-t) = (-1 : ℂ) ^ k * boostMatrixElement τ (n + k) n t := by
  have h : ∀ θ, integrand τ n k (-t) θ = (-1 : ℂ) ^ k * integrand τ n k t (θ + π) := fun θ => by
    have hneg : boostFactor (-t) (-θ) = boostFactor t (-(θ + π)) := by
      rw [boostFactor_neg_left, show -θ + π = -(θ + π) + 2 * π by ring, periodic_boostFactor]
    have hexp : exp ((k : ℂ) * θ * I) = (-1 : ℂ) ^ k * exp (k * ((θ + π : ℝ) : ℂ) * I) := by
      rw [show (k : ℂ) * ((θ + π : ℝ) : ℂ) * I = k * θ * I + k * (π * I) by push_cast; ring,
        exp_add, exp_intCast_mul k (π * I), exp_pi_mul_I, mul_left_comm, ← mul_zpow]
      norm_num
    simp only [integrand, boostFactor_neg_left t θ, hneg, hexp]
    ring
  simp only [boostMatrixElement_eq_integrand, h, intervalIntegral.integral_const_mul,
    integral_integrand_comp_add_pi τ n k t]
  ring

/-- **Sign reversal.** `𝔓^τ_{-m,-n} = 𝔓^τ_{mn}` for `m = n + k`, `k ∈ ℤ`. -/
theorem boostMatrixElement_neg_neg (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    boostMatrixElement τ (-(n + k)) (-n) t = boostMatrixElement τ (n + k) n t := by
  have h : -(n + k) = -n + (-k : ℤ) := by push_cast; ring
  rw [h, boostMatrixElement_eq_integrand, boostMatrixElement_eq_integrand,
    ← integral_integrand_comp_neg τ n k t]
  congr 1
  refine integral_congr fun θ _ => ?_
  simp only [integrand, neg_neg, ofReal_neg, Int.cast_neg]
  rw [show τ + -(n : ℂ) = τ - n by ring, show τ - -(n : ℂ) = τ + n by ring]
  ring_nf

/-- **Conjugation.** `conj 𝔓^τ_{mn} = 𝔓^{conj τ}_{mn}` for `m = n + k`, `k ∈ ℤ`. -/
theorem conj_boostMatrixElement (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    conj (boostMatrixElement τ (n + k) n t) = boostMatrixElement (conj τ) (n + k) n t := by
  rw [boostMatrixElement_eq_integrand, boostMatrixElement_eq_integrand, map_mul, map_inv₀,
    conj_ofReal, ← intervalIntegral_conj,
    ← integral_integrand_comp_neg (conj τ) n k t]
  congr 1
  refine integral_congr fun θ _ => ?_
  simp only [integrand, map_mul, conj_boostFactor_cpow, map_add, map_sub, conj_ofReal, neg_neg,
    ← exp_conj, map_intCast, conj_I, ofReal_neg]
  ring_nf

/-- **Laplace's integral.** `𝔓^τ_{00}(cosh t) = π⁻¹ ∫₀^π (cosh t + sinh t cos φ)^τ dφ`, the
classical integral representation of the Legendre function `P_τ(cosh t)`. -/
theorem boostMatrixElement_zero_zero (τ : ℂ) (t : ℝ) :
    boostMatrixElement τ 0 0 t =
      ((π : ℝ) : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..π,
        ((Real.cosh t + Real.sinh t * Real.cos φ : ℝ) : ℂ) ^ τ := by
  set g : ℝ → ℂ := fun φ => ((Real.cosh t + Real.sinh t * Real.cos φ : ℝ) : ℂ) ^ τ with hg_def
  -- The two conjugate factors combine into a power of `|A_t(φ)|² = cosh t + sinh t cos φ`.
  have hprod : ∀ φ, boostFactor t φ ^ τ * boostFactor t (-φ) ^ τ = g φ := fun φ => by
    have harg : (boostFactor t φ).arg + (boostFactor t (-φ)).arg ∈ Ioc (-π) π := by
      rw [← conj_boostFactor, arg_conj]
      simp only [slitPlane_arg_ne_pi (boostFactor_mem_slitPlane t φ), ↓reduceIte, add_neg_cancel]
      exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
    rw [← mul_cpow harg, boostFactor_mul_boostFactor_neg]
  have hg : Continuous g := by
    have : g = fun φ => boostFactor t φ ^ τ * boostFactor t (-φ) ^ τ :=
      funext fun φ => (hprod φ).symm
    rw [this]
    exact ((continuous_boostFactor t).cpow continuous_const
      (boostFactor_mem_slitPlane t)).mul (((continuous_boostFactor t).comp continuous_neg).cpow
        continuous_const fun φ => boostFactor_mem_slitPlane t (-φ))
  -- The symmetry `φ ↦ 2π - φ` carries `∫_π^{2π}` onto `∫_0^π`.
  have hhalf : ∫ φ in π..2 * π, g φ = ∫ φ in (0 : ℝ)..π, g φ := by
    have h := intervalIntegral.integral_comp_sub_left g (a := 0) (b := π) (2 * π)
    simp only [hg_def, Real.cos_two_pi_sub] at h
    rw [show 2 * π - π = π by ring, sub_zero] at h
    exact h.symm
  simp only [boostMatrixElement_def, ofReal_zero, add_zero, sub_zero, sub_self, zero_mul, exp_zero,
    mul_one, hprod]
  rw [← integral_add_adjacent_intervals (b := π) (hg.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _), hhalf]
  push_cast
  ring

/-! ### Holomorphy in the degree and analyticity in the rapidity -/

/-- The base `A_z(θ) = cosh(z/2) + sinh(z/2) e^{iθ}` at a complex rapidity `z`. -/
private def cbase (z : ℂ) (θ : ℝ) : ℂ :=
  cosh (z / 2) + sinh (z / 2) * exp (θ * I)

private theorem cbase_ofReal (t θ : ℝ) : cbase t θ = boostFactor t θ := by
  simp only [cbase, boostFactor_def, ofReal_cosh, ofReal_sinh, ofReal_div, ofReal_ofNat]

private theorem continuous_cbase : Continuous fun p : ℂ × ℝ => cbase p.1 p.2 := by
  unfold cbase
  fun_prop

/-- Complex rapidities near which the bases `A_z(θ)`, `|θ| ≤ 2π`, keep a positive real part. -/
private def goodSet : Set ℂ :=
  interior {z | ∀ θ ∈ Icc (-(2 * π)) (2 * π), 0 < (cbase z θ).re}

private theorem ofReal_mem_goodSet (t : ℝ) : (t : ℂ) ∈ goodSet := by
  rw [goodSet, mem_interior_iff_mem_nhds]
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ => ?_
  have h : 0 < (cbase t θ).re := by
    rw [cbase_ofReal]
    exact re_boostFactor_pos t θ
  exact (continuous_re.comp continuous_cbase).continuousAt.eventually (lt_mem_nhds h)

private theorem cbase_mem_slitPlane {z : ℂ} (hz : z ∈ goodSet) {θ : ℝ}
    (hθ : θ ∈ Icc (-(2 * π)) (2 * π)) : cbase z θ ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (interior_subset hz θ hθ))

private theorem mem_Icc_of_mem_Icc_zero {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) :
    θ ∈ Icc (-(2 * π)) (2 * π) ∧ -θ ∈ Icc (-(2 * π)) (2 * π) := by
  obtain ⟨h₀, h₁⟩ := hθ
  have := Real.two_pi_pos
  exact ⟨⟨by linarith, h₁⟩, ⟨by linarith, by linarith⟩⟩

/-- The integrand of `boostMatrixElement` at a complex degree and a complex rapidity. -/
private def cintegrand (m n : ℝ) (p : ℂ × ℂ) (θ : ℝ) : ℂ :=
  cbase p.2 θ ^ (p.1 + n) * cbase p.2 (-θ) ^ (p.1 - n) * exp (((m - n : ℝ) : ℂ) * θ * I)

private theorem continuousAt_cintegrand (m n : ℝ) {p : ℂ × ℂ} (hp : p.2 ∈ goodSet) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (2 * π)) :
    ContinuousAt (fun q : (ℂ × ℂ) × ℝ => cintegrand m n q.1 q.2) (p, θ) := by
  obtain ⟨h₁, h₂⟩ := mem_Icc_of_mem_Icc_zero hθ
  have hb : Continuous fun q : (ℂ × ℂ) × ℝ => cbase q.1.2 q.2 :=
    continuous_cbase.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hb' : Continuous fun q : (ℂ × ℂ) × ℝ => cbase q.1.2 (-q.2) :=
    continuous_cbase.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd.neg)
  unfold cintegrand
  refine ((hb.continuousAt.cpow (by fun_prop) (cbase_mem_slitPlane hp h₁)).mul
    (hb'.continuousAt.cpow (by fun_prop) (cbase_mem_slitPlane hp h₂))).mul (by fun_prop)

private theorem differentiableAt_cintegrand (m n : ℝ) {p : ℂ × ℂ} (hp : p.2 ∈ goodSet) {θ : ℝ}
    (hθ : θ ∈ Icc 0 (2 * π)) : DifferentiableAt ℂ (fun q => cintegrand m n q θ) p := by
  obtain ⟨h₁, h₂⟩ := mem_Icc_of_mem_Icc_zero hθ
  have hb : ∀ φ : ℝ, DifferentiableAt ℂ (fun q : ℂ × ℂ => cbase q.2 φ) p := fun φ => by
    unfold cbase
    fun_prop
  unfold cintegrand
  exact (((hb θ).cpow (by fun_prop) (cbase_mem_slitPlane hp h₁)).mul
    ((hb (-θ)).cpow (by fun_prop) (cbase_mem_slitPlane hp h₂))).mul (differentiableAt_const _)

/-- The circle integral is jointly analytic in the degree and in a complex rapidity near the
real axis. -/
private theorem analyticOnNhd_integral_cintegrand (m n : ℝ) :
    AnalyticOnNhd ℂ (fun p => ∫ θ in Ioc 0 (2 * π), cintegrand m n p θ) (univ ×ˢ goodSet) := by
  have hopen : IsOpen (univ ×ˢ goodSet : Set (ℂ × ℂ)) := isOpen_univ.prod isOpen_interior
  refine analyticOnNhd_integral_of_dominated hopen (fun p hp => ?_) (fun p hp => ?_) ?_
  · refine ContinuousOn.aestronglyMeasurable (fun θ hθ => ?_) measurableSet_Ioc
    exact ((continuousAt_cintegrand m n hp.2 (Ioc_subset_Icc_self hθ)).comp
      (Continuous.prodMk_right p).continuousAt).continuousWithinAt
  · obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.mp hopen p hp
    have hsub : Metric.closedBall p (r / 2) ⊆ univ ×ˢ goodSet :=
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrs
    obtain ⟨C, hC⟩ := ((isCompact_closedBall p (r / 2)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π))).exists_bound_of_continuousOn
      (f := fun q : (ℂ × ℂ) × ℝ => cintegrand m n q.1 q.2) fun q hq =>
        (continuousAt_cintegrand m n (hsub hq.1).2 hq.2).continuousWithinAt
    refine ⟨Metric.closedBall p (r / 2), Metric.closedBall_mem_nhds p (half_pos hr), fun _ => C,
      integrable_const C, ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ q hq => ?_⟩
    exact hC (q, θ) ⟨hq, Ioc_subset_Icc_self hθ⟩
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ q hq =>
      (differentiableAt_cintegrand m n hq.2 (Ioc_subset_Icc_self hθ)).differentiableWithinAt

private theorem boostMatrixElement_eq_integral_cintegrand (τ : ℂ) (m n t : ℝ) :
    boostMatrixElement τ m n t =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in Ioc 0 (2 * π), cintegrand m n (τ, t) θ := by
  rw [boostMatrixElement_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp only [cintegrand, cbase_ofReal]

/-- **Holomorphy in the degree.** `τ ↦ 𝔓^τ_{mn}(cosh t)` is entire. -/
theorem differentiable_boostMatrixElement_degree (m n t : ℝ) :
    Differentiable ℂ fun τ => boostMatrixElement τ m n t := by
  intro τ
  have h := analyticOnNhd_integral_cintegrand m n (τ, t) ⟨mem_univ _, ofReal_mem_goodSet t⟩
  have hf : AnalyticAt ℂ (fun σ : ℂ => (σ, (t : ℂ))) τ := analyticAt_id.prod analyticAt_const
  have h' : AnalyticAt ℂ (fun σ : ℂ => ∫ θ in Ioc 0 (2 * π), cintegrand m n (σ, t) θ) τ :=
    AnalyticAt.comp (f := fun σ : ℂ => (σ, (t : ℂ))) h hf
  simp only [boostMatrixElement_eq_integral_cintegrand]
  exact h'.differentiableAt.const_mul _

/-- **Real analyticity in the rapidity.** `t ↦ 𝔓^τ_{mn}(cosh t)` is real analytic on `ℝ`. -/
theorem contDiff_boostMatrixElement_radius (τ : ℂ) (m n : ℝ) :
    ContDiff ℝ ω fun t => boostMatrixElement τ m n t := by
  refine contDiff_omega_iff_analyticOnNhd.mpr fun t _ => ?_
  have h := analyticOnNhd_integral_cintegrand m n (τ, t) ⟨mem_univ _, ofReal_mem_goodSet t⟩
  have hf : AnalyticAt ℂ (fun z : ℂ => (τ, z)) t := analyticAt_const.prod analyticAt_id
  have h' : AnalyticAt ℂ (fun z : ℂ => ∫ θ in Ioc 0 (2 * π), cintegrand m n (τ, z) θ) t :=
    AnalyticAt.comp (f := fun z : ℂ => (τ, z)) h hf
  have hr : AnalyticAt ℝ (fun s : ℝ => (s : ℂ)) t := (ofRealCLM : ℝ →L[ℝ] ℂ).analyticAt t
  simp only [boostMatrixElement_eq_integral_cintegrand]
  exact analyticAt_const.mul ((h'.restrictScalars (𝕜 := ℝ)).comp hr)

end TauCeti.SU11

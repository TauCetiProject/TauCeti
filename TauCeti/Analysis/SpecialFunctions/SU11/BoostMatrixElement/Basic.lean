/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.Binomial
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.FourierCharacter.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric.FourierCoefficients
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic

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
* `TauCeti.SU11.boostMatrixElement_im_eq_zero_of_degree_im_eq_zero`: for weights differing by
  an integer, a real degree gives a boost matrix element with zero imaginary part.
* `TauCeti.SU11.boostMatrixElement_zero_zero`: Laplace's integral
  `𝔓^τ_{00}(cosh t) = π⁻¹ ∫₀^π (cosh t + sinh t cos φ)^τ dφ`.
* `TauCeti.SU11.boostMatrixElement_add_natCast_eq_ordinaryHypergeometric`: for natural `k`,
  `𝔓^τ_{n+k,n}(cosh t) = cosh(t/2)^{2τ} Ring.multichoose (-τ+n) k (-tanh(t/2))^k
     ₂F₁(-τ+n+k, -τ-n; k+1; tanh(t/2)^2)`.

## Implementation notes

Parity is the substitution `θ ↦ θ + π`, since `A_{-t}(θ) = A_t(θ + π)`; sign reversal and
conjugation are the substitution `θ ↦ -θ`, since `conj A_t(θ) = A_t(-θ)`; and Laplace's integral
is the definition at `m = n = 0`, where `A_t(θ) A_t(-θ) = cosh t + sinh t cos θ` and the symmetry
`θ ↦ 2π - θ` halves the range. All three substitutions use the `2π`-periodicity of the integrand,
which is where `m - n ∈ ℤ` enters. Holomorphy in the degree and real analyticity in the rapidity
both follow from the joint analyticity of the integral in the degree and in a complex rapidity
at a real rapidity (`TauCeti.analyticAt_integral_smul`): written as a function of `w = e^{iθ}` on
the compact unit circle, the integrand is jointly analytic there, because at a real rapidity both
bases are values of `boostFactor` and so lie in the slit plane.
For the `₂F₁` formula, factor out the hyperbolic cosine and use the binomial expansion
and Fourier convolution on the remaining product.

The same targets are formalized, under the same names, in lean-SFVK
(<https://github.com/bjbraams/lean-SFVK>, `SFVK/SU11/MatrixElements.lean` and
`SFVK/SU11/MatrixElementSpecialFunctions.lean`); the proofs of those results were written
independently. The derivatives `TauCeti.SU11.hasDerivAt_boostFactor_left` and
`TauCeti.SU11.hasDerivAt_boostFactor_right` of the boost base and the index-shift identities
`TauCeti.SU11.boostIntegrand_lower` and `TauCeti.SU11.boostIntegrand_raise` of the integrand are
adapted from lean-SFVK (<https://github.com/bjbraams/lean-SFVK>,
`SFVK/SU11/MatrixElementRecurrences.lean`), following Vilenkin and Klimyk §6.7.2.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.5.1–§6.5.5, §6.5.7 and §6.7.2.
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

/-- `A_t(0) = cosh(t/2) + sinh(t/2) = e^{t/2}`. -/
@[simp]
theorem boostFactor_zero_right (t : ℝ) : boostFactor t 0 = exp (t / 2) := by
  simp [boostFactor_def, ← Complex.cosh_add_sinh]

/-- `A_t(π) = cosh(t/2) - sinh(t/2) = e^{-t/2}`. -/
@[simp]
theorem boostFactor_pi (t : ℝ) : boostFactor t π = exp (-(t / 2)) := by
  simp [boostFactor_def, ← Complex.cosh_sub_sinh, sub_eq_add_neg]

@[simp]
theorem conj_boostFactor (t θ : ℝ) : conj (boostFactor t θ) = boostFactor t (-θ) := by
  simp only [boostFactor_def, map_add, map_mul, conj_ofReal, ← exp_conj, conj_I, ofReal_neg,
    mul_neg, neg_mul]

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

/-- The base `A_t(θ)` is smooth in `θ`. -/
theorem contDiff_boostFactor (t : ℝ) {k : WithTop ℕ∞} : ContDiff ℝ k (boostFactor t) := by
  simp only [funext (boostFactor_def t)]
  exact contDiff_const.add (contDiff_const.mul
    (contDiff_exp.comp (ofRealCLM.contDiff.mul contDiff_const)))

/-- A complex power of the base `A_t(θ)` is smooth in `θ`, since the base lies in the slit plane. -/
theorem contDiff_boostFactor_cpow (t : ℝ) (s : ℂ) {k : WithTop ℕ∞} :
    ContDiff ℝ k fun θ => boostFactor t θ ^ s :=
  contDiff_iff_contDiffAt.2 fun θ =>
    ((analyticAt_id.cpow analyticAt_const
      (boostFactor_mem_slitPlane t θ)).contDiffAt.restrict_scalars ℝ).comp θ
        (contDiff_boostFactor t).contDiffAt

/-- The function `θ ↦ A_t(-θ)^{τ+n} A_t(θ)^{τ-n}`, whose Fourier coefficients are the matrix
elements `𝔓^τ_{n+k,n}(cosh t)`, is smooth in `θ`. -/
theorem contDiff_boostFactor_cpow_mul (τ : ℂ) (n t : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k fun θ => boostFactor t (-θ) ^ (τ + n) * boostFactor t θ ^ (τ - n) :=
  ((contDiff_boostFactor_cpow t _).comp contDiff_neg).mul (contDiff_boostFactor_cpow t _)

/-- The derivative of the boost base in the rapidity. -/
theorem hasDerivAt_boostFactor_left (t θ : ℝ) :
    HasDerivAt (fun s => boostFactor s θ) (exp (θ * I) * boostFactor t (-θ) / 2) t := by
  have hc := ((Real.hasDerivAt_cosh (t / 2)).comp t
    ((hasDerivAt_id t).div_const 2)).ofReal_comp
  have hs := ((Real.hasDerivAt_sinh (t / 2)).comp t
    ((hasDerivAt_id t).div_const 2)).ofReal_comp
  convert hc.add (hs.mul_const (exp (θ * I))) using 1
  · ext s
    simp only [boostFactor_def, Pi.add_apply, Function.comp_def, id_eq]
  · simp only [boostFactor_def, ofReal_neg, neg_mul, exp_neg]
    push_cast
    field_simp
    ring

/-- The derivative of the boost base in the angle. -/
theorem hasDerivAt_boostFactor_right (t θ : ℝ) :
    HasDerivAt (boostFactor t) (I * Real.sinh (t / 2) * exp (θ * I)) θ := by
  have he := ((Complex.hasDerivAt_exp _).comp _
    ((hasDerivAt_id (θ : ℂ)).mul_const I)).comp_ofReal
  convert (he.const_mul (Real.sinh (t / 2) : ℂ)).const_add
    (Real.cosh (t / 2) : ℂ) using 1
  · ext φ
    simp only [boostFactor_def, Function.comp_def, id_eq]
  · simp only [id_eq]
    ring

/-- Conjugating a power of the base reflects the angle: `conj (A_t(θ)^s) = A_t(-θ)^{conj s}`. -/
theorem conj_boostFactor_cpow (t θ : ℝ) (s : ℂ) :
    conj (boostFactor t θ ^ s) = boostFactor t (-θ) ^ conj s := by
  rw [← conj_boostFactor, conj_cpow _ _ (slitPlane_arg_ne_pi (boostFactor_mem_slitPlane t θ)),
    conj_conj]

/-- The two conjugate powers combine into a power of `|A_t(θ)|²`:
`A_t(θ)^s A_t(-θ)^s = (cosh t + sinh t cos θ)^s`. -/
theorem boostFactor_cpow_mul_boostFactor_neg_cpow (t θ : ℝ) (s : ℂ) :
    boostFactor t θ ^ s * boostFactor t (-θ) ^ s =
      ((Real.cosh t + Real.sinh t * Real.cos θ : ℝ) : ℂ) ^ s := by
  -- The arguments of the conjugate bases cancel, so the principal powers multiply.
  have harg : (boostFactor t θ).arg + (boostFactor t (-θ)).arg ∈ Ioc (-π) π := by
    rw [← conj_boostFactor, arg_conj]
    simp only [slitPlane_arg_ne_pi (boostFactor_mem_slitPlane t θ), ↓reduceIte, add_neg_cancel]
    exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
  rw [← mul_cpow harg, boostFactor_mul_boostFactor_neg]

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
def boostIntegrand (τ : ℂ) (n : ℝ) (k : ℤ) (t θ : ℝ) : ℂ :=
  boostFactor t θ ^ (τ + n) * boostFactor t (-θ) ^ (τ - n) * exp (k * θ * I)

/-- Unfolds the integrand at an integer weight shift to its two powers and character. -/
theorem boostIntegrand_def (τ : ℂ) (n : ℝ) (k : ℤ) (t θ : ℝ) :
    boostIntegrand τ n k t θ =
      boostFactor t θ ^ (τ + n) * boostFactor t (-θ) ^ (τ - n) * exp (k * θ * I) :=
  (rfl)

/-- Joint continuity of the Fourier integrand in the boost and angle. -/
theorem continuous_boostIntegrand (τ : ℂ) (n : ℝ) (k : ℤ) :
    Continuous (fun p : ℝ × ℝ => boostIntegrand τ n k p.1 p.2) := by
  have hp : Continuous (fun p : ℝ × ℝ => boostFactor p.1 p.2) := by
    simp only [boostFactor_def]
    fun_prop
  have hm := hp.comp (continuous_fst.prodMk continuous_snd.neg)
  simp only [boostIntegrand_def]
  exact ((hp.cpow continuous_const fun p => boostFactor_mem_slitPlane p.1 p.2).mul
    (hm.cpow continuous_const fun p => boostFactor_mem_slitPlane p.1 (-p.2))).mul
      (by fun_prop)

/-- Continuity of the angular integrand for a fixed boost. -/
theorem continuous_boostIntegrand_angle (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    Continuous (boostIntegrand τ n k t) :=
  (continuous_boostIntegrand τ n k).comp (f := fun θ : ℝ => (t, θ))
    (continuous_const.prodMk continuous_id)

/-- The multiplicative change from lowering the second index by one. -/
theorem boostIntegrand_lower (τ : ℂ) (n : ℝ) (k : ℤ) (t θ : ℝ) :
    boostIntegrand τ (n - 1) (k + 1) t θ =
      boostIntegrand τ n k t θ * (exp (θ * I) * boostFactor t (-θ) / boostFactor t θ) := by
  -- Power addition and subtraction require the integer shift outside the cast sum.
  rw [boostIntegrand_def, boostIntegrand_def, ofReal_sub, ofReal_one,
    ← show τ + (n : ℂ) - 1 = τ + ((n : ℂ) - 1) by ring,
    show τ - ((n : ℂ) - 1) = τ - n + 1 by ring]
  rw [cpow_sub _ _ (boostFactor_ne_zero t θ), cpow_add _ _ (boostFactor_ne_zero t (-θ)), cpow_one,
    cpow_one]
  simp only [Int.cast_add, Int.cast_one, add_mul, one_mul, exp_add]
  ring

/-- The multiplicative change from raising the second index by one. -/
theorem boostIntegrand_raise (τ : ℂ) (n : ℝ) (k : ℤ) (t θ : ℝ) :
    boostIntegrand τ (n + 1) (k - 1) t θ =
      boostIntegrand τ n k t θ * (exp (-(θ * I)) * boostFactor t θ / boostFactor t (-θ)) := by
  -- Power addition and subtraction require the integer shift outside the cast sum.
  rw [boostIntegrand_def, boostIntegrand_def, ofReal_add, ofReal_one,
    ← show τ + (n : ℂ) + 1 = τ + ((n : ℂ) + 1) by ring,
    ← show τ - (n : ℂ) - 1 = τ - ((n : ℂ) + 1) by ring]
  rw [cpow_add _ _ (boostFactor_ne_zero t θ), cpow_sub _ _ (boostFactor_ne_zero t (-θ)), cpow_one,
    cpow_one]
  simp only [Int.cast_sub, Int.cast_one, sub_mul, one_mul, exp_sub, exp_neg]
  ring

/-- Expresses the matrix element at an integer weight shift using its integrand. -/
theorem boostMatrixElement_eq_boostIntegrand (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    boostMatrixElement τ (n + k) n t =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, boostIntegrand τ n k t θ := by
  simp only [boostMatrixElement_def, boostIntegrand, add_sub_cancel_left, ofReal_intCast]

/-- The integrand at an integer weight shift is periodic in the angle. -/
theorem periodic_boostIntegrand (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    Function.Periodic (boostIntegrand τ n k t) (2 * π) := fun θ => by
  have h : exp ((k : ℂ) * ((θ + 2 * π : ℝ) : ℂ) * I) = exp (k * θ * I) := by
    rw [show (k : ℂ) * ((θ + 2 * π : ℝ) : ℂ) * I = k * θ * I + k * (2 * π * I) by
      push_cast; ring, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  simp only [boostIntegrand, h, periodic_boostFactor t θ,
    show -(θ + 2 * π) = -θ - 2 * π by ring, (periodic_boostFactor t).sub_eq]

/-- The substitution `θ ↦ θ + π` on a period of the integrand. -/
private theorem integral_boostIntegrand_comp_add_pi (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, boostIntegrand τ n k t (θ + π) =
      ∫ θ in (0 : ℝ)..2 * π, boostIntegrand τ n k t θ := by
  rw [integral_comp_add_right, zero_add, add_comm (2 * π),
    (periodic_boostIntegrand τ n k t).intervalIntegral_add_eq π 0, zero_add]

/-- **Value at the identity.** `𝔓^τ_{n+k,n}(1) = δ_{k0}`. -/
theorem boostMatrixElement_zero (τ : ℂ) (n : ℝ) (k : ℤ) :
    boostMatrixElement τ (n + k) n 0 = if k = 0 then 1 else 0 := by
  have h := (periodic_boostIntegrand τ n k 0).intervalIntegral_add_eq 0 (-π)
  rw [zero_add, show -π + 2 * π = π by ring] at h
  rw [boostMatrixElement_eq_boostIntegrand, h]
  simp only [boostIntegrand, boostFactor_zero_left, one_cpow, one_mul,
    integral_cexp_intCast_mul_mul_I]
  split_ifs
  · push_cast
    field_simp
  · simp

/-- `𝔓^τ_{n+k,n}(cosh t)` is the `k`th Fourier coefficient on `[0, 2π]` of
`θ ↦ A_t(-θ)^{τ+n} A_t(θ)^{τ-n}`, so the matrix elements with fixed `τ`, `n`, `t` determine
this function. -/
theorem fourierCoeffOn_boostFactor_cpow_mul (τ : ℂ) (n t : ℝ) (k : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos
        (fun θ => boostFactor t (-θ) ^ (τ + n) * boostFactor t θ ^ (τ - n)) k =
      boostMatrixElement τ (n + k) n t := by
  rw [AddCircle.fourierCoeffOn_eq_integral, boostMatrixElement_eq_boostIntegrand,
    ← (periodic_boostIntegrand τ n k t).intervalIntegral_comp_neg, sub_zero, real_smul, one_div,
    ofReal_inv]
  congr 1
  refine integral_congr fun θ _ => ?_
  simp only [boostIntegrand, neg_neg, AddCircle.fourier_coe_apply, smul_eq_mul, Int.cast_neg,
    ofReal_neg]
  rw [show 2 * π * I * -(k : ℂ) * θ / ((2 * π : ℝ) : ℂ) = k * -θ * I by
    push_cast; field_simp]
  ring

/-- **Parity.** The value of `𝔓^τ_{n+k,n}` at `-t` is `(-1)^k` times its value at `t`. -/
theorem boostMatrixElement_neg (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    boostMatrixElement τ (n + k) n (-t) = (-1 : ℂ) ^ k * boostMatrixElement τ (n + k) n t := by
  have h : ∀ θ, boostIntegrand τ n k (-t) θ =
      (-1 : ℂ) ^ k * boostIntegrand τ n k t (θ + π) := fun θ => by
    have hneg : boostFactor (-t) (-θ) = boostFactor t (-(θ + π)) := by
      rw [boostFactor_neg_left, show -θ + π = -(θ + π) + 2 * π by ring, periodic_boostFactor]
    have hexp : exp ((k : ℂ) * θ * I) = (-1 : ℂ) ^ k * exp (k * ((θ + π : ℝ) : ℂ) * I) := by
      rw [show (k : ℂ) * ((θ + π : ℝ) : ℂ) * I = k * θ * I + k * (π * I) by push_cast; ring,
        exp_add, exp_intCast_mul k (π * I), exp_pi_mul_I, mul_left_comm, ← mul_zpow]
      norm_num
    simp only [boostIntegrand, boostFactor_neg_left t θ, hneg, hexp]
    ring
  simp only [boostMatrixElement_eq_boostIntegrand, h, intervalIntegral.integral_const_mul,
    integral_boostIntegrand_comp_add_pi τ n k t]
  ring

/-- **Sign reversal.** `𝔓^τ_{-m,-n} = 𝔓^τ_{mn}` for `m = n + k`, `k ∈ ℤ`. -/
theorem boostMatrixElement_neg_neg (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    boostMatrixElement τ (-(n + k)) (-n) t = boostMatrixElement τ (n + k) n t := by
  have h : -(n + k) = -n + (-k : ℤ) := by push_cast; ring
  rw [h, boostMatrixElement_eq_boostIntegrand, boostMatrixElement_eq_boostIntegrand,
    ← (periodic_boostIntegrand τ n k t).intervalIntegral_comp_neg]
  congr 1
  refine integral_congr fun θ _ => ?_
  simp only [boostIntegrand, neg_neg, ofReal_neg, Int.cast_neg]
  rw [show τ + -(n : ℂ) = τ - n by ring, show τ - -(n : ℂ) = τ + n by ring,
    show -(k : ℂ) * θ * I = k * -θ * I by ring]
  ring

/-- **Conjugation.** `conj 𝔓^τ_{mn} = 𝔓^{conj τ}_{mn}` for `m = n + k`, `k ∈ ℤ`. -/
theorem conj_boostMatrixElement (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    conj (boostMatrixElement τ (n + k) n t) = boostMatrixElement (conj τ) (n + k) n t := by
  rw [boostMatrixElement_eq_boostIntegrand, boostMatrixElement_eq_boostIntegrand, map_mul, map_inv₀,
    conj_ofReal, ← intervalIntegral_conj,
    ← (periodic_boostIntegrand (conj τ) n k t).intervalIntegral_comp_neg]
  congr 1
  refine integral_congr fun θ _ => ?_
  simp only [boostIntegrand, map_mul, conj_boostFactor_cpow, map_add, map_sub, conj_ofReal, neg_neg,
    ← exp_conj, map_intCast, conj_I, ofReal_neg]
  rw [show (k : ℂ) * θ * -I = k * -θ * I by ring]

/-- For real degree `τ` and weights `n + k` and `n` with `k : ℤ`, the boost matrix element
has zero imaginary part. -/
theorem boostMatrixElement_im_eq_zero_of_degree_im_eq_zero {τ : ℂ} (n : ℝ) (k : ℤ) (t : ℝ)
    (hτ : τ.im = 0) : (boostMatrixElement τ (n + k) n t).im = 0 := by
  have hconjτ : conj τ = τ := Complex.conj_eq_iff_im.mpr hτ
  apply Complex.conj_eq_iff_im.mp
  rw [conj_boostMatrixElement, hconjτ]

/-- At `m = n = 0` the character is trivial:
`𝔓^τ_{00}(cosh t) = (2π)⁻¹ ∫₀^{2π} A_t(θ)^τ A_t(-θ)^τ dθ`. -/
theorem boostMatrixElement_zero_zero_eq_integral (τ : ℂ) (t : ℝ) :
    boostMatrixElement τ 0 0 t = ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
      boostFactor t θ ^ τ * boostFactor t (-θ) ^ τ := by
  simp only [boostMatrixElement_def, ofReal_zero, add_zero, sub_zero, sub_self, zero_mul, exp_zero,
    mul_one]

/-- **Laplace's integral.** `𝔓^τ_{00}(cosh t) = π⁻¹ ∫₀^π (cosh t + sinh t cos φ)^τ dφ`, the
classical integral representation of the Legendre function `P_τ(cosh t)`. -/
theorem boostMatrixElement_zero_zero (τ : ℂ) (t : ℝ) :
    boostMatrixElement τ 0 0 t =
      ((π : ℝ) : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..π,
        ((Real.cosh t + Real.sinh t * Real.cos φ : ℝ) : ℂ) ^ τ := by
  set g : ℝ → ℂ := fun φ => ((Real.cosh t + Real.sinh t * Real.cos φ : ℝ) : ℂ) ^ τ with hg_def
  have hprod : ∀ φ, boostFactor t φ ^ τ * boostFactor t (-φ) ^ τ = g φ :=
    fun φ => boostFactor_cpow_mul_boostFactor_neg_cpow t φ τ
  -- `g` is even and `2π`-periodic, so its integral over `[0, 2π]` is twice that over `[0, π]`.
  have hper : Function.Periodic g (2 * π) := fun φ => by simp only [hg_def, Real.cos_add_two_pi]
  have heven : Function.Even g := fun φ => by simp only [hg_def, Real.cos_neg]
  rw [boostMatrixElement_zero_zero_eq_integral]
  simp only [hprod]
  rw [hper.intervalIntegral_eq_two_smul_of_even (.of_forall heven),
    mul_div_cancel_left₀ π two_ne_zero, real_smul]
  push_cast
  ring

/-! ### The hypergeometric form at nonnegative weight shift -/

/-- At a natural weight shift `k`, the matrix element is `₂F₁(-τ + n + k, -τ - n; k + 1)`
at `tanh(t/2)^2`, with the binomial and hyperbolic cosine prefactors;
see Vilenkin–Klimyk, §6.5.3. -/
theorem boostMatrixElement_add_natCast_eq_ordinaryHypergeometric (τ : ℂ) (n t : ℝ) (k : ℕ) :
    boostMatrixElement τ (n + k) n t =
      (Real.cosh (t / 2) : ℂ) ^ (2 * τ) *
        (Ring.multichoose (-(τ - n)) k * (-(Real.tanh (t / 2) : ℂ)) ^ k *
          ₂F₁ (-(τ - n) + k) (-(τ + n)) (k + 1 : ℂ) ((Real.tanh (t / 2) : ℂ) ^ 2)) := by
  let : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  let z : ℂ := Real.tanh (t / 2)
  have hz : ‖z‖ < 1 := by
    simpa only [z, norm_real, Real.norm_eq_abs] using Real.abs_tanh_lt_one (t / 2)
  have hfourier (θ : ℝ) : AddCircle.fourier 1 (θ : AddCircle (2 * π)) = exp (θ * I) := by
    rw [AddCircle.fourier_one, coe_toCircle_coe_eq_circleMap, circleMap_zero_one]
  let f (x : AddCircle (2 * π)) :=
    (1 + z * AddCircle.fourier 1 x) ^ (τ - n) * (1 + z * AddCircle.fourier 1 (-x)) ^ (τ + n)
  let C : ℂ := (Real.cosh (t / 2) : ℂ) ^ (2 * τ)
  have hfactor (θ : ℝ) : boostFactor t θ = (Real.cosh (t / 2) : ℂ) * (1 + z * exp (θ * I)) := by
    have hne : (Real.cosh (t / 2) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
    simp only [boostFactor_def, z, Real.tanh_eq_sinh_div_cosh, ofReal_div]
    field_simp
  have hprod (θ : ℝ) :
      boostFactor t (-θ) ^ (τ + n) * boostFactor t θ ^ (τ - n) = C * f θ := by
    have hC : C = (Real.cosh (t / 2) : ℂ) ^ (τ + n) * (Real.cosh (t / 2) : ℂ) ^ (τ - n) := by
      dsimp [C]
      have hτ : 2 * τ = (τ + n) + (τ - n) := by ring
      rw [hτ]
      exact cpow_add _ _ (ofReal_ne_zero.mpr (Real.cosh_pos _).ne')
    rw [hfactor, hfactor, hC]
    simp only [ofReal_mul_cpow (Real.cosh_pos _).le, f, ← AddCircle.coe_neg, hfourier]
    ring
  have hcoeff : AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ f θ) k =
      AddCircle.fourierCoeff f k := by
    simpa only [zero_add] using (fourierCoeff_eq_fourierCoeffOn 0 f (k : ℤ)).symm
  rw [← Int.cast_natCast, ← fourierCoeffOn_boostFactor_cpow_mul, funext hprod]
  rw [AddCircle.fourierCoeffOn_const_mul, hcoeff, sq]
  rw [AddCircle.fourierCoeff_one_add_mul_cpow_mul_fourier_neg_cpow_eq_ordinaryHypergeometric
      (τ - n) (τ + n) k hz hz]

/-! ### Holomorphy in the degree and analyticity in the rapidity -/

/-- The integrand of `boostMatrixElement` without its character, at a complex degree `q.1.1` and a
complex rapidity `q.1.2`, as a function of `w = e^{iθ}` (`q.2`). -/
private def kernel (n : ℝ) (q : (ℂ × ℂ) × ℂ) : ℂ :=
  (cosh (q.1.2 / 2) + sinh (q.1.2 / 2) * q.2) ^ (q.1.1 + n) *
    (cosh (q.1.2 / 2) + sinh (q.1.2 / 2) * q.2⁻¹) ^ (q.1.1 - n)

private theorem kernel_exp (n : ℝ) (τ : ℂ) (t θ : ℝ) :
    kernel n ((τ, t), exp (θ * I)) = boostFactor t θ ^ (τ + n) * boostFactor t (-θ) ^ (τ - n) := by
  simp only [kernel, boostFactor_def, ← exp_neg, ofReal_cosh, ofReal_sinh, ofReal_div,
    ofReal_ofNat, ofReal_neg, neg_mul]

/-- At a real rapidity and a point `w` of the unit circle, the kernel is jointly analytic, since
both bases are values of `boostFactor`, which lie in the slit plane. -/
private theorem analyticAt_kernel (n : ℝ) (τ : ℂ) (t : ℝ) {w : ℂ}
    (hw : w ∈ Metric.sphere (0 : ℂ) 1) : AnalyticAt ℂ (kernel n) ((τ, t), w) := by
  have hw' : exp (w.arg * I) = w := by
    simpa [mem_sphere_zero_iff_norm.mp hw] using norm_mul_exp_arg_mul_I w
  have hw₀ : w ≠ 0 := by
    rintro rfl
    simp at hw
  have hbase (u : ℂ) (θ : ℝ) (hu : exp (θ * I) = u) :
      cosh ((t : ℂ) / 2) + sinh ((t : ℂ) / 2) * u ∈ slitPlane := by
    rw [← hu, ← ofReal_ofNat, ← ofReal_div, ← ofReal_cosh, ← ofReal_sinh, ← boostFactor_def]
    exact boostFactor_mem_slitPlane t θ
  have hσ : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => q.1.1) ((τ, t), w) :=
    analyticAt_fst.comp analyticAt_fst
  have hz : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => q.1.2 / 2) ((τ, t), w) :=
    (analyticAt_snd.comp analyticAt_fst).div_const
  have hc : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => cosh (q.1.2 / 2)) ((τ, t), w) :=
    analyticAt_cosh.comp hz
  have hs : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => sinh (q.1.2 / 2)) ((τ, t), w) :=
    analyticAt_sinh.comp hz
  unfold kernel
  refine (AnalyticAt.cpow (hc.fun_add (hs.fun_mul analyticAt_snd)) (hσ.fun_add analyticAt_const)
    ?_).fun_mul (AnalyticAt.cpow (hc.fun_add (hs.fun_mul (analyticAt_snd.fun_inv hw₀)))
      (hσ.fun_sub analyticAt_const) ?_)
  · exact hbase w w.arg hw'
  · exact hbase w⁻¹ (-w.arg) (by rw [ofReal_neg, neg_mul, exp_neg, hw'])

/-- The circle integral is analytic in the degree and a complex rapidity at a real rapidity
(`TauCeti.analyticAt_integral_smul`, with the compact unit circle). -/
private theorem analyticAt_integral_kernel (m n : ℝ) (τ : ℂ) (t : ℝ) :
    AnalyticAt ℂ (fun p => ∫ θ in Ioc 0 (2 * π),
      exp (((m - n : ℝ) : ℂ) * θ * I) • kernel n (p, exp (θ * I))) (τ, t) := by
  have hg : Integrable (fun θ : ℝ => exp (((m - n : ℝ) : ℂ) * θ * I))
      (volume.restrict (Ioc 0 (2 * π))) :=
    ((by fun_prop : Continuous fun θ : ℝ => exp (((m - n : ℝ) : ℂ) * θ * I)).integrableOn_Icc
      (a := 0) (b := 2 * π)).mono_set Ioc_subset_Icc_self
  exact analyticAt_integral_smul (isCompact_sphere 0 1) (by fun_prop)
    (fun θ => by simp [norm_exp_ofReal_mul_I]) (fun w hw => analyticAt_kernel n τ t hw) hg

private theorem boostMatrixElement_eq_integral_kernel (τ : ℂ) (m n t : ℝ) :
    boostMatrixElement τ m n t = ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in Ioc 0 (2 * π),
      exp (((m - n : ℝ) : ℂ) * θ * I) • kernel n ((τ, t), exp (θ * I)) := by
  rw [boostMatrixElement_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp only [kernel_exp, smul_eq_mul, mul_comm (exp _)]

/-- **Holomorphy in the degree.** `τ ↦ 𝔓^τ_{mn}(cosh t)` is entire. -/
theorem differentiable_boostMatrixElement_degree (m n t : ℝ) :
    Differentiable ℂ fun τ => boostMatrixElement τ m n t := by
  intro τ
  have h := analyticAt_integral_kernel m n τ t
  have hf : AnalyticAt ℂ (fun σ : ℂ => (σ, (t : ℂ))) τ := analyticAt_id.prod analyticAt_const
  have h' : AnalyticAt ℂ (fun σ : ℂ => ∫ θ in Ioc 0 (2 * π),
      exp (((m - n : ℝ) : ℂ) * θ * I) • kernel n ((σ, t), exp (θ * I))) τ :=
    AnalyticAt.comp (f := fun σ : ℂ => (σ, (t : ℂ))) h hf
  simp only [boostMatrixElement_eq_integral_kernel]
  exact h'.differentiableAt.const_mul _

/-- **Real analyticity in the rapidity.** `t ↦ 𝔓^τ_{mn}(cosh t)` is real analytic on `ℝ`. -/
theorem contDiff_boostMatrixElement_radius (τ : ℂ) (m n : ℝ) :
    ContDiff ℝ ω fun t => boostMatrixElement τ m n t := by
  refine contDiff_omega_iff_analyticOnNhd.mpr fun t _ => ?_
  have h := analyticAt_integral_kernel m n τ t
  have hf : AnalyticAt ℂ (fun z : ℂ => (τ, z)) t := analyticAt_const.prod analyticAt_id
  have h' : AnalyticAt ℂ (fun z : ℂ => ∫ θ in Ioc 0 (2 * π),
      exp (((m - n : ℝ) : ℂ) * θ * I) • kernel n ((τ, z), exp (θ * I))) t :=
    AnalyticAt.comp (f := fun z : ℂ => (τ, z)) h hf
  have hr : AnalyticAt ℝ (fun s : ℝ => (s : ℂ)) t := (ofRealCLM : ℝ →L[ℝ] ℂ).analyticAt t
  simp only [boostMatrixElement_eq_integral_kernel]
  exact analyticAt_const.mul ((h'.restrictScalars (𝕜 := ℝ)).comp hr)

end TauCeti.SU11

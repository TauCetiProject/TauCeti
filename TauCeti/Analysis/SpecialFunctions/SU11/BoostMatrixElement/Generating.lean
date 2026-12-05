/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Generating functions of the boost matrix elements and the degree

For fixed `τ ∈ ℂ` and real `n`, `t`, the matrix elements `𝔓^τ_{n+k,n}(cosh t)`, `k ∈ ℤ`, are the
Fourier coefficients of the smooth `2π`-periodic function
`θ ↦ A_t(-θ)^{τ+n} A_t(θ)^{τ-n}`, where `A_t(θ) = cosh(t/2) + sinh(t/2) e^{iθ}`
(`TauCeti.SU11.fourierCoeffOn_boostFactor_cpow_mul`). A `C²` function on the circle has an
absolutely convergent Fourier series, which converges to it everywhere; this gives the
generating function of the matrix elements, and at `θ = 0` and `θ = π` their row sums. Products
of these functions are functions of the same kind with added degrees and added second indices,
so the Fourier coefficients of a product, the convolution of those of the factors, give the
convolution in the degree. Multiplying the integrand by `A_t(θ)` shifts the degree and the second
index by `1/2`.

## Main results

* `TauCeti.SU11.hasSum_boostMatrixElement_fourier`: the generating function
  `Σ_{k ∈ ℤ} 𝔓^τ_{n+k,n}(cosh t) e^{-ikθ} = A_t(θ)^{τ+n} A_t(-θ)^{τ-n}`.
* `TauCeti.SU11.summable_boostMatrixElement`: the row `k ↦ 𝔓^τ_{n+k,n}(cosh t)` is summable.
* `TauCeti.SU11.hasSum_boostMatrixElement_row`,
  `TauCeti.SU11.hasSum_boostMatrixElement_row_alternating`: the row sums
  `Σ_k 𝔓^τ_{n+k,n}(cosh t) = e^{τt}` and `Σ_k (-1)^k 𝔓^τ_{n+k,n}(cosh t) = e^{-τt}`.
* `TauCeti.SU11.hasSum_boostMatrixElement_degree`: the convolution in the degree
  `𝔓^{τ₁+τ₂}_{n₁+n₂+j, n₁+n₂} = Σ_k 𝔓^{τ₁}_{n₁+k, n₁} 𝔓^{τ₂}_{n₂+j-k, n₂}`.
* `TauCeti.SU11.boostMatrixElement_degree_shift`: the shift of the degree by `1/2`,
  `𝔓^{τ+1/2}_{m, n+1/2} = cosh(t/2) 𝔓^τ_{m-1/2, n} + sinh(t/2) 𝔓^τ_{m+1/2, n}` for
  `m = n + 1/2 + k`.
* `TauCeti.SU11.hasSum_I_zpow_mul_boostMatrixElement`,
  `TauCeti.SU11.hasSum_neg_I_zpow_mul_boostMatrixElement`: at `n = 0`,
  `Σ_k (±i)^k 𝔓^τ_{k0}(cosh t) = cosh^τ t`.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.7.1 (6)–(13′), pp. 332–334, and §6.7.3 (2)–(6), pp. 336–337.
* J. Dieudonné, *Special Functions and Linear Representations of Lie Groups*, CBMS Regional
  Conference Series in Mathematics 42, AMS, 1980, §14 (171)–(172), p. 49.

The row sums and the reduction of the degree shift to the integrand are adapted from lean-SFVK
(<https://github.com/bjbraams/lean-SFVK>, `SFVK/SU11/MatrixElements.lean`,
`hasSum_boostMatrixElement_row`, `hasSum_boostMatrixElement_row_alternating`,
`boostMatrixElement_degree_shift`); the generating function and the convolution are proved here
through the Fourier series of the integrand rather than through lean-SFVK's binomial expansion.
-/

public section

noncomputable section

open Complex MeasureTheory Set intervalIntegral
open scoped Real

namespace TauCeti.SU11

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Smoothness and the function on the circle -/

/-- The base `A_t(θ)` is smooth in the angle. -/
theorem contDiff_boostFactor (t : ℝ) {m : WithTop ℕ∞} : ContDiff ℝ m (boostFactor t) := by
  simp only [funext (boostFactor_def t)]
  exact contDiff_const.add (contDiff_const.mul
    ((ofRealCLM.contDiff.mul contDiff_const).cexp))

/-- A principal power `A_t(θ)^s` of the base is smooth in the angle, since the base lies in the
slit plane. -/
theorem contDiff_boostFactor_cpow (t : ℝ) (s : ℂ) {m : WithTop ℕ∞} :
    ContDiff ℝ m fun θ ↦ boostFactor t θ ^ s :=
  contDiff_iff_contDiffAt.2 fun θ ↦
    ((analyticAt_id.cpow analyticAt_const
      (boostFactor_mem_slitPlane t θ)).contDiffAt.restrict_scalars ℝ).comp θ
      (contDiff_boostFactor t).contDiffAt

/-- The function `θ ↦ A_t(-θ)^{τ+n} A_t(θ)^{τ-n}`, whose Fourier coefficients are the matrix
elements `𝔓^τ_{n+k,n}(cosh t)`, is `2π`-periodic. -/
theorem periodic_boostFactor_cpow_mul (τ : ℂ) (n t : ℝ) :
    Function.Periodic (fun θ ↦ boostFactor t (-θ) ^ (τ + n) * boostFactor t θ ^ (τ - n))
      (2 * π) := fun θ ↦ by
  simp only [neg_add, ← sub_eq_add_neg, (periodic_boostFactor t).sub_eq, periodic_boostFactor t θ]

/-- The Fourier coefficients of `θ ↦ A_t(-θ)^{τ+n} A_t(θ)^{τ-n}`, as a function on the circle
`ℝ / 2πℤ`, are the matrix elements `𝔓^τ_{n+k,n}(cosh t)`. -/
theorem fourierCoeff_lift_boostFactor_cpow_mul (τ : ℂ) (n t : ℝ) (k : ℤ) :
    AddCircle.fourierCoeff (periodic_boostFactor_cpow_mul τ n t).lift k =
      boostMatrixElement τ (n + k) n t := by
  rw [← fourierCoeffOn_boostFactor_cpow_mul]
  simpa only [zero_add, Function.Periodic.lift_coe] using
    fourierCoeff_eq_fourierCoeffOn 0 (periodic_boostFactor_cpow_mul τ n t).lift k

/-- **The Fourier series of the integrand.** For every real `θ`,
`Σ_{k ∈ ℤ} 𝔓^τ_{n+k,n}(cosh t) e^{ikθ} = A_t(-θ)^{τ+n} A_t(θ)^{τ-n}`. -/
theorem hasSum_boostMatrixElement_mul_exp (τ : ℂ) (n t θ : ℝ) :
    HasSum (fun k : ℤ ↦ boostMatrixElement τ (n + k) n t * exp (k * θ * I))
      (boostFactor t (-θ) ^ (τ + n) * boostFactor t θ ^ (τ - n)) := by
  set hper := periodic_boostFactor_cpow_mul τ n t
  have hg : ContDiff ℝ 2 fun θ ↦ boostFactor t (-θ) ^ (τ + n) * boostFactor t θ ^ (τ - n) :=
    ((contDiff_boostFactor_cpow t _).comp contDiff_neg).mul (contDiff_boostFactor_cpow t _)
  let F : C(AddCircle (2 * π), ℂ) := ⟨hper.lift, continuous_coinduced_dom.2 hg.continuous⟩
  have hsum : Summable (AddCircle.fourierCoeff F) :=
    summable_fourierCoeff_of_contDiff (by simpa only [F, ContinuousMap.coe_mk,
      Function.Periodic.lift_coe] using hg)
  have h := AddCircle.hasSum_fourier_series_apply_of_summable hsum θ
  simp only [F, ContinuousMap.coe_mk, fourierCoeff_lift_boostFactor_cpow_mul,
    Function.Periodic.lift_coe, AddCircle.fourier_coe_apply, smul_eq_mul] at h
  refine h.congr_fun fun k ↦ ?_
  congr 2
  push_cast
  field_simp

/-- **Summability of a row.** For fixed `τ`, `n`, `t`, the matrix elements
`k ↦ 𝔓^τ_{n+k,n}(cosh t)` form a summable family. -/
theorem summable_boostMatrixElement (τ : ℂ) (n t : ℝ) :
    Summable fun k : ℤ ↦ boostMatrixElement τ (n + k) n t := by
  simpa only [ofReal_zero, mul_zero, zero_mul, exp_zero, mul_one] using
    (hasSum_boostMatrixElement_mul_exp τ n t 0).summable

/-! ### The generating function and the row sums -/

/-- **Generating function** (Vilenkin–Klimyk §6.7.1). For every real `θ`,
`Σ_{k ∈ ℤ} 𝔓^τ_{n+k,n}(cosh t) e^{-ikθ} = A(θ)^{τ+n} A(-θ)^{τ-n}` with
`A(θ) = cosh(t/2) + sinh(t/2) e^{iθ}`; the powers are principal powers. -/
theorem hasSum_boostMatrixElement_fourier (τ : ℂ) (n t θ : ℝ) :
    HasSum (fun k : ℤ ↦ boostMatrixElement τ (n + k) n t *
        exp (-(((k * θ : ℝ) : ℂ) * I)))
      (((Real.cosh (t / 2) : ℂ) + Real.sinh (t / 2) * exp ((θ : ℂ) * I)) ^ (τ + n) *
        ((Real.cosh (t / 2) : ℂ) + Real.sinh (t / 2) * exp (-((θ : ℂ) * I))) ^ (τ - n)) := by
  have h := hasSum_boostMatrixElement_mul_exp τ n t (-θ)
  simp only [neg_neg, boostFactor_def, ofReal_neg, neg_mul] at h
  refine h.congr_fun fun k ↦ ?_
  push_cast
  ring_nf

/-- The value `(e^{s/2})^{τ+n} (e^{s/2})^{τ-n} = e^{τ s}` of the generating function at the angles
`0` and `π`, where `A(θ)` and `A(-θ)` are both `e^{±t/2}`. -/
private theorem exp_cpow_mul_exp_cpow (τ : ℂ) (n s : ℝ) :
    (Real.exp (s / 2) : ℂ) ^ (τ + n) * (Real.exp (s / 2) : ℂ) ^ (τ - n) = exp (τ * s) := by
  have hpos : (Real.exp (s / 2) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [← cpow_add _ _ hpos, cpow_def_of_ne_zero hpos, ← ofReal_log (Real.exp_pos _).le,
    Real.log_exp]
  push_cast
  ring_nf

/-- **Row sum** (Vilenkin–Klimyk §6.7.1). `Σ_{k ∈ ℤ} 𝔓^τ_{n+k,n}(cosh t) = e^{τt}`. -/
theorem hasSum_boostMatrixElement_row (τ : ℂ) (n t : ℝ) :
    HasSum (fun k : ℤ ↦ boostMatrixElement τ (n + k) n t) (exp (τ * t)) := by
  have h := hasSum_boostMatrixElement_fourier τ n t 0
  simp only [ofReal_zero, mul_zero, zero_mul, neg_zero, exp_zero, mul_one, ← ofReal_add,
    Real.cosh_add_sinh] at h
  rwa [exp_cpow_mul_exp_cpow] at h

/-- **Alternating row sum** (Vilenkin–Klimyk §6.7.1).
`Σ_{k ∈ ℤ} (-1)^k 𝔓^τ_{n+k,n}(cosh t) = e^{-τt}`. -/
theorem hasSum_boostMatrixElement_row_alternating (τ : ℂ) (n t : ℝ) :
    HasSum (fun k : ℤ ↦ (-1 : ℂ) ^ k * boostMatrixElement τ (n + k) n t)
      (exp (-(τ * t))) := by
  have h := hasSum_boostMatrixElement_fourier τ n t π
  have hm : exp (-((π : ℂ) * I)) = -1 := by rw [exp_neg, exp_pi_mul_I, inv_neg, inv_one]
  rw [exp_pi_mul_I, hm] at h
  simp only [mul_neg, mul_one, ← sub_eq_add_neg] at h
  rw [← ofReal_sub, Real.cosh_sub_sinh, ← neg_div, exp_cpow_mul_exp_cpow, ofReal_neg,
    mul_neg] at h
  refine h.congr_fun fun k ↦ ?_
  rw [show -(((k * π : ℝ) : ℂ) * I) = (k : ℂ) * (-((π : ℂ) * I)) by push_cast; ring,
    exp_intCast_mul, hm, mul_comm]

/-- The principal powers of `A_t(θ)` and `A_t(-θ)` with a common exponent combine into a power
of `A_t(θ) A_t(-θ) = cosh t + sinh t cos θ`, since the two bases are conjugate. -/
theorem boostFactor_cpow_mul_boostFactor_neg_cpow (t θ : ℝ) (s : ℂ) :
    boostFactor t θ ^ s * boostFactor t (-θ) ^ s =
      ((Real.cosh t + Real.sinh t * Real.cos θ : ℝ) : ℂ) ^ s := by
  have harg : (boostFactor t θ).arg + (boostFactor t (-θ)).arg ∈ Ioc (-π) π := by
    rw [← conj_boostFactor, arg_conj]
    simp only [slitPlane_arg_ne_pi (boostFactor_mem_slitPlane t θ), ↓reduceIte, add_neg_cancel]
    exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
  rw [← mul_cpow harg, boostFactor_mul_boostFactor_neg]

/-- **The case `θ = -π/2` at `n = 0`** (Vilenkin–Klimyk §6.7.1 (10)).
`Σ_{k ∈ ℤ} i^k 𝔓^τ_{k0}(cosh t) = cosh^τ t`. -/
theorem hasSum_I_zpow_mul_boostMatrixElement (τ : ℂ) (t : ℝ) :
    HasSum (fun k : ℤ ↦ I ^ k * boostMatrixElement τ k 0 t) ((Real.cosh t : ℂ) ^ τ) := by
  have h := hasSum_boostMatrixElement_mul_exp τ 0 t (π / 2)
  simp only [ofReal_zero, add_zero, sub_zero, zero_add] at h
  rw [mul_comm (boostFactor t _ ^ τ), boostFactor_cpow_mul_boostFactor_neg_cpow] at h
  simp only [Real.cos_pi_div_two, mul_zero, add_zero] at h
  refine h.congr_fun fun k ↦ ?_
  rw [mul_comm, show (k : ℂ) * ((π / 2 : ℝ) : ℂ) * I = k * (π / 2 * I) by push_cast; ring,
    exp_intCast_mul, exp_pi_div_two_mul_I]

/-- **The case `θ = π/2` at `n = 0`.** `Σ_{k ∈ ℤ} (-i)^k 𝔓^τ_{k0}(cosh t) = cosh^τ t`. -/
theorem hasSum_neg_I_zpow_mul_boostMatrixElement (τ : ℂ) (t : ℝ) :
    HasSum (fun k : ℤ ↦ (-I) ^ k * boostMatrixElement τ k 0 t) ((Real.cosh t : ℂ) ^ τ) := by
  have h := hasSum_boostMatrixElement_mul_exp τ 0 t (-(π / 2))
  simp only [ofReal_zero, add_zero, sub_zero, zero_add, neg_neg] at h
  rw [boostFactor_cpow_mul_boostFactor_neg_cpow] at h
  simp only [Real.cos_pi_div_two, mul_zero, add_zero] at h
  refine h.congr_fun fun k ↦ ?_
  rw [mul_comm, show (k : ℂ) * ((-(π / 2) : ℝ) : ℂ) * I = k * -(π / 2 * I) by push_cast; ring,
    exp_intCast_mul, exp_neg, exp_pi_div_two_mul_I, inv_I]

/-! ### The degree -/

/-- **Convolution in the degree** (Vilenkin–Klimyk §6.7.1). For `m = n₁ + n₂ + j`,
`𝔓^{τ₁+τ₂}_{m, n₁+n₂}(cosh t) = Σ_{k ∈ ℤ} 𝔓^{τ₁}_{n₁+k, n₁}(cosh t) 𝔓^{τ₂}_{m-n₁-k, n₂}(cosh t)`. -/
theorem hasSum_boostMatrixElement_degree (τ₁ τ₂ : ℂ) (n₁ n₂ : ℝ) (j : ℤ) (t : ℝ) :
    HasSum (fun k : ℤ ↦ boostMatrixElement τ₁ (n₁ + k) n₁ t *
        boostMatrixElement τ₂ (n₂ + (j - k : ℤ)) n₂ t)
      (boostMatrixElement (τ₁ + τ₂) (n₁ + n₂ + j) (n₁ + n₂) t) := by
  set h₁ := periodic_boostFactor_cpow_mul τ₁ n₁ t
  set h₂ := periodic_boostFactor_cpow_mul τ₂ n₂ t
  have hc (τ : ℂ) (n : ℝ) : Continuous (periodic_boostFactor_cpow_mul τ n t).lift :=
    continuous_coinduced_dom.2 (((contDiff_boostFactor_cpow t _ (m := 0)).comp
      contDiff_neg).mul (contDiff_boostFactor_cpow t _)).continuous
  have hlp (τ : ℂ) (n : ℝ) :
      MemLp (periodic_boostFactor_cpow_mul τ n t).lift 2 AddCircle.haarAddCircle :=
    (hc τ n).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- The product of the two functions on the circle is the function of the sums.
  have hmul : h₁.lift * h₂.lift = (periodic_boostFactor_cpow_mul (τ₁ + τ₂) (n₁ + n₂) t).lift := by
    refine funext fun x ↦ QuotientAddGroup.induction_on x fun θ ↦ ?_
    simp only [Pi.mul_apply, Function.Periodic.lift_coe]
    push_cast
    rw [show τ₁ + τ₂ + ((n₁ : ℂ) + n₂) = (τ₁ + n₁) + (τ₂ + n₂) by ring,
      show τ₁ + τ₂ - ((n₁ : ℂ) + n₂) = (τ₁ - n₁) + (τ₂ - n₂) by ring,
      cpow_add (τ₁ + n₁) (τ₂ + n₂) (boostFactor_ne_zero t _),
      cpow_add (τ₁ - n₁) (τ₂ - n₂) (boostFactor_ne_zero t _)]
    ring
  have h := MemLp.hasSum_fourierCoeff_mul (hlp τ₁ n₁) (hlp τ₂ n₂) j
  rw [hmul] at h
  simpa only [fourierCoeff_lift_boostFactor_cpow_mul, Int.cast_sub] using h

/-- **Shift of the degree by `1/2`** (Vilenkin–Klimyk §6.7.3 (2)–(6), for the `SU(2)` analogue).
With `m = n + 1/2 + k`,
`𝔓^{τ+1/2}_{m, n+1/2} = cosh(t/2) 𝔓^τ_{m-1/2, n} + sinh(t/2) 𝔓^τ_{m+1/2, n}`. -/
theorem boostMatrixElement_degree_shift (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    boostMatrixElement (τ + 1 / 2) (n + 1 / 2 + k) (n + 1 / 2) t =
      Real.cosh (t / 2) * boostMatrixElement τ (n + k) n t +
        Real.sinh (t / 2) * boostMatrixElement τ (n + 1 + k) n t := by
  -- Multiplying the integrand by `A_t(θ) = cosh(t/2) + sinh(t/2) e^{iθ}` raises `τ + n` by one.
  have h (θ : ℝ) : boostIntegrand (τ + 1 / 2) (n + 1 / 2) k t θ =
      Real.cosh (t / 2) * boostIntegrand τ n k t θ +
        Real.sinh (t / 2) * boostIntegrand τ n (k + 1) t θ := by
    have h₁ : τ + ((n + 1 / 2 : ℝ) : ℂ) + 1 / 2 = (τ + n) + 1 := by push_cast; ring
    have h₂ : τ + 1 / 2 - ((n + 1 / 2 : ℝ) : ℂ) = τ - n := by push_cast; ring
    have h₃ : (((k + 1 : ℤ) : ℂ)) * θ * I = k * θ * I + θ * I := by push_cast; ring
    rw [boostIntegrand_def, boostIntegrand_def, boostIntegrand_def, add_right_comm τ, h₁, h₂,
      cpow_add _ _ (boostFactor_ne_zero t θ), cpow_one, h₃, exp_add]
    nth_rw 2 [boostFactor_def t θ]
    ring
  have hm : (n + 1 + k : ℝ) = n + ((k + 1 : ℤ) : ℝ) := by push_cast; ring
  have hi (j : ℤ) : IntervalIntegrable (boostIntegrand τ n j t) volume 0 (2 * π) :=
    (continuous_boostIntegrand_angle τ n j t).intervalIntegrable _ _
  rw [hm, boostMatrixElement_eq_boostIntegrand, boostMatrixElement_eq_boostIntegrand,
    boostMatrixElement_eq_boostIntegrand, funext h, integral_add ((hi k).const_mul _)
      ((hi (k + 1)).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

end TauCeti.SU11

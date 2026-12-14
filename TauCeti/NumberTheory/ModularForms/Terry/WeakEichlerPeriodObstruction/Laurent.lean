/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import TauCeti.NumberTheory.ModularForms.Terry.WeakEichlerPeriodObstruction.Core

/-!
# Laurent models for weak Eichler primitives

This file develops the all-cusp Laurent model, retaining the finite polar part and the
constant-mode integration polynomial.
-/

public noncomputable section

open Asymptotics Filter Set UpperHalfPlane ModularForm Function Matrix.SpecialLinearGroup Polynomial
open scoped Manifold MatrixGroups ModularForm Derivative Polynomial

namespace TauCeti

/-- The coefficient obtained by taking an `order`-fold normalized primitive of a nonconstant
Laurent mode of width `width`.  The zero mode is deliberately removed: its primitive is the
separate polynomial `weakEichlerConstantModePrimitive`. -/
def weakEichlerLaurentPrimitiveCoeff (order : ℕ) (width : ℝ) (a : ℤ → ℂ) (n : ℤ) : ℂ :=
  if n = 0 then 0 else ((width : ℂ) / (n : ℂ)) ^ order * a n

@[simp]
theorem weakEichlerLaurentPrimitiveCoeff_zero (order : ℕ) (width : ℝ) (a : ℤ → ℂ) :
    weakEichlerLaurentPrimitiveCoeff order width a 0 = 0 := by
  simp [weakEichlerLaurentPrimitiveCoeff]

theorem weakEichlerLaurentPrimitiveCoeff_of_ne_zero
    (order : ℕ) (width : ℝ) (a : ℤ → ℂ) {n : ℤ} (hn : n ≠ 0) :
    weakEichlerLaurentPrimitiveCoeff order width a n =
      ((width : ℂ) / (n : ℂ)) ^ order * a n := by
  simp [weakEichlerLaurentPrimitiveCoeff, hn]

/-- A lower bound on the Laurent support is preserved by normalized integration.  In particular,
the finitely many negative modes of a weak form remain present rather than being discarded by an
integral from infinity. -/
theorem weakEichlerLaurentPrimitiveCoeff_eq_zero_of_lt
    {order : ℕ} {width : ℝ} {a : ℤ → ℂ} {lower n : ℤ}
    (ha : ∀ m < lower, a m = 0) (hn : n < lower) :
    weakEichlerLaurentPrimitiveCoeff order width a n = 0 := by
  simp [weakEichlerLaurentPrimitiveCoeff, ha n hn]

/-- The polynomial primitive of the constant Laurent coefficient.  It is kept outside the
`q`-series because it is responsible for the nonperiodic parabolic term. -/
def weakEichlerConstantModePrimitive (order : ℕ) (a₀ : ℂ) (τ : ℍ) : ℂ :=
  a₀ * (2 * Real.pi * Complex.I * (τ : ℂ)) ^ order / order.factorial

private def weakEichlerConstantModePolynomial (order : ℕ) (a₀ : ℂ) : ℂ[X] :=
  Polynomial.C (a₀ * (2 * Real.pi * Complex.I) ^ order / order.factorial) *
    Polynomial.X ^ order

private theorem weakEichlerConstantModePolynomial_eval (order : ℕ) (a₀ : ℂ) :
    (fun τ : ℍ ↦ (weakEichlerConstantModePolynomial order a₀).eval (τ : ℂ)) =
      weakEichlerConstantModePrimitive order a₀ := by
  funext τ
  simp [weakEichlerConstantModePolynomial, weakEichlerConstantModePrimitive, mul_pow]
  ring

/-- The constant-mode primitive is holomorphic on the upper half-plane. -/
theorem weakEichlerConstantModePrimitive_mdifferentiable (order : ℕ) (a₀ : ℂ) :
    MDiff (weakEichlerConstantModePrimitive order a₀) := by
  rw [← weakEichlerConstantModePolynomial_eval]
  exact Polynomial.mdifferentiable_eval_upperHalfPlane _

/-- After `order` normalized derivatives, the constant-mode polynomial contributes exactly its
Laurent coefficient. -/
theorem iterate_normalizedDerivOfComplex_weakEichlerConstantModePrimitive
    (order : ℕ) (a₀ : ℂ) :
    (Derivative.normalizedDerivOfComplex^[order])
      (weakEichlerConstantModePrimitive order a₀) = fun _ ↦ a₀ := by
  rw [← weakEichlerConstantModePolynomial_eval,
    iterate_normalizedDerivOfComplex_polynomialEval,
    iterate_normalizedPolynomialDerivative]
  funext τ
  simp [weakEichlerConstantModePolynomial, Polynomial.iterate_derivative_X_pow_eq_C_mul,
    Nat.descFactorial_self]
  field_simp [Complex.two_pi_I_ne_zero, Nat.factorial_ne_zero]
  ring_nf
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpipow : (Real.pi : ℂ) ^ order * (Real.pi : ℂ)⁻¹ ^ order = 1 := by
    rw [← mul_pow]
    rw [mul_inv_cancel₀ hpi, one_pow]
  have hI : Complex.I ^ (order * 2) = (-1 : ℂ) ^ order := by
    rw [Nat.mul_comm order 2, pow_mul]
    norm_num
  have htwo : (-1 / 2 : ℂ) ^ order * 2 ^ order = (-1 : ℂ) ^ order := by
    rw [← mul_pow]
    norm_num
  calc
    Complex.I ^ (order * 2) * (Real.pi : ℂ) ^ order * (Real.pi : ℂ)⁻¹ ^ order *
        a₀ * (-1 / 2 : ℂ) ^ order * 2 ^ order =
        Complex.I ^ (order * 2) *
          ((Real.pi : ℂ) ^ order * (Real.pi : ℂ)⁻¹ ^ order) *
          ((-1 / 2 : ℂ) ^ order * 2 ^ order) * a₀ := by ring
    _ = (-1 : ℂ) ^ order * (-1 : ℂ) ^ order * a₀ := by rw [hpipow, hI, htwo]; ring
    _ = a₀ := by rw [← mul_pow]; norm_num

/-- The constant-mode primitive is a polynomial of degree below the next integration order. -/
theorem weakEichlerConstantModePrimitive_isPolynomialPeriod (order : ℕ) (a₀ : ℂ) :
    IsPolynomialPeriod (order + 1) (weakEichlerConstantModePrimitive order a₀) := by
  rw [isPolynomialPeriod_iff_iterate_normalizedDerivOfComplex_eq_zero
    (weakEichlerConstantModePrimitive_mdifferentiable order a₀) ⟨Complex.I, by simp⟩]
  rw [Function.iterate_succ_apply',
    iterate_normalizedDerivOfComplex_weakEichlerConstantModePrimitive,
    Derivative.normalizedDerivOfComplex_const]

/-- One normalized derivative lowers the integration order of the constant Laurent mode. -/
theorem normalizedDerivOfComplex_weakEichlerConstantModePrimitive_succ
    (order : ℕ) (a₀ : ℂ) :
    Derivative.normalizedDerivOfComplex
        (weakEichlerConstantModePrimitive (order + 1) a₀) =
      weakEichlerConstantModePrimitive order a₀ := by
  rw [← weakEichlerConstantModePolynomial_eval,
    ← weakEichlerConstantModePolynomial_eval,
    normalizedDerivOfComplex_polynomialEval]
  funext τ
  simp [weakEichlerConstantModePolynomial, Polynomial.derivative_X_pow,
    pow_succ, Nat.factorial_succ]
  field_simp [Complex.two_pi_I_ne_zero, Nat.factorial_ne_zero]
  rw [show Complex.I ^ 2 = (-1 : ℂ) by norm_num]
  by_cases horder : order = 0
  · subst order
    simp
  have hpow : (τ : ℂ) ^ (order - 1) * (τ : ℂ) = (τ : ℂ) ^ order :=
    pow_sub_one_mul horder _
  linear_combination (a₀ * (order : ℂ)) * hpow

private theorem const_mul_qParam_zpow_comp_ofComplex_eventuallyEq
    (width : ℝ) (c : ℂ) (n : ℤ) (τ : ℍ) :
    (fun z : ℍ ↦ c * Function.Periodic.qParam width z ^ n) ∘
        UpperHalfPlane.ofComplex =ᶠ[nhds (τ : ℂ)]
      fun z : ℂ ↦ c * Function.Periodic.qParam width z ^ n := by
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.coe_im_pos] with z hz
  simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz]

/-- A normalized derivative multiplies the width-`width` Laurent mode `q^n` by `n / width`. -/
theorem normalizedDerivOfComplex_const_mul_qParam_zpow
    {width : ℝ} (hwidth : width ≠ 0) (c : ℂ) (n : ℤ) :
    Derivative.normalizedDerivOfComplex
        (fun τ : ℍ ↦ c * Function.Periodic.qParam width τ ^ n) =
      fun τ : ℍ ↦ ((n : ℂ) / (width : ℂ)) * c *
        Function.Periodic.qParam width τ ^ n := by
  funext τ
  rw [Derivative.normalizedDerivOfComplex]
  have hq := TauCeti.Periodic.hasDerivAt_qParam width (τ : ℂ)
  have hpow := (hasDerivAt_zpow n (Function.Periodic.qParam width (τ : ℂ))
    (Or.inl (Function.Periodic.qParam_ne_zero _))).comp (τ : ℂ) hq
  have hc := hpow.const_mul c
  rw [(hc.congr_of_eventuallyEq
    (const_mul_qParam_zpow_comp_ofComplex_eventuallyEq width c n τ)).deriv]
  have hw : (width : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwidth
  have hq0 : Function.Periodic.qParam width (τ : ℂ) ≠ 0 :=
    Function.Periodic.qParam_ne_zero _
  field_simp [Complex.two_pi_I_ne_zero, hw, hq0]
  have hpowadd : Function.Periodic.qParam width (τ : ℂ) ^ (n - 1) *
      Function.Periodic.qParam width (τ : ℂ) =
      Function.Periodic.qParam width (τ : ℂ) ^ n := by
    rw [← zpow_add_one₀ hq0]
    congr 1
    omega
  linear_combination (c * (n : ℂ)) * hpowadd

/-- Every Laurent mode is holomorphic on the upper half-plane, including negative modes. -/
theorem mdifferentiable_const_mul_qParam_zpow
    (width : ℝ) (c : ℂ) (n : ℤ) :
    MDiff (fun τ : ℍ ↦ c * Function.Periodic.qParam width τ ^ n) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  have hq := TauCeti.Periodic.hasDerivAt_qParam width z
  have hpow := (hasDerivAt_zpow n (Function.Periodic.qParam width z)
    (Or.inl (Function.Periodic.qParam_ne_zero _))).comp z hq
  have heq := const_mul_qParam_zpow_comp_ofComplex_eventuallyEq width c n ⟨z, hz⟩
  exact ((hpow.const_mul c).congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt

/-- Iterating the normalized derivative multiplies a width-`width` Laurent mode `q^n` by
`(n / width)^order`.  The statement includes negative and zero modes. -/
theorem iterate_normalizedDerivOfComplex_const_mul_qParam_zpow
    {width : ℝ} (hwidth : width ≠ 0) (order : ℕ) (c : ℂ) (n : ℤ) :
    (Derivative.normalizedDerivOfComplex^[order])
        (fun τ : ℍ ↦ c * Function.Periodic.qParam width τ ^ n) =
      fun τ : ℍ ↦ ((n : ℂ) / (width : ℂ)) ^ order * c *
        Function.Periodic.qParam width τ ^ n := by
  induction order with
  | zero => simp
  | succ order ih =>
      rw [Function.iterate_succ_apply', ih,
        normalizedDerivOfComplex_const_mul_qParam_zpow hwidth]
      funext τ
      simp only [pow_succ]
      ring

/-- After `order` normalized derivatives, the integrated coefficient of every nonzero Laurent
mode recovers the original coefficient. -/
theorem iterate_normalizedDerivOfComplex_weakEichlerLaurentPrimitiveCoeff
    {width : ℝ} (hwidth : width ≠ 0) (order : ℕ) (a : ℤ → ℂ) {n : ℤ} (hn : n ≠ 0) :
    (Derivative.normalizedDerivOfComplex^[order])
        (fun τ : ℍ ↦ weakEichlerLaurentPrimitiveCoeff order width a n *
          Function.Periodic.qParam width τ ^ n) =
      fun τ : ℍ ↦ a n * Function.Periodic.qParam width τ ^ n := by
  rw [iterate_normalizedDerivOfComplex_const_mul_qParam_zpow hwidth,
    weakEichlerLaurentPrimitiveCoeff_of_ne_zero order width a hn]
  funext τ
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hw : (width : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwidth
  have hcancel : ((n : ℂ) / (width : ℂ)) ^ order *
      ((width : ℂ) / (n : ℂ)) ^ order = 1 := by
    rw [← mul_pow]
    field_simp [hn', hw]
    exact one_pow order
  rw [← mul_assoc, hcancel, one_mul]

/-- One normalized derivative lowers the integration order of every nonzero Laurent mode. -/
theorem normalizedDerivOfComplex_weakEichlerLaurentPrimitiveCoeff_succ
    {width : ℝ} (hwidth : width ≠ 0) (order : ℕ) (a : ℤ → ℂ) {n : ℤ} (hn : n ≠ 0) :
    Derivative.normalizedDerivOfComplex
        (fun τ : ℍ ↦ weakEichlerLaurentPrimitiveCoeff (order + 1) width a n *
          Function.Periodic.qParam width τ ^ n) =
      fun τ : ℍ ↦ weakEichlerLaurentPrimitiveCoeff order width a n *
        Function.Periodic.qParam width τ ^ n := by
  rw [normalizedDerivOfComplex_const_mul_qParam_zpow hwidth,
    weakEichlerLaurentPrimitiveCoeff_of_ne_zero (order + 1) width a hn,
    weakEichlerLaurentPrimitiveCoeff_of_ne_zero order width a hn]
  funext τ
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hw : (width : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwidth
  simp only [pow_succ]
  field_simp [hn', hw]

/-- The finite negative-mode part of an integrated Laurent expansion with lower support bound
`lower`. -/
def weakEichlerLaurentPrimitivePolarPart
    (order : ℕ) (width : ℝ) (a : ℤ → ℂ) (lower : ℤ) (τ : ℍ) : ℂ :=
  ∑ n ∈ Finset.Icc lower (-1), weakEichlerLaurentPrimitiveCoeff order width a n *
    Function.Periodic.qParam width τ ^ n

/-- One normalized derivative lowers the integration order of the complete finite polar part. -/
theorem normalizedDerivOfComplex_weakEichlerLaurentPrimitivePolarPart_succ
    {width : ℝ} (hwidth : width ≠ 0) (order : ℕ) (a : ℤ → ℂ) (lower : ℤ) :
    Derivative.normalizedDerivOfComplex
        (weakEichlerLaurentPrimitivePolarPart (order + 1) width a lower) =
      weakEichlerLaurentPrimitivePolarPart order width a lower := by
  unfold weakEichlerLaurentPrimitivePolarPart
  have hsource :
      (fun τ : ℍ ↦ ∑ n ∈ Finset.Icc lower (-1),
        weakEichlerLaurentPrimitiveCoeff (order + 1) width a n *
          Function.Periodic.qParam width τ ^ n) =
        ∑ n ∈ Finset.Icc lower (-1), fun τ : ℍ ↦
          weakEichlerLaurentPrimitiveCoeff (order + 1) width a n *
            Function.Periodic.qParam width τ ^ n := by
    funext τ
    simp only [Finset.sum_apply]
  have htarget :
      (fun τ : ℍ ↦ ∑ n ∈ Finset.Icc lower (-1),
        weakEichlerLaurentPrimitiveCoeff order width a n *
          Function.Periodic.qParam width τ ^ n) =
        ∑ n ∈ Finset.Icc lower (-1), fun τ : ℍ ↦
          weakEichlerLaurentPrimitiveCoeff order width a n *
            Function.Periodic.qParam width τ ^ n := by
    funext τ
    simp only [Finset.sum_apply]
  rw [hsource, htarget]
  rw [normalizedDerivOfComplex_finset_sum _ _ fun n _ ↦
    mdifferentiable_const_mul_qParam_zpow width
      (weakEichlerLaurentPrimitiveCoeff (order + 1) width a n) n]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : n ≠ 0 := by
    have hnle := (Finset.mem_Icc.mp hn).2
    omega
  exact normalizedDerivOfComplex_weakEichlerLaurentPrimitiveCoeff_succ
    hwidth order a hn0

private theorem mdifferentiable_weakEichlerLaurentPrimitivePolarPart
    (order : ℕ) (width : ℝ) (a : ℤ → ℂ) (lower : ℤ) :
    MDiff (weakEichlerLaurentPrimitivePolarPart order width a lower) := by
  unfold weakEichlerLaurentPrimitivePolarPart
  rw [show (fun τ : ℍ ↦ ∑ n ∈ Finset.Icc lower (-1),
      weakEichlerLaurentPrimitiveCoeff order width a n *
        Function.Periodic.qParam width τ ^ n) =
      ∑ n ∈ Finset.Icc lower (-1), fun τ : ℍ ↦
        weakEichlerLaurentPrimitiveCoeff order width a n *
          Function.Periodic.qParam width τ ^ n by
    funext τ
    simp only [Finset.sum_apply]]
  exact MDifferentiable.sum fun n _ ↦
    mdifferentiable_const_mul_qParam_zpow width
      (weakEichlerLaurentPrimitiveCoeff order width a n) n

/-- The complex-plane representative of the positive Laurent tail.  Its analytic statements below
are restricted to a sufficiently high half-plane on which the series normally converges. -/
def weakEichlerLaurentPrimitivePosTailComplex
    (order : ℕ) (width : ℝ) (a : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, weakEichlerLaurentPrimitiveCoeff order width a (n + 1) *
    Function.Periodic.qParam width z ^ (n + 1 : ℤ)

/-- A single integrated positive Laurent mode has the expected ordinary complex derivative. -/
theorem hasDerivAt_weakEichlerLaurentPrimitiveCoeff_succ
    {width : ℝ} (hwidth : width ≠ 0) (order : ℕ) (a : ℤ → ℂ) (n : ℕ) (z : ℂ) :
    HasDerivAt
      (fun w : ℂ ↦ weakEichlerLaurentPrimitiveCoeff (order + 1) width a ((n : ℤ) + 1) *
        Function.Periodic.qParam width w ^ ((n : ℤ) + 1))
      ((2 * Real.pi * Complex.I) *
        weakEichlerLaurentPrimitiveCoeff order width a ((n : ℤ) + 1) *
        Function.Periodic.qParam width z ^ ((n : ℤ) + 1)) z := by
  have hn : (n : ℤ) + 1 ≠ 0 := by omega
  have hq := TauCeti.Periodic.hasDerivAt_qParam width z
  have hpow := (hasDerivAt_zpow ((n : ℤ) + 1)
    (Function.Periodic.qParam width z)
    (Or.inl (Function.Periodic.qParam_ne_zero _))).comp z hq
  have hterm := hpow.const_mul
    (weakEichlerLaurentPrimitiveCoeff (order + 1) width a ((n : ℤ) + 1))
  simp only [Function.comp_apply] at hterm
  convert hterm using 1
  rw [weakEichlerLaurentPrimitiveCoeff_of_ne_zero (order + 1) width a hn,
    weakEichlerLaurentPrimitiveCoeff_of_ne_zero order width a hn]
  have hn' : (((n : ℤ) + 1 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hn
  have hw : (width : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwidth
  have hq0 : Function.Periodic.qParam width z ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hpowadd : Function.Periodic.qParam width z ^ ((n : ℤ) + 1 - 1) *
      Function.Periodic.qParam width z =
      Function.Periodic.qParam width z ^ ((n : ℤ) + 1) := by
    rw [← zpow_add_one₀ hq0]
    congr 1
    omega
  simp only [pow_succ]
  field_simp [hn', hw, hq0]
  calc
    a ((n : ℤ) + 1) * Function.Periodic.qParam width z ^ ((n : ℤ) + 1) =
        a ((n : ℤ) + 1) *
          (Function.Periodic.qParam width z ^ ((n : ℤ) + 1 - 1) *
            Function.Periodic.qParam width z) := congrArg _ hpowadd.symm
    _ = a ((n : ℤ) + 1) * Function.Periodic.qParam width z ^ ((n : ℤ) + 1 - 1) *
        Function.Periodic.qParam width z := by ring

/-- The nonconstant Laurent-mode tail of the normalized primitive. -/
def weakEichlerLaurentPrimitiveTail
    (order : ℕ) (width : ℝ) (a : ℤ → ℂ) (τ : ℍ) : ℂ :=
  ∑' n : ℤ, weakEichlerLaurentPrimitiveCoeff order width a n *
    Function.Periodic.qParam width τ ^ n

/-- The integrated nonconstant Laurent tail remains periodic with the cusp width.  This includes
the finitely many negative modes: no polar term is discarded. -/
theorem weakEichlerLaurentPrimitiveTail_vadd
    (order : ℕ) (width : ℝ) (a : ℤ → ℂ) (τ : ℍ) :
    weakEichlerLaurentPrimitiveTail order width a (width +ᵥ τ) =
      weakEichlerLaurentPrimitiveTail order width a τ := by
  unfold weakEichlerLaurentPrimitiveTail
  congr 1
  funext n
  congr 2
  rw [UpperHalfPlane.coe_vadd, add_comm]
  exact TauCeti.Periodic.periodic_qParam width (τ : ℂ)

/-- The complete expected cusp model: constant-mode polynomial, all nonzero Laurent modes, and
the integration polynomial. -/
def weakEichlerLaurentPrimitiveModel
    (order : ℕ) (width : ℝ) (a : ℤ → ℂ) (Q : ℂ[X]) (τ : ℍ) : ℂ :=
  weakEichlerConstantModePrimitive order (a 0) τ +
    weakEichlerLaurentPrimitiveTail order width a τ + Q.eval (τ : ℂ)

/-- The exact parabolic period of the cusp model.  Only the constant-mode and integration
polynomials contribute; the entire nonzero Laurent tail, including its polar part, cancels. -/
theorem weakEichlerLaurentPrimitiveModel_vadd_sub
    (order : ℕ) (width : ℝ) (a : ℤ → ℂ) (Q : ℂ[X]) (τ : ℍ) :
    weakEichlerLaurentPrimitiveModel order width a Q (width +ᵥ τ) -
        weakEichlerLaurentPrimitiveModel order width a Q τ =
      weakEichlerConstantModePrimitive order (a 0) (width +ᵥ τ) -
          weakEichlerConstantModePrimitive order (a 0) τ +
        (Q.eval ((width +ᵥ τ : ℍ) : ℂ) - Q.eval (τ : ℂ)) := by
  rw [weakEichlerLaurentPrimitiveModel, weakEichlerLaurentPrimitiveModel,
    weakEichlerLaurentPrimitiveTail_vadd]
  ring

/-- In weight two (`order = 1`), the constant Laurent coefficient contributes the exact
parabolic period `a₀ · 2πi · width`. -/
theorem weakEichlerConstantModePrimitive_one_vadd_sub
    (width : ℝ) (a₀ : ℂ) (τ : ℍ) :
    weakEichlerConstantModePrimitive 1 a₀ (width +ᵥ τ) -
        weakEichlerConstantModePrimitive 1 a₀ τ =
      a₀ * (2 * Real.pi * Complex.I * (width : ℂ)) := by
  simp only [weakEichlerConstantModePrimitive, pow_one, Nat.factorial_one,
    UpperHalfPlane.coe_vadd]
  push_cast
  ring

/-- The actual Laurent coefficient of a weak form in the scaling coordinate of a cusp. -/
def weakEichlerCuspCoefficient (Γ : Subgroup SL(2, ℤ)) (weight : ℤ) (f : ℍ → ℂ)
    (g : SL(2, ℤ)) (n : ℤ) : ℂ :=
  (UpperHalfPlane.laurentQExpansion Γ.strictLevel (f ∣[weight] g)).coeff n

/-- At every cusp, the coefficients of a weak form vanish below some integral bound.  Thus the
Laurent primitive retains a finite (rather than discarded) negative part. -/
theorem exists_forall_weakEichlerCuspCoefficient_eq_zero_of_lt
    (Γ : Subgroup SL(2, ℤ)) (weight : ℤ) (f : ℍ → ℂ) (g : SL(2, ℤ)) :
    ∃ lower : ℤ, ∀ n < lower, weakEichlerCuspCoefficient Γ weight f g n = 0 := by
  obtain ⟨m, hm⟩ := UpperHalfPlane.exists_neg_le_meromorphicOrderAt_cuspFunction
    Γ.strictLevel (f ∣[weight] g)
  refine ⟨-(m : ℤ), fun n hn ↦ ?_⟩
  exact UpperHalfPlane.laurentQExpansion_coeff_eq_zero_of_lt_neg hm hn

/-- The native Laurent expansion at every cusp is genuinely convergent sufficiently high in the
upper half-plane. -/
theorem IsWeakForm.eventually_hasSum_weakEichlerCuspExpansion
    {Γ : Subgroup SL(2, ℤ)} {weight : ℤ} {f : ℍ → ℂ} [Γ.FiniteIndex]
    (hf : IsWeakForm Γ weight f) (g : SL(2, ℤ)) :
    ∀ᶠ τ : ℍ in atImInfty,
      HasSum (fun n : ℤ ↦ weakEichlerCuspCoefficient Γ weight f g n *
        Function.Periodic.qParam Γ.strictLevel τ ^ n) ((f ∣[weight] g) τ) := by
  simpa only [weakEichlerCuspCoefficient] using
    UpperHalfPlane.hasSum_laurentQExpansion (by exact_mod_cast Γ.strictLevel_pos)
      (periodic_slash_comp_ofComplex hf.slash_eq g) (hf.meromorphicAt_cuspFunction_slash g)

/-- The normalization factor used to integrate a nonzero Laurent mode is uniformly bounded in
the mode.  This is the elementary majorization that lets absolute convergence of the native
Laurent expansion pass to its normalized primitive without discarding the polar part. -/
private theorem norm_weakEichlerLaurentPrimitiveTerm_le
    {order : ℕ} (width : ℝ) (a : ℤ → ℂ) (q : ℂ) (n : ℤ) :
    ‖weakEichlerLaurentPrimitiveCoeff order width a n * q ^ n‖ ≤
      (max |width| 1) ^ order * ‖a n * q ^ n‖ := by
  by_cases hn : n = 0
  · subst n
    simp
  · rw [weakEichlerLaurentPrimitiveCoeff_of_ne_zero order width a hn]
    simp only [norm_mul, norm_pow]
    rw [mul_assoc]
    gcongr
    rw [norm_div, Complex.norm_real, Complex.norm_intCast, Real.norm_eq_abs]
    exact (div_le_self (abs_nonneg width) (by exact_mod_cast Int.one_le_abs hn)).trans
      (le_max_left |width| 1)

/-- Absolute convergence of a Laurent expansion at a point passes to the complete nonconstant
normalized-primitive tail at that point.  The finite negative part remains in the integer-indexed
sum; only the zero mode is separated into its required polynomial primitive. -/
theorem summable_weakEichlerLaurentPrimitiveTail_of_summable
    {order : ℕ} (width : ℝ) (a : ℤ → ℂ) (q : ℂ)
    (hs : Summable (fun n : ℤ ↦ a n * q ^ n)) :
    Summable (fun n : ℤ ↦ weakEichlerLaurentPrimitiveCoeff order width a n * q ^ n) := by
  exact Summable.of_norm_bounded (hs.norm.mul_left ((max |width| 1) ^ order))
    (norm_weakEichlerLaurentPrimitiveTerm_le width a q)

/-- At every cusp of a native weak form, the complete normalized-primitive Laurent tail is
absolutely convergent sufficiently high in the upper half-plane. -/
theorem IsWeakForm.eventually_summable_weakEichlerLaurentPrimitiveTail
    {Γ : Subgroup SL(2, ℤ)} {weight : ℤ} {f : ℍ → ℂ} [Γ.FiniteIndex]
    (hf : IsWeakForm Γ weight f) (order : ℕ) (g : SL(2, ℤ)) :
    ∀ᶠ τ : ℍ in atImInfty,
      Summable (fun n : ℤ ↦
        weakEichlerLaurentPrimitiveCoeff order Γ.strictLevel
            (weakEichlerCuspCoefficient Γ weight f g) n *
          Function.Periodic.qParam Γ.strictLevel τ ^ n) := by
  filter_upwards [hf.eventually_hasSum_weakEichlerCuspExpansion g] with τ hτ
  exact summable_weakEichlerLaurentPrimitiveTail_of_summable
    _ _ _ hτ.summable

/-- The positive part of the integrated Laurent tail is normally convergent on some closed upper
half-plane.  The omitted negative part is finite by
`exists_forall_weakEichlerCuspCoefficient_eq_zero_of_lt`, so it causes no local-normal-convergence
issue and is retained separately in the complete integer-indexed tail. -/
theorem IsWeakForm.exists_summable_norm_bound_weakEichlerLaurentPrimitiveTail_pos
    {Γ : Subgroup SL(2, ℤ)} {weight : ℤ} {f : ℍ → ℂ} [Γ.FiniteIndex]
    (hf : IsWeakForm Γ weight f) (order : ℕ) (g : SL(2, ℤ)) :
    ∃ A : ℝ, ∃ B : ℕ → ℝ, Summable B ∧
      ∀ n : ℕ, ∀ τ : ℍ, A ≤ τ.im →
        ‖weakEichlerLaurentPrimitiveCoeff order Γ.strictLevel
              (weakEichlerCuspCoefficient Γ weight f g) (n + 1) *
            Function.Periodic.qParam Γ.strictLevel τ ^ (n + 1 : ℤ)‖ ≤ B n := by
  obtain ⟨τ₀, hτ₀⟩ := (hf.eventually_hasSum_weakEichlerCuspExpansion g).exists
  let C : ℝ := (max |(Γ.strictLevel : ℝ)| 1) ^ order
  let B : ℕ → ℝ := fun n ↦ C *
    ‖weakEichlerCuspCoefficient Γ weight f g (n + 1) *
      Function.Periodic.qParam Γ.strictLevel τ₀ ^ (n + 1 : ℤ)‖
  have hinj : Function.Injective (fun n : ℕ ↦ ((n + 1 : ℕ) : ℤ)) := by
    intro m n hmn
    exact Nat.add_right_cancel (Int.ofNat_inj.mp hmn)
  have hB : Summable B := by
    exact (hτ₀.summable.comp_injective hinj).norm.mul_left C
  refine ⟨τ₀.im, B, hB, fun n τ hτ ↦ ?_⟩
  have hwidth : (0 : ℝ) < Γ.strictLevel := by exact_mod_cast Γ.strictLevel_pos
  have hq : ‖Function.Periodic.qParam Γ.strictLevel τ‖ ≤
      ‖Function.Periodic.qParam Γ.strictLevel τ₀‖ := by
    simpa only [Function.Periodic.norm_qParam, UpperHalfPlane.coe_im] using
      (TauCeti.Periodic.norm_qParam_le_iff hwidth τ₀.im (τ : ℂ)).mpr hτ
  refine (norm_weakEichlerLaurentPrimitiveTerm_le (Γ.strictLevel : ℝ)
    (weakEichlerCuspCoefficient Γ weight f g) _ (n + 1)).trans ?_
  dsimp only [B, C]
  simp only [norm_mul, norm_zpow]
  gcongr
  exact pow_le_pow_left₀ (norm_nonneg _) hq (n + 1)

/-- The strictly positive-mode part of the normalized-primitive Laurent tail. -/
def weakEichlerLaurentPrimitivePosTail
    (order : ℕ) (width : ℝ) (a : ℤ → ℂ) (τ : ℍ) : ℂ :=
  ∑' n : ℕ, weakEichlerLaurentPrimitiveCoeff order width a (n + 1) *
    Function.Periodic.qParam width τ ^ (n + 1 : ℤ)

private theorem weakEichlerLaurentPrimitiveTail_eq_polarPart_add_posTail_of_le_neg_one
    {order : ℕ} {width : ℝ} {a : ℤ → ℂ} {lower : ℤ} (hlower : lower ≤ -1)
    (ha : ∀ n < lower, a n = 0) (τ : ℍ)
    (hs : Summable (fun n : ℤ ↦ weakEichlerLaurentPrimitiveCoeff order width a n *
      Function.Periodic.qParam width τ ^ n)) :
    weakEichlerLaurentPrimitiveTail order width a τ =
      weakEichlerLaurentPrimitivePolarPart order width a lower τ +
        weakEichlerLaurentPrimitivePosTail order width a τ := by
  let t : ℤ → ℂ := fun n ↦ weakEichlerLaurentPrimitiveCoeff order width a n *
    Function.Periodic.qParam width τ ^ n
  have ht : Summable t := by simpa only [t] using hs
  have hnat : Summable (fun n : ℕ ↦ t n) := ht.comp_injective Int.ofNat_injective
  have hneg : Summable (fun n : ℕ ↦ t (-(n + 1))) :=
    ht.comp_injective (by
      intro m n h
      apply Int.ofNat_injective
      exact add_right_cancel (neg_injective h))
  have hnat_eq : (∑' n : ℕ, t n) = weakEichlerLaurentPrimitivePosTail order width a τ := by
    rw [hnat.tsum_eq_zero_add]
    simp [t, weakEichlerLaurentPrimitivePosTail]
  have hneg_eq : (∑' n : ℕ, t (-(n + 1))) =
      weakEichlerLaurentPrimitivePolarPart order width a lower τ := by
    rw [tsum_eq_sum (s := Finset.range (-lower).toNat)]
    · unfold weakEichlerLaurentPrimitivePolarPart
      refine Finset.sum_bij (fun n _ ↦ -((n : ℤ) + 1)) ?_ ?_ ?_ ?_
      · intro n hn
        have hnlt : n < (-lower).toNat := Finset.mem_range.mp hn
        have hnonneg : 0 ≤ -lower := by omega
        have hcast : ((-lower).toNat : ℤ) = -lower := Int.toNat_of_nonneg hnonneg
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        omega
      · intro n hn
        have hnmem := Finset.mem_Icc.mp hn
        let m : ℕ := (-n - 1).toNat
        have hmnonneg : 0 ≤ -n - 1 := by omega
        have hmcast : (m : ℤ) = -n - 1 := by
          exact Int.toNat_of_nonneg hmnonneg
        have hlneg : 0 ≤ -lower := by omega
        have hlcast : ((-lower).toNat : ℤ) = -lower := Int.toNat_of_nonneg hlneg
        refine ⟨m, Finset.mem_range.mpr ?_, ?_⟩
        · omega
        · omega
      · intro n hn
        rfl
    · intro n hn
      have hnle : (-lower).toNat ≤ n := by
        simp only [Finset.mem_range] at hn
        omega
      have hnonneg : 0 ≤ -lower := by omega
      have hcast : ((-lower).toNat : ℤ) = -lower := Int.toNat_of_nonneg hnonneg
      have hlt : -((n : ℤ) + 1) < lower := by omega
      have hzero : weakEichlerLaurentPrimitiveCoeff order width a (-((n : ℤ) + 1)) = 0 :=
        weakEichlerLaurentPrimitiveCoeff_eq_zero_of_lt ha hlt
      dsimp only [t]
      rw [hzero, zero_mul]
  unfold weakEichlerLaurentPrimitiveTail
  rw [tsum_of_nat_of_neg_add_one hnat hneg, hnat_eq, hneg_eq, add_comm]

/-- When the Laurent coefficients vanish below `lower`, the complete nonconstant tail is exactly
the finite polar part plus the positive tail.  This includes the degenerate case `0 ≤ lower`, in
which both the polar interval and every negative summand vanish. -/
theorem weakEichlerLaurentPrimitiveTail_eq_polarPart_add_posTail
    {order : ℕ} {width : ℝ} {a : ℤ → ℂ} {lower : ℤ}
    (ha : ∀ n < lower, a n = 0) (τ : ℍ)
    (hs : Summable (fun n : ℤ ↦ weakEichlerLaurentPrimitiveCoeff order width a n *
      Function.Periodic.qParam width τ ^ n)) :
    weakEichlerLaurentPrimitiveTail order width a τ =
      weakEichlerLaurentPrimitivePolarPart order width a lower τ +
        weakEichlerLaurentPrimitivePosTail order width a τ := by
  by_cases hlower : lower ≤ -1
  · exact weakEichlerLaurentPrimitiveTail_eq_polarPart_add_posTail_of_le_neg_one
      hlower ha τ hs
  have hlower0 : 0 ≤ lower := by omega
  let t : ℤ → ℂ := fun n ↦ weakEichlerLaurentPrimitiveCoeff order width a n *
    Function.Periodic.qParam width τ ^ n
  have ht : Summable t := by simpa only [t] using hs
  have hnat : Summable (fun n : ℕ ↦ t n) := ht.comp_injective Int.ofNat_injective
  have hneg : Summable (fun n : ℕ ↦ t (-(n + 1))) :=
    ht.comp_injective (by
      intro m n h
      apply Int.ofNat_injective
      exact add_right_cancel (neg_injective h))
  have hnat_eq : (∑' n : ℕ, t n) = weakEichlerLaurentPrimitivePosTail order width a τ := by
    rw [hnat.tsum_eq_zero_add]
    simp [t, weakEichlerLaurentPrimitivePosTail]
  have hneg_zero : (fun n : ℕ ↦ t (-(n + 1))) = fun _ ↦ (0 : ℂ) := by
    funext n
    dsimp only [t]
    have hlt : -((n : ℤ) + 1) < lower := by omega
    rw [weakEichlerLaurentPrimitiveCoeff_eq_zero_of_lt ha hlt, zero_mul]
  have hpolar_zero : weakEichlerLaurentPrimitivePolarPart order width a lower τ = 0 := by
    unfold weakEichlerLaurentPrimitivePolarPart
    simp [Finset.Icc_eq_empty, hlower]
  unfold weakEichlerLaurentPrimitiveTail
  rw [tsum_of_nat_of_neg_add_one hnat hneg, hnat_eq, hneg_zero, tsum_zero,
    hpolar_zero, zero_add, add_zero]

/-- The analytic split form of the cusp primitive: its finite polar part and normally convergent
positive tail are explicit, while the zero mode and integration polynomial remain separate. -/
@[expose] def weakEichlerLaurentPrimitiveSplitModel
    (order : ℕ) (width : ℝ) (a : ℤ → ℂ) (lower : ℤ) (Q : ℂ[X]) (τ : ℍ) : ℂ :=
  weakEichlerConstantModePrimitive order (a 0) τ +
    weakEichlerLaurentPrimitivePolarPart order width a lower τ +
    weakEichlerLaurentPrimitivePosTail order width a τ + Q.eval (τ : ℂ)

/-- The exact translation defect of the analytic split model.  Both its finite polar part and
its positive tail are periodic term by term; only the zero mode and `Q` contribute. -/
theorem weakEichlerLaurentPrimitiveSplitModel_vadd_sub
    (order : ℕ) (width : ℝ) (a : ℤ → ℂ) (lower : ℤ) (Q : ℂ[X]) (τ : ℍ) :
    weakEichlerLaurentPrimitiveSplitModel order width a lower Q (width +ᵥ τ) -
        weakEichlerLaurentPrimitiveSplitModel order width a lower Q τ =
      weakEichlerConstantModePrimitive order (a 0) (width +ᵥ τ) -
          weakEichlerConstantModePrimitive order (a 0) τ +
        (Q.eval ((width +ᵥ τ : ℍ) : ℂ) - Q.eval (τ : ℂ)) := by
  have hpolar : weakEichlerLaurentPrimitivePolarPart order width a lower (width +ᵥ τ) =
      weakEichlerLaurentPrimitivePolarPart order width a lower τ := by
    unfold weakEichlerLaurentPrimitivePolarPart
    apply Finset.sum_congr rfl
    intro n hn
    congr 2
    rw [UpperHalfPlane.coe_vadd, add_comm]
    exact TauCeti.Periodic.periodic_qParam width (τ : ℂ)
  have hpos : weakEichlerLaurentPrimitivePosTail order width a (width +ᵥ τ) =
      weakEichlerLaurentPrimitivePosTail order width a τ := by
    unfold weakEichlerLaurentPrimitivePosTail
    congr 1
    funext n
    congr 2
    rw [UpperHalfPlane.coe_vadd, add_comm]
    exact TauCeti.Periodic.periodic_qParam width (τ : ℂ)
  rw [weakEichlerLaurentPrimitiveSplitModel, weakEichlerLaurentPrimitiveSplitModel,
    hpolar, hpos]
  ring

/-- Wherever the bilateral Laurent series is summable and has the stated lower support bound, the
integer-indexed cusp model is exactly its analytic split form. -/
theorem weakEichlerLaurentPrimitiveModel_eq_splitModel
    {order : ℕ} {width : ℝ} {a : ℤ → ℂ} {lower : ℤ} (Q : ℂ[X])
    (ha : ∀ n < lower, a n = 0) (τ : ℍ)
    (hs : Summable (fun n : ℤ ↦ weakEichlerLaurentPrimitiveCoeff order width a n *
      Function.Periodic.qParam width τ ^ n)) :
    weakEichlerLaurentPrimitiveModel order width a Q τ =
      weakEichlerLaurentPrimitiveSplitModel order width a lower Q τ := by
  rw [weakEichlerLaurentPrimitiveModel, weakEichlerLaurentPrimitiveSplitModel,
    weakEichlerLaurentPrimitiveTail_eq_polarPart_add_posTail ha τ hs]
  ring

/-- At every cusp, the order-zero Laurent primitive model is the actual slashed weak form on a
sufficiently high half-plane.  The constant coefficient is supplied by the separate zero-mode
term, while the bilateral tail contributes exactly the nonzero coefficients. -/
theorem IsWeakForm.eventually_weakEichlerLaurentPrimitiveModel_zero_eq
    {Γ : Subgroup SL(2, ℤ)} {weight : ℤ} {f : ℍ → ℂ} [Γ.FiniteIndex]
    (hf : IsWeakForm Γ weight f) (g : SL(2, ℤ)) :
    ∀ᶠ τ : ℍ in atImInfty,
      weakEichlerLaurentPrimitiveModel 0 Γ.strictLevel
          (weakEichlerCuspCoefficient Γ weight f g) 0 τ =
        (f ∣[weight] g) τ := by
  filter_upwards [hf.eventually_hasSum_weakEichlerCuspExpansion g] with τ hτ
  let a : ℤ → ℂ := weakEichlerCuspCoefficient Γ weight f g
  let q : ℂ := Function.Periodic.qParam Γ.strictLevel τ
  have hs : Summable (fun n : ℤ ↦ a n * q ^ n) := hτ.summable
  have htail : weakEichlerLaurentPrimitiveTail 0 Γ.strictLevel a τ =
      ∑' n : ℤ, if n = 0 then 0 else a n * q ^ n := by
    unfold weakEichlerLaurentPrimitiveTail
    apply tsum_congr
    intro n
    by_cases hn : n = 0 <;>
      simp [weakEichlerLaurentPrimitiveCoeff, hn, q]
  calc
    weakEichlerLaurentPrimitiveModel 0 Γ.strictLevel a 0 τ =
        a 0 + ∑' n : ℤ, if n = 0 then 0 else a n * q ^ n := by
      rw [weakEichlerLaurentPrimitiveModel, htail]
      simp [weakEichlerConstantModePrimitive]
    _ = ∑' n : ℤ, a n * q ^ n := by
      simpa using (hs.tsum_eq_add_tsum_ite (0 : ℤ)).symm
    _ = (f ∣[weight] g) τ := by simpa only [a, q] using hτ.tsum_eq

/-- On some sufficiently high complex half-plane, the normally convergent positive tail may be
differentiated term by term.  The derivative lowers its integration order by one. -/
theorem IsWeakForm.exists_hasDerivAt_weakEichlerLaurentPrimitivePosTailComplex
    {Γ : Subgroup SL(2, ℤ)} {weight : ℤ} {f : ℍ → ℂ} [Γ.FiniteIndex]
    (hf : IsWeakForm Γ weight f) (order : ℕ) (g : SL(2, ℤ)) :
    ∃ A : ℝ, ∀ z : ℂ, A < z.im →
      HasDerivAt
        (weakEichlerLaurentPrimitivePosTailComplex (order + 1) Γ.strictLevel
          (weakEichlerCuspCoefficient Γ weight f g))
        ((2 * Real.pi * Complex.I) *
          weakEichlerLaurentPrimitivePosTailComplex order Γ.strictLevel
            (weakEichlerCuspCoefficient Γ weight f g) z) z := by
  obtain ⟨A₀, B₀, hB₀, hbound₀⟩ :=
    hf.exists_summable_norm_bound_weakEichlerLaurentPrimitiveTail_pos (order + 1) g
  obtain ⟨A₁, B₁, hB₁, hbound₁⟩ :=
    hf.exists_summable_norm_bound_weakEichlerLaurentPrimitiveTail_pos order g
  let A := max 0 (max A₀ A₁)
  let z₀ : ℂ := (A + 1) * Complex.I
  have hz₀ : A < z₀.im := by simp [z₀]
  have hA₀ : A₀ ≤ z₀.im := le_trans (le_max_left A₀ A₁)
    (le_trans (le_max_right 0 (max A₀ A₁)) (le_of_lt hz₀))
  let τ₀ : ℍ := ⟨z₀, lt_of_le_of_lt (le_max_left 0 (max A₀ A₁)) hz₀⟩
  have hsum₀ : Summable (fun n : ℕ ↦
      weakEichlerLaurentPrimitiveCoeff (order + 1) Γ.strictLevel
          (weakEichlerCuspCoefficient Γ weight f g) ((n : ℤ) + 1) *
        Function.Periodic.qParam Γ.strictLevel z₀ ^ ((n : ℤ) + 1)) := by
    apply Summable.of_norm_bounded hB₀
    intro n
    simpa [τ₀, z₀, Nat.cast_add, Nat.cast_one] using hbound₀ n τ₀ hA₀
  refine ⟨A, fun z hz ↦ ?_⟩
  have hzpos : 0 < z.im := lt_of_le_of_lt (le_max_left 0 (max A₀ A₁)) hz
  let τ : ℍ := ⟨z, hzpos⟩
  have hA₁ : A₁ ≤ τ.im := le_trans (le_max_right A₀ A₁)
    (le_trans (le_max_right 0 (max A₀ A₁)) (le_of_lt hz))
  let U : ℕ → ℝ := fun n ↦ ‖(2 * Real.pi * Complex.I : ℂ)‖ * B₁ n
  have hU : Summable U := hB₁.mul_left _
  have hder := hasDerivAt_tsum_of_isPreconnected
    (α := ℕ) (u := U) (t := {y : ℂ | A < y.im}) (y₀ := z₀) (y := z)
    (g := fun n y ↦ weakEichlerLaurentPrimitiveCoeff (order + 1) Γ.strictLevel
      (weakEichlerCuspCoefficient Γ weight f g) ((n : ℤ) + 1) *
        Function.Periodic.qParam Γ.strictLevel y ^ ((n : ℤ) + 1))
    (g' := fun n y ↦ (2 * Real.pi * Complex.I) *
      (weakEichlerLaurentPrimitiveCoeff order Γ.strictLevel
        (weakEichlerCuspCoefficient Γ weight f g) ((n : ℤ) + 1) *
          Function.Periodic.qParam Γ.strictLevel y ^ ((n : ℤ) + 1)))
    hU (isOpen_lt continuous_const Complex.continuous_im)
      (convex_halfSpace_im_gt A).isPreconnected
    (fun n y _ ↦ by
      simpa only [mul_assoc] using hasDerivAt_weakEichlerLaurentPrimitiveCoeff_succ
        (ne_of_gt (by exact_mod_cast Γ.strictLevel_pos)) order
        (weakEichlerCuspCoefficient Γ weight f g) n y)
    (by
      intro n y hy
      dsimp only [U]; rw [norm_mul]
      gcongr
      let υ : ℍ := ⟨y, lt_of_le_of_lt (le_max_left 0 (max A₀ A₁)) hy⟩
      simpa [υ, Nat.cast_add, Nat.cast_one] using hbound₁ n υ
        (le_trans (le_max_right A₀ A₁)
          (le_trans (le_max_right 0 (max A₀ A₁)) (le_of_lt hy))))
    hz₀ hsum₀ hz
  unfold weakEichlerLaurentPrimitivePosTailComplex
  simpa only [weakEichlerLaurentPrimitivePosTailComplex, tsum_mul_left, mul_assoc] using hder

private theorem weakEichlerLaurentPrimitivePosTail_comp_ofComplex_eventuallyEq
    (order : ℕ) (width : ℝ) (a : ℤ → ℂ) (τ : ℍ) :
    weakEichlerLaurentPrimitivePosTail order width a ∘ UpperHalfPlane.ofComplex
      =ᶠ[nhds (τ : ℂ)] weakEichlerLaurentPrimitivePosTailComplex order width a := by
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.coe_im_pos] with z hz
  simp only [Function.comp_apply, weakEichlerLaurentPrimitivePosTail,
    weakEichlerLaurentPrimitivePosTailComplex,
    UpperHalfPlane.ofComplex_apply_of_im_pos hz]

/-- Sufficiently high in every cusp, one normalized derivative lowers the positive-tail
integration order. -/
theorem IsWeakForm.exists_normalizedDerivOfComplex_weakEichlerLaurentPrimitivePosTail_succ
    {Γ : Subgroup SL(2, ℤ)} {weight : ℤ} {f : ℍ → ℂ} [Γ.FiniteIndex]
    (hf : IsWeakForm Γ weight f) (order : ℕ) (g : SL(2, ℤ)) :
    ∃ A : ℝ, ∀ τ : ℍ, A < τ.im →
      Derivative.normalizedDerivOfComplex
          (weakEichlerLaurentPrimitivePosTail (order + 1) Γ.strictLevel
            (weakEichlerCuspCoefficient Γ weight f g)) τ =
        weakEichlerLaurentPrimitivePosTail order Γ.strictLevel
          (weakEichlerCuspCoefficient Γ weight f g) τ := by
  obtain ⟨A, hA⟩ :=
    hf.exists_hasDerivAt_weakEichlerLaurentPrimitivePosTailComplex order g
  refine ⟨A, fun τ hτ ↦ ?_⟩
  rw [Derivative.normalizedDerivOfComplex]
  have hder := (hA (τ : ℂ) hτ).congr_of_eventuallyEq
    (weakEichlerLaurentPrimitivePosTail_comp_ofComplex_eventuallyEq
      (order + 1) Γ.strictLevel (weakEichlerCuspCoefficient Γ weight f g) τ)
  rw [hder.deriv]
  have htwo : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  field_simp [htwo]
  simp [weakEichlerLaurentPrimitivePosTail,
    weakEichlerLaurentPrimitivePosTailComplex]

private theorem normalizedDerivOfComplex_add_apply
    {F G : ℍ → ℂ} {τ : ℍ}
    (hF : DifferentiableAt ℂ (F ∘ UpperHalfPlane.ofComplex) (τ : ℂ))
    (hG : DifferentiableAt ℂ (G ∘ UpperHalfPlane.ofComplex) (τ : ℂ)) :
    Derivative.normalizedDerivOfComplex (F + G) τ =
      Derivative.normalizedDerivOfComplex F τ +
        Derivative.normalizedDerivOfComplex G τ := by
  simp only [Derivative.normalizedDerivOfComplex]
  rw [show (F + G) ∘ UpperHalfPlane.ofComplex =
      F ∘ UpperHalfPlane.ofComplex + G ∘ UpperHalfPlane.ofComplex from rfl,
    deriv_add hF hG, mul_add]

/-- Sufficiently high in every cusp, one normalized derivative lowers the order of the complete
analytic split model.  This combines the global finite and polynomial terms with the positive
tail only on its genuine half-plane of normal convergence. -/
theorem IsWeakForm.exists_normalizedDerivOfComplex_weakEichlerLaurentPrimitiveSplitModel_succ
    {Γ : Subgroup SL(2, ℤ)} {weight : ℤ} {f : ℍ → ℂ} [Γ.FiniteIndex]
    (hf : IsWeakForm Γ weight f) (order : ℕ) (g : SL(2, ℤ))
    (lower : ℤ) (Q : ℂ[X]) :
    ∃ A : ℝ, ∀ τ : ℍ, A < τ.im →
      Derivative.normalizedDerivOfComplex
          (weakEichlerLaurentPrimitiveSplitModel (order + 1) Γ.strictLevel
            (weakEichlerCuspCoefficient Γ weight f g) lower Q) τ =
        weakEichlerLaurentPrimitiveSplitModel order Γ.strictLevel
          (weakEichlerCuspCoefficient Γ weight f g) lower
            (normalizedPolynomialDerivative Q) τ := by
  obtain ⟨A, hA⟩ :=
    hf.exists_hasDerivAt_weakEichlerLaurentPrimitivePosTailComplex order g
  refine ⟨A, fun τ hτ ↦ ?_⟩
  let a : ℤ → ℂ := weakEichlerCuspCoefficient Γ weight f g
  let C : ℍ → ℂ := weakEichlerConstantModePrimitive (order + 1) (a 0)
  let P : ℍ → ℂ :=
    weakEichlerLaurentPrimitivePolarPart (order + 1) Γ.strictLevel a lower
  let T : ℍ → ℂ := weakEichlerLaurentPrimitivePosTail (order + 1) Γ.strictLevel a
  let R : ℍ → ℂ := fun z ↦ Q.eval (z : ℂ)
  have hC : MDiff C := by
    rw [show C = fun z : ℍ ↦
      (weakEichlerConstantModePolynomial (order + 1) (a 0)).eval (z : ℂ) by
        exact (weakEichlerConstantModePolynomial_eval (order + 1) (a 0)).symm]
    exact Polynomial.mdifferentiable_eval_upperHalfPlane _
  have hP : MDiff P :=
    mdifferentiable_weakEichlerLaurentPrimitivePolarPart _ _ _ _
  have hR : MDiff R := Polynomial.mdifferentiable_eval_upperHalfPlane Q
  have hTder : HasDerivAt (T ∘ UpperHalfPlane.ofComplex)
      ((2 * Real.pi * Complex.I) *
        weakEichlerLaurentPrimitivePosTail order Γ.strictLevel a τ) (τ : ℂ) := by
    exact (hA (τ : ℂ) hτ).congr_of_eventuallyEq
      (weakEichlerLaurentPrimitivePosTail_comp_ofComplex_eventuallyEq
        (order + 1) Γ.strictLevel a τ)
  have hCP : MDiff (C + P) := hC.add hP
  have hCPat := UpperHalfPlane.mdifferentiableAt_iff.mp (hCP τ)
  have hTat : DifferentiableAt ℂ (T ∘ UpperHalfPlane.ofComplex) (τ : ℂ) :=
    hTder.differentiableAt
  have hRat := UpperHalfPlane.mdifferentiableAt_iff.mp (hR τ)
  have hCPTat : DifferentiableAt ℂ (((C + P) + T) ∘ UpperHalfPlane.ofComplex) (τ : ℂ) := by
    rw [show ((C + P) + T) ∘ UpperHalfPlane.ofComplex =
      (C + P) ∘ UpperHalfPlane.ofComplex + T ∘ UpperHalfPlane.ofComplex from rfl]
    exact hCPat.add hTat
  change Derivative.normalizedDerivOfComplex (((C + P) + T) + R) τ = _
  rw [normalizedDerivOfComplex_add_apply hCPTat hRat,
    normalizedDerivOfComplex_add_apply (F := C + P) (G := T) hCPat hTat,
    Derivative.normalizedDerivOfComplex_add C P hC hP,
    normalizedDerivOfComplex_weakEichlerConstantModePrimitive_succ,
    normalizedDerivOfComplex_weakEichlerLaurentPrimitivePolarPart_succ
      (ne_of_gt (by exact_mod_cast Γ.strictLevel_pos)),
    normalizedDerivOfComplex_polynomialEval_eq]
  rw [Derivative.normalizedDerivOfComplex, hTder.deriv]
  field_simp [Complex.two_pi_I_ne_zero]
  rfl

/-- Every positive-order analytic split model is genuinely holomorphic on some sufficiently high
half-plane.  This is a local statement: no global convergence of the positive tail is asserted. -/
theorem IsWeakForm.exists_mdifferentiableAt_weakEichlerLaurentPrimitiveSplitModel
    {Γ : Subgroup SL(2, ℤ)} {weight : ℤ} {f : ℍ → ℂ} [Γ.FiniteIndex]
    (hf : IsWeakForm Γ weight f) (order : ℕ) (g : SL(2, ℤ))
    (lower : ℤ) (Q : ℂ[X]) :
    ∃ A : ℝ, ∀ τ : ℍ, A < τ.im →
      MDiffAt (weakEichlerLaurentPrimitiveSplitModel (order + 1) Γ.strictLevel
        (weakEichlerCuspCoefficient Γ weight f g) lower Q) τ := by
  obtain ⟨A, hA⟩ :=
    hf.exists_hasDerivAt_weakEichlerLaurentPrimitivePosTailComplex order g
  refine ⟨A, fun τ hτ ↦ ?_⟩
  let a : ℤ → ℂ := weakEichlerCuspCoefficient Γ weight f g
  have hC : MDiff (weakEichlerConstantModePrimitive (order + 1) (a 0)) := by
    rw [← weakEichlerConstantModePolynomial_eval]
    exact Polynomial.mdifferentiable_eval_upperHalfPlane _
  have hP : MDiff
      (weakEichlerLaurentPrimitivePolarPart (order + 1) Γ.strictLevel a lower) :=
    mdifferentiable_weakEichlerLaurentPrimitivePolarPart _ _ _ _
  have hT : MDiffAt (weakEichlerLaurentPrimitivePosTail (order + 1) Γ.strictLevel a) τ := by
    apply UpperHalfPlane.mdifferentiableAt_iff.mpr
    exact ((hA (τ : ℂ) hτ).congr_of_eventuallyEq
      (weakEichlerLaurentPrimitivePosTail_comp_ofComplex_eventuallyEq
        (order + 1) Γ.strictLevel a τ)).differentiableAt
  have hQ : MDiff (fun z : ℍ ↦ Q.eval (z : ℂ)) :=
    Polynomial.mdifferentiable_eval_upperHalfPlane Q
  unfold weakEichlerLaurentPrimitiveSplitModel
  exact (((hC τ).add (hP τ)).add hT).add (hQ τ)

private theorem eventuallyEq_normalizedDerivOfComplex_atImInfty
    {F G : ℍ → ℂ} (hFG : F =ᶠ[atImInfty] G) :
    Derivative.normalizedDerivOfComplex F =ᶠ[atImInfty]
      Derivative.normalizedDerivOfComplex G := by
  obtain ⟨A, hA⟩ := (atImInfty_mem {τ | F τ = G τ}).mp hFG
  apply (atImInfty_mem _).mpr
  refine ⟨A + 1, fun τ hτ ↦ ?_⟩
  change (2 * Real.pi * Complex.I)⁻¹ * deriv (F ∘ UpperHalfPlane.ofComplex) (τ : ℂ) =
    (2 * Real.pi * Complex.I)⁻¹ * deriv (G ∘ UpperHalfPlane.ofComplex) (τ : ℂ)
  congr 1
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.coe_im_pos,
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (show A < (τ : ℂ).im by simpa using lt_of_lt_of_le (lt_add_one A) hτ)]
      with z hzpos hz
  have hzEq := hA ⟨z, hzpos⟩ (le_of_lt hz)
  change F ⟨z, hzpos⟩ = G ⟨z, hzpos⟩ at hzEq
  simpa only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hzpos] using hzEq

private theorem eventuallyEq_iterate_normalizedDerivOfComplex_atImInfty
    {F G : ℍ → ℂ} (hFG : F =ᶠ[atImInfty] G) : ∀ n,
    (Derivative.normalizedDerivOfComplex^[n]) F =ᶠ[atImInfty]
      (Derivative.normalizedDerivOfComplex^[n]) G
  | 0 => hFG
  | n + 1 => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact eventuallyEq_normalizedDerivOfComplex_atImInfty
        (eventuallyEq_iterate_normalizedDerivOfComplex_atImInfty hFG n)

private theorem eventually_mdifferentiableAt_of_eventuallyEq_atImInfty
    {F G : ℍ → ℂ} (hFG : F =ᶠ[atImInfty] G)
    (hG : ∀ᶠ τ : ℍ in atImInfty, MDiffAt G τ) :
    ∀ᶠ τ : ℍ in atImInfty, MDiffAt F τ := by
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp hFG
  obtain ⟨B, hB⟩ := (atImInfty_mem _).mp hG
  apply (atImInfty_mem _).mpr
  refine ⟨max A B + 1, fun τ hτ ↦ ?_⟩
  have hτA : A < τ.im := lt_of_le_of_lt (le_max_left A B) (lt_of_lt_of_le
    (lt_add_one (max A B)) hτ)
  have hτB : B ≤ τ.im := (le_max_right A B).trans (le_trans (le_add_of_nonneg_right zero_le_one) hτ)
  refine (hB τ hτB).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const UpperHalfPlane.continuous_im).mem_nhds hτA]
    with z hz
  exact hA z (le_of_lt hz)

/-- Differentiating an integrated split model `j` times removes exactly `j` integrations on a
sufficiently high half-plane. -/
private theorem IsWeakForm.eventually_iterate_normalizedDerivOfComplex_splitModel_add
    {Γ : Subgroup SL(2, ℤ)} {weight : ℤ} {f : ℍ → ℂ} [Γ.FiniteIndex]
    (hf : IsWeakForm Γ weight f) (remaining : ℕ) (g : SL(2, ℤ)) (lower : ℤ) :
    ∀ j (Q : ℂ[X]),
      (Derivative.normalizedDerivOfComplex^[j])
          (weakEichlerLaurentPrimitiveSplitModel (remaining + j) Γ.strictLevel
            (weakEichlerCuspCoefficient Γ weight f g) lower Q) =ᶠ[atImInfty]
        weakEichlerLaurentPrimitiveSplitModel remaining Γ.strictLevel
          (weakEichlerCuspCoefficient Γ weight f g) lower
            ((normalizedPolynomialDerivative^[j]) Q)
  | 0, _ => Filter.EventuallyEq.rfl
  | j + 1, Q => by
      obtain ⟨A, hA⟩ :=
        hf.exists_normalizedDerivOfComplex_weakEichlerLaurentPrimitiveSplitModel_succ
          (remaining + j) g lower Q
      have hstep : Derivative.normalizedDerivOfComplex
          (weakEichlerLaurentPrimitiveSplitModel (remaining + (j + 1)) Γ.strictLevel
            (weakEichlerCuspCoefficient Γ weight f g) lower Q) =ᶠ[atImInfty]
          weakEichlerLaurentPrimitiveSplitModel (remaining + j) Γ.strictLevel
            (weakEichlerCuspCoefficient Γ weight f g) lower
              (normalizedPolynomialDerivative Q) := by
        apply (atImInfty_mem _).mpr
        refine ⟨A + 1, fun τ hτ ↦ ?_⟩
        change Derivative.normalizedDerivOfComplex
            (weakEichlerLaurentPrimitiveSplitModel (remaining + (j + 1)) Γ.strictLevel
              (weakEichlerCuspCoefficient Γ weight f g) lower Q) τ =
          weakEichlerLaurentPrimitiveSplitModel (remaining + j) Γ.strictLevel
            (weakEichlerCuspCoefficient Γ weight f g) lower
              (normalizedPolynomialDerivative Q) τ
        simpa only [Nat.add_assoc] using hA τ (lt_of_lt_of_le (lt_add_one A) hτ)
      rw [Function.iterate_succ_apply]
      refine (eventuallyEq_iterate_normalizedDerivOfComplex_atImInfty hstep j).trans ?_
      have hpoly : (normalizedPolynomialDerivative^[j]) (normalizedPolynomialDerivative Q) =
          normalizedPolynomialDerivative ((normalizedPolynomialDerivative^[j]) Q) := by
        rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
      rw [Function.iterate_succ_apply']
      simpa only [hpoly] using hf.eventually_iterate_normalizedDerivOfComplex_splitModel_add
        remaining g lower j (normalizedPolynomialDerivative Q)

private theorem eventuallyEq_iterate_normalizedDerivOfComplex_sub_of_eventually_mdifferentiableAt
    {F G : ℍ → ℂ} {order : ℕ} (hF : MDiff F)
    (hG : ∀ᶠ τ : ℍ in atImInfty, ∀ j ≤ order,
      MDiffAt ((Derivative.normalizedDerivOfComplex^[j]) G) τ) :
    ∀ j, j ≤ order →
      (Derivative.normalizedDerivOfComplex^[j]) (F - G) =ᶠ[atImInfty]
        (Derivative.normalizedDerivOfComplex^[j]) F -
          (Derivative.normalizedDerivOfComplex^[j]) G
  | 0, _ => Filter.EventuallyEq.rfl
  | j + 1, hjle => by
      have hjle' : j ≤ order := Nat.le_trans (Nat.le_succ j) hjle
      have hprev :=
        eventuallyEq_iterate_normalizedDerivOfComplex_sub_of_eventually_mdifferentiableAt
          hF hG j hjle'
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      refine (eventuallyEq_normalizedDerivOfComplex_atImInfty hprev).trans ?_
      filter_upwards [hG] with τ hGτ
      have hFj : MDiff ((Derivative.normalizedDerivOfComplex^[j]) F) :=
        iterate_normalizedDerivOfComplex_mdifferentiable hF j
      have hFc := UpperHalfPlane.mdifferentiableAt_iff.mp (hFj τ)
      have hGc := UpperHalfPlane.mdifferentiableAt_iff.mp (hGτ j hjle')
      simp only [Derivative.normalizedDerivOfComplex, Pi.sub_apply]
      rw [show (((Derivative.normalizedDerivOfComplex^[j]) F -
          (Derivative.normalizedDerivOfComplex^[j]) G) ∘ UpperHalfPlane.ofComplex) =
        ((Derivative.normalizedDerivOfComplex^[j]) F ∘ UpperHalfPlane.ofComplex) -
          ((Derivative.normalizedDerivOfComplex^[j]) G ∘ UpperHalfPlane.ofComplex) from rfl,
        deriv_sub hFc hGc, mul_sub]
/-- A function that is holomorphic to the required finite order sufficiently high and whose top
normalized derivative vanishes there agrees, on a smaller high half-plane, with its normalized
Taylor polynomial. -/
private theorem eqOn_top_iterate_on_highHalfPlane
    {F G : ℍ → ℂ} {order : ℕ} {A B : ℝ} (hB0 : 0 ≤ B) (hBA : A ≤ B)
    (hF : ∀ z : ℍ, A ≤ z.im → (Derivative.normalizedDerivOfComplex^[order]) F z = 0)
    (hG : (Derivative.normalizedDerivOfComplex^[order]) G = 0) :
    {z : ℂ | B < z.im}.EqOn
      (((Derivative.normalizedDerivOfComplex^[order]) F) ∘ UpperHalfPlane.ofComplex)
      (((Derivative.normalizedDerivOfComplex^[order]) G) ∘ UpperHalfPlane.ofComplex) := by
  intro z hz
  have hzpos : 0 < z.im := lt_of_le_of_lt hB0 hz
  have hzOf : UpperHalfPlane.ofComplex z = (⟨z, hzpos⟩ : ℍ) := by
    apply UpperHalfPlane.ext
    simp only [UpperHalfPlane.ofComplex_apply_of_im_pos hzpos]
  simp only [Function.comp_apply]
  rw [hG, Pi.zero_apply, hzOf]
  exact hF ⟨z, hzpos⟩ (hBA.trans (le_of_lt hz))
private theorem eqOn_iterate_pred_of_eqOn_succ
    {F G : ℍ → ℂ} {order d : ℕ} {A B : ℝ} {τ₀ : ℍ}
    (hd : d + 1 ≤ order) (hB0 : 0 ≤ B) (hBA : A ≤ B) (hτ₀ : B < τ₀.im)
    (hF : ∀ z : ℍ, A ≤ z.im → ∀ j < order,
      MDiffAt ((Derivative.normalizedDerivOfComplex^[j]) F) z)
    (hG : ∀ j, MDiff ((Derivative.normalizedDerivOfComplex^[j]) G))
    (hjet : ∀ j < order, (Derivative.normalizedDerivOfComplex^[j]) F τ₀ =
      (Derivative.normalizedDerivOfComplex^[j]) G τ₀)
    (ih : {z : ℂ | B < z.im}.EqOn
      (((Derivative.normalizedDerivOfComplex^[order - d]) F) ∘ UpperHalfPlane.ofComplex)
      (((Derivative.normalizedDerivOfComplex^[order - d]) G) ∘ UpperHalfPlane.ofComplex)) :
    {z : ℂ | B < z.im}.EqOn
      (((Derivative.normalizedDerivOfComplex^[order - (d + 1)]) F) ∘
        UpperHalfPlane.ofComplex)
      (((Derivative.normalizedDerivOfComplex^[order - (d + 1)]) G) ∘
        UpperHalfPlane.ofComplex) := by
  let j := order - (d + 1)
  have hjsucc : j + 1 = order - d := by omega
  have hjlt : j < order := by omega
  have hleft : DifferentiableOn ℂ
      (((Derivative.normalizedDerivOfComplex^[j]) F) ∘ UpperHalfPlane.ofComplex)
      {z : ℂ | B < z.im} := by
    intro z hz
    have hzpos : 0 < z.im := lt_of_le_of_lt hB0 hz
    exact (UpperHalfPlane.mdifferentiableAt_iff.mp
      (hF ⟨z, hzpos⟩ (hBA.trans (le_of_lt hz)) j hjlt)).differentiableWithinAt
  have hright : DifferentiableOn ℂ
      (((Derivative.normalizedDerivOfComplex^[j]) G) ∘ UpperHalfPlane.ofComplex)
      {z : ℂ | B < z.im} := fun z hz ↦ (UpperHalfPlane.mdifferentiableAt_iff.mp
    (hG j ⟨z, lt_of_le_of_lt hB0 hz⟩)).differentiableWithinAt
  have hderiv : {z : ℂ | B < z.im}.EqOn
      (deriv (((Derivative.normalizedDerivOfComplex^[j]) F) ∘ UpperHalfPlane.ofComplex))
      (deriv (((Derivative.normalizedDerivOfComplex^[j]) G) ∘ UpperHalfPlane.ofComplex)) := by
    intro z hz
    have hzpos : 0 < z.im := lt_of_le_of_lt hB0 hz
    have hDj := ih hz
    rw [← hjsucc] at hDj
    simp only [Function.comp_apply, Function.iterate_succ_apply'] at hDj
    rw [Derivative.normalizedDerivOfComplex, Derivative.normalizedDerivOfComplex,
      UpperHalfPlane.ofComplex_apply_of_im_pos hzpos] at hDj
    exact mul_left_cancel₀ (inv_ne_zero Complex.two_pi_I_ne_zero) hDj
  simpa only [j, Function.comp_apply, UpperHalfPlane.ofComplex_apply] using
    (isOpen_lt continuous_const Complex.continuous_im).eqOn_of_deriv_eq
      (convex_halfSpace_im_gt B).isPreconnected hleft hright hderiv
      (show (τ₀ : ℂ) ∈ {z : ℂ | B < z.im} from hτ₀)
      (by simpa only [Function.comp_apply, UpperHalfPlane.ofComplex_apply] using hjet j hjlt)

private theorem eventuallyEq_normalizedTaylorPolynomial_of_iterate_eq_zero
    {F : ℍ → ℂ} (order : ℕ)
    (hdiff : ∀ᶠ τ : ℍ in atImInfty, ∀ j < order,
      MDiffAt ((Derivative.normalizedDerivOfComplex^[j]) F) τ)
    (hzero : (Derivative.normalizedDerivOfComplex^[order]) F =ᶠ[atImInfty] 0) :
    ∃ τ₀ : ℍ, F =ᶠ[atImInfty]
      fun τ ↦ (normalizedTaylorPolynomial order τ₀ F).eval (τ : ℂ) := by
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp (hdiff.and hzero)
  let B : ℝ := max A 0
  let z₀ : ℂ := (B + 1) * Complex.I
  let τ₀ : ℍ := ⟨z₀, by simp [z₀]; linarith [le_max_right A 0]⟩
  let U : Set ℂ := {z | B < z.im}
  let p : ℂ[X] := normalizedTaylorPolynomial order τ₀ F
  let pfun : ℍ → ℂ := fun τ ↦ p.eval (τ : ℂ)
  have hB0 : 0 ≤ B := le_max_right A 0
  have hBA : A ≤ B := le_max_left A 0
  have hpdeg : p.degree < order := normalizedTaylorPolynomial_degree_lt order τ₀ F
  have hptop : (Derivative.normalizedDerivOfComplex^[order]) pfun = 0 := by
    rw [show pfun = (fun τ : ℍ ↦ p.eval (τ : ℂ)) from rfl,
      iterate_normalizedDerivOfComplex_polynomialEval,
      iterate_normalizedPolynomialDerivative_eq_zero_of_degree_lt hpdeg]
    funext τ
    simp only [Polynomial.eval_zero, Pi.zero_apply]
  have hEq : ∀ d ≤ order, U.EqOn
      (((Derivative.normalizedDerivOfComplex^[order - d]) F) ∘
        UpperHalfPlane.ofComplex)
      (((Derivative.normalizedDerivOfComplex^[order - d]) pfun) ∘
        UpperHalfPlane.ofComplex) := by
    intro d hd
    induction d with
    | zero => simpa only [Nat.sub_zero] using
        eqOn_top_iterate_on_highHalfPlane hB0 hBA (fun z hz ↦ (hA z hz).2) hptop
    | succ d ih =>
        have ih' := ih (Nat.le_trans (Nat.le_succ d) hd)
        apply eqOn_iterate_pred_of_eqOn_succ (τ₀ := τ₀) hd hB0 hBA
          (by simpa [τ₀, z₀] using lt_add_one B)
          (fun z hz ↦ (hA z hz).1)
          (fun j ↦ iterate_normalizedDerivOfComplex_mdifferentiable
            (Polynomial.mdifferentiable_eval_upperHalfPlane p) j) ?_ ih'
        intro j hj
        rw [iterate_normalizedDerivOfComplex_polynomialEval]
        exact (normalizedTaylorPolynomial_jet hj τ₀ F).symm
  refine ⟨τ₀, (atImInfty_mem _).mpr ⟨B + 1, fun τ hτ ↦ ?_⟩⟩
  change F τ = (normalizedTaylorPolynomial order τ₀ F).eval (τ : ℂ)
  have hfinal := hEq order (Nat.le_refl order) (show (τ : ℂ) ∈ U by
    simpa [U] using lt_of_lt_of_le (lt_add_one B) hτ)
  have hτOf : UpperHalfPlane.ofComplex (τ : ℂ) = τ := by
    apply UpperHalfPlane.ext <;> simp only [UpperHalfPlane.ofComplex_apply_of_im_pos τ.coe_im_pos]
  simp only [Nat.sub_self, Function.iterate_zero_apply, Function.comp_apply] at hfinal
  rw [hτOf] at hfinal <;> simpa only [pfun, p] using hfinal

/-- Iterating normalized differentiation on the all-cusp split model recovers its order-zero
model sufficiently high.  The polynomial ambiguity is differentiated formally at each step. -/
theorem IsWeakForm.eventually_iterate_normalizedDerivOfComplex_splitModel
    {Γ : Subgroup SL(2, ℤ)} {weight : ℤ} {f : ℍ → ℂ} [Γ.FiniteIndex]
    (hf : IsWeakForm Γ weight f) (g : SL(2, ℤ)) (lower : ℤ) (Q : ℂ[X]) : ∀ order,
    (Derivative.normalizedDerivOfComplex^[order])
        (weakEichlerLaurentPrimitiveSplitModel order Γ.strictLevel
          (weakEichlerCuspCoefficient Γ weight f g) lower Q) =ᶠ[atImInfty]
      weakEichlerLaurentPrimitiveSplitModel 0 Γ.strictLevel
        (weakEichlerCuspCoefficient Γ weight f g) lower
          ((normalizedPolynomialDerivative^[order]) Q)
  | 0 => Filter.EventuallyEq.rfl
  | order + 1 => by
      obtain ⟨A, hA⟩ :=
        hf.exists_normalizedDerivOfComplex_weakEichlerLaurentPrimitiveSplitModel_succ
          order g lower Q
      have hstep : Derivative.normalizedDerivOfComplex
          (weakEichlerLaurentPrimitiveSplitModel (order + 1) Γ.strictLevel
            (weakEichlerCuspCoefficient Γ weight f g) lower Q) =ᶠ[atImInfty]
          weakEichlerLaurentPrimitiveSplitModel order Γ.strictLevel
            (weakEichlerCuspCoefficient Γ weight f g) lower
              (normalizedPolynomialDerivative Q) :=
        (atImInfty_mem _).mpr ⟨A + 1, fun τ hτ ↦ hA τ (lt_of_lt_of_le (lt_add_one A) hτ)⟩
      rw [Function.iterate_succ_apply]
      refine (eventuallyEq_iterate_normalizedDerivOfComplex_atImInfty hstep order).trans ?_
      simpa only [Function.iterate_succ_apply] using
        hf.eventually_iterate_normalizedDerivOfComplex_splitModel g lower
          (normalizedPolynomialDerivative Q) order
/-- If the integration polynomial has degree below the primitive order, the full cusp model has
the actual slashed weak form as its iterated normalized derivative sufficiently high. -/
theorem IsWeakForm.eventually_iterate_normalizedDerivOfComplex_splitModel_eq_slash
    {Γ : Subgroup SL(2, ℤ)} {weight : ℤ} {f : ℍ → ℂ} [Γ.FiniteIndex]
    (hf : IsWeakForm Γ weight f) (g : SL(2, ℤ)) (lower : ℤ)
    (ha : ∀ n < lower, weakEichlerCuspCoefficient Γ weight f g n = 0)
    {order : ℕ} {Q : ℂ[X]} (hQ : Q.degree < order) :
    (Derivative.normalizedDerivOfComplex^[order])
        (weakEichlerLaurentPrimitiveSplitModel order Γ.strictLevel
          (weakEichlerCuspCoefficient Γ weight f g) lower Q) =ᶠ[atImInfty]
      (f ∣[weight] g) := by
  have hQzero : (normalizedPolynomialDerivative^[order]) Q = 0 :=
    iterate_normalizedPolynomialDerivative_eq_zero_of_degree_lt hQ
  have hmodel := hf.eventually_iterate_normalizedDerivOfComplex_splitModel g lower Q order
  have hzero : weakEichlerLaurentPrimitiveSplitModel 0 Γ.strictLevel
      (weakEichlerCuspCoefficient Γ weight f g) lower
        ((normalizedPolynomialDerivative^[order]) Q) =ᶠ[atImInfty]
      weakEichlerLaurentPrimitiveModel 0 Γ.strictLevel
        (weakEichlerCuspCoefficient Γ weight f g) 0 := by
    filter_upwards [hf.eventually_summable_weakEichlerLaurentPrimitiveTail 0 g] with τ hτ
    rw [hQzero]
    exact (weakEichlerLaurentPrimitiveModel_eq_splitModel 0 ha τ hτ).symm
  exact hmodel.trans
    (hzero.trans (hf.eventually_weakEichlerLaurentPrimitiveModel_zero_eq g))
private theorem IsWeakForm.eventually_mdifferentiableAt_iterate_splitModel
    {Γ : Subgroup SL(2, ℤ)} {weight : ℤ} {f : ℍ → ℂ} [Γ.FiniteIndex]
    (hf : IsWeakForm Γ weight f) (g : SL(2, ℤ)) (lower : ℤ)
    (ha : ∀ n < lower, weakEichlerCuspCoefficient Γ weight f g n = 0)
    {order : ℕ} {Q : ℂ[X]} (hQ : Q.degree < order) :
    ∀ᶠ τ : ℍ in atImInfty, ∀ j ≤ order,
      MDiffAt ((Derivative.normalizedDerivOfComplex^[j])
        (weakEichlerLaurentPrimitiveSplitModel order Γ.strictLevel
          (weakEichlerCuspCoefficient Γ weight f g) lower Q)) τ := by
  have hj (j : ℕ) (hjle : j ≤ order) :
      ∀ᶠ τ : ℍ in atImInfty,
        MDiffAt ((Derivative.normalizedDerivOfComplex^[j])
          (weakEichlerLaurentPrimitiveSplitModel order Γ.strictLevel
            (weakEichlerCuspCoefficient Γ weight f g) lower Q)) τ := by
    let remaining := order - j
    by_cases hremaining : remaining = 0
    · have hjo : j = order := by omega
      subst j
      have heq := hf.eventually_iterate_normalizedDerivOfComplex_splitModel_eq_slash
        g lower ha hQ
      exact eventually_mdifferentiableAt_of_eventuallyEq_atImInfty heq
        (Filter.Eventually.of_forall fun τ ↦ (hf.mdifferentiable.slash weight g) τ)
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hremaining
      have hsum : remaining + j = order := Nat.sub_add_cancel hjle
      have heq := hf.eventually_iterate_normalizedDerivOfComplex_splitModel_add
        remaining g lower j Q
      rw [hsum] at heq
      obtain ⟨A, hA⟩ := hf.exists_mdifferentiableAt_weakEichlerLaurentPrimitiveSplitModel
        n g lower ((normalizedPolynomialDerivative^[j]) Q)
      have hmd : ∀ᶠ τ : ℍ in atImInfty,
          MDiffAt (weakEichlerLaurentPrimitiveSplitModel remaining Γ.strictLevel
            (weakEichlerCuspCoefficient Γ weight f g) lower
              ((normalizedPolynomialDerivative^[j]) Q)) τ := by
        apply (atImInfty_mem _).mpr
        refine ⟨A + 1, fun τ hτ ↦ ?_⟩
        rw [hn]
        exact hA τ (lt_of_lt_of_le (lt_add_one A) hτ)
      exact eventually_mdifferentiableAt_of_eventuallyEq_atImInfty heq hmd
  have hall := (Filter.eventually_all_finset (Finset.range (order + 1))).2
    (fun j hjmem ↦ hj j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hjmem)))
  filter_upwards [hall] with τ hτ
  exact fun j hjle ↦ hτ j (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hjle))
/-- A holomorphic `order`-fold primitive has the complete cusp Laurent model, up to a polynomial
of degree below `order`, on the genuine half-plane of normal convergence. -/
theorem IsWeakForm.exists_eventuallyEq_weakEichlerLaurentPrimitiveSplitModel
    {Γ : Subgroup SL(2, ℤ)} {weight : ℤ} {f F : ℍ → ℂ} [Γ.FiniteIndex]
    (hf : IsWeakForm Γ weight f) (hF : MDiff F) (g : SL(2, ℤ)) (lower : ℤ)
    (ha : ∀ n < lower, weakEichlerCuspCoefficient Γ weight f g n = 0)
    {order : ℕ}
    (hFtop : (Derivative.normalizedDerivOfComplex^[order]) F = f ∣[weight] g) :
    ∃ Q : ℂ[X], Q.degree < order ∧ F =ᶠ[atImInfty]
      weakEichlerLaurentPrimitiveSplitModel order Γ.strictLevel
        (weakEichlerCuspCoefficient Γ weight f g) lower Q := by
  let M : ℍ → ℂ := weakEichlerLaurentPrimitiveSplitModel order Γ.strictLevel
    (weakEichlerCuspCoefficient Γ weight f g) lower 0
  have hzeroDegree : (0 : ℂ[X]).degree < order := by simp
  have hMdiff : ∀ᶠ τ : ℍ in atImInfty, ∀ j ≤ order,
      MDiffAt ((Derivative.normalizedDerivOfComplex^[j]) M) τ := by
    simpa only [M] using hf.eventually_mdifferentiableAt_iterate_splitModel
      g lower ha hzeroDegree
  have hsub (j : ℕ) (hj : j ≤ order) : (Derivative.normalizedDerivOfComplex^[j])
      (F - M) =ᶠ[atImInfty]
        (Derivative.normalizedDerivOfComplex^[j]) F -
          (Derivative.normalizedDerivOfComplex^[j]) M :=
    eventuallyEq_iterate_normalizedDerivOfComplex_sub_of_eventually_mdifferentiableAt
      hF hMdiff j hj
  have hHdiff_j (j : ℕ) (hj : j ≤ order) : ∀ᶠ τ : ℍ in atImInfty,
      MDiffAt ((Derivative.normalizedDerivOfComplex^[j]) (F - M)) τ := by
    have hright : ∀ᶠ τ : ℍ in atImInfty, MDiffAt
        ((Derivative.normalizedDerivOfComplex^[j]) F -
          (Derivative.normalizedDerivOfComplex^[j]) M) τ := by
      filter_upwards [hMdiff] with τ hMτ
      exact (iterate_normalizedDerivOfComplex_mdifferentiable hF j τ).sub (hMτ j hj)
    exact eventually_mdifferentiableAt_of_eventuallyEq_atImInfty (hsub j hj) hright
  have hHdiff : ∀ᶠ τ : ℍ in atImInfty, ∀ j < order, MDiffAt
      ((Derivative.normalizedDerivOfComplex^[j]) (F - M)) τ := by
    have hall := (Filter.eventually_all_finset (Finset.range order)).2
      (fun j hjmem ↦ hHdiff_j j (Nat.le_of_lt (Finset.mem_range.mp hjmem)))
    filter_upwards [hall] with τ hτ
    exact fun j hj ↦ hτ j (Finset.mem_range.mpr hj)
  have hMtop := hf.eventually_iterate_normalizedDerivOfComplex_splitModel_eq_slash
    g lower ha hzeroDegree
  have hHtop : (Derivative.normalizedDerivOfComplex^[order]) (F - M) =ᶠ[atImInfty] 0 := by
    filter_upwards [hsub order (Nat.le_refl order), hMtop] with τ hsubτ hMτ
    change (Derivative.normalizedDerivOfComplex^[order]) (F - M) τ = (0 : ℂ)
    calc
      (Derivative.normalizedDerivOfComplex^[order]) (F - M) τ =
          (Derivative.normalizedDerivOfComplex^[order]) F τ -
            (Derivative.normalizedDerivOfComplex^[order]) M τ := hsubτ
      _ = (f ∣[weight] g) τ - (f ∣[weight] g) τ := by rw [hFtop, hMτ]
      _ = 0 := sub_self _
  obtain ⟨τ₁, hpoly⟩ := eventuallyEq_normalizedTaylorPolynomial_of_iterate_eq_zero
    order hHdiff hHtop
  let Q : ℂ[X] := normalizedTaylorPolynomial order τ₁ (F - M)
  refine ⟨Q, normalizedTaylorPolynomial_degree_lt order τ₁ (F - M), ?_⟩
  filter_upwards [hpoly] with τ hτ
  change F τ - M τ = Q.eval (τ : ℂ) at hτ
  rw [sub_eq_iff_eq_add] at hτ
  simpa only [M, Q, weakEichlerLaurentPrimitiveSplitModel, Polynomial.eval_zero, zero_add, add_zero,
    add_comm, add_left_comm, add_assoc] using hτ
/-- Consequently, the sum of the positive integrated Laurent modes is uniformly bounded on a
sufficiently high closed half-plane. -/
theorem IsWeakForm.exists_bound_tsum_weakEichlerLaurentPrimitiveTail_pos
    {Γ : Subgroup SL(2, ℤ)} {weight : ℤ} {f : ℍ → ℂ} [Γ.FiniteIndex]
    (hf : IsWeakForm Γ weight f) (order : ℕ) (g : SL(2, ℤ)) :
    ∃ A C : ℝ, ∀ τ : ℍ, A ≤ τ.im →
      ‖weakEichlerLaurentPrimitivePosTail order Γ.strictLevel
        (weakEichlerCuspCoefficient Γ weight f g) τ‖ ≤ C := by
  obtain ⟨A, B, hB, hbound⟩ :=
    hf.exists_summable_norm_bound_weakEichlerLaurentPrimitiveTail_pos order g
  refine ⟨A, ∑' n, B n, fun τ hτ ↦ ?_⟩
  let u : ℕ → ℂ := fun n ↦
    weakEichlerLaurentPrimitiveCoeff order Γ.strictLevel
        (weakEichlerCuspCoefficient Γ weight f g) (n + 1) *
      Function.Periodic.qParam Γ.strictLevel τ ^ (n + 1 : ℤ)
  have hu : Summable u := Summable.of_norm_bounded hB (fun n ↦ hbound n τ hτ)
  change ‖∑' n, u n‖ ≤ ∑' n, B n
  exact (norm_tsum_le_tsum_norm hu.norm).trans (hu.norm.tsum_le_tsum (fun n ↦ hbound n τ hτ) hB)

/-- The normally convergent positive Laurent tail is bounded at every cusp. -/
theorem IsWeakForm.isBigO_one_weakEichlerLaurentPrimitivePosTail
    {Γ : Subgroup SL(2, ℤ)} {weight : ℤ} {f : ℍ → ℂ} [Γ.FiniteIndex]
    (hf : IsWeakForm Γ weight f) (order : ℕ) (g : SL(2, ℤ)) :
    weakEichlerLaurentPrimitivePosTail order Γ.strictLevel
        (weakEichlerCuspCoefficient Γ weight f g) =O[atImInfty]
      fun _ : ℍ ↦ (1 : ℝ) := by
  obtain ⟨A, C, hC⟩ := hf.exists_bound_tsum_weakEichlerLaurentPrimitiveTail_pos order g
  refine Asymptotics.IsBigO.of_bound (max C 0)
    ((atImInfty_mem _).mpr ⟨A, fun τ hτ ↦ ?_⟩)
  show ‖weakEichlerLaurentPrimitivePosTail order Γ.strictLevel
      (weakEichlerCuspCoefficient Γ weight f g) τ‖ ≤
    max C 0 * ‖(1 : ℝ)‖
  simpa only [Real.norm_eq_abs, abs_one, mul_one] using
    (hC τ hτ).trans (le_max_left C 0)

/-- A single integrated Laurent mode has precisely the exponential growth dictated by its
integer exponent. -/
theorem isBigO_exp_weakEichlerLaurentPrimitiveCoeff
    (order : ℕ) (width : ℝ) (a : ℤ → ℂ) (n : ℤ) :
    (fun τ : ℍ ↦ weakEichlerLaurentPrimitiveCoeff order width a n *
      Function.Periodic.qParam width τ ^ n) =O[atImInfty]
        fun τ ↦ Real.exp (2 * Real.pi * ((-n : ℤ) : ℝ) * τ.im / width) := by
  refine Asymptotics.IsBigO.of_bound
    ‖weakEichlerLaurentPrimitiveCoeff order width a n‖
      (Filter.Eventually.of_forall fun τ ↦ ?_)
  have hq : ‖Function.Periodic.qParam width τ ^ n‖ =
      Real.exp (2 * Real.pi * ((-n : ℤ) : ℝ) * τ.im / width) := by
    rw [norm_zpow, Function.Periodic.norm_qParam]
    rw [← Real.rpow_intCast, ← Real.exp_mul]
    congr 1
    push_cast
    simp only [UpperHalfPlane.coe_im]
    ring
  rw [norm_mul, hq, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- The finitely many retained negative Laurent modes have one common exponential bound. -/
theorem isBigO_exp_weakEichlerLaurentPrimitivePolarPart
    (order : ℕ) {width : ℝ} (hwidth : 0 < width) (a : ℤ → ℂ) (lower : ℤ) :
    weakEichlerLaurentPrimitivePolarPart order width a lower =O[atImInfty]
      fun τ ↦ Real.exp
        (2 * Real.pi * ((max (-lower) 0 : ℤ) : ℝ) * τ.im / width) := by
  unfold weakEichlerLaurentPrimitivePolarPart
  refine Asymptotics.IsBigO.fun_sum fun n hn ↦ ?_
  have hnle : -n ≤ max (-lower) 0 := by
    have hnmem := Finset.mem_Icc.mp hn
    omega
  exact UpperHalfPlane.isBigO_exp_of_le hwidth.le (by exact_mod_cast hnle)
    (isBigO_exp_weakEichlerLaurentPrimitiveCoeff order width a n)

/-- On a bounded vertical strip, the polynomial primitive of the constant Laurent mode has
exponential growth.  No bound uniform in the real direction is asserted. -/
theorem isBigO_exp_strip_weakEichlerConstantModePrimitive
    (order : ℕ) (a₀ : ℂ) (a b : ℝ) :
    weakEichlerConstantModePrimitive order a₀
      =O[atImInfty ⊓ 𝓟 {τ : ℍ | τ.re ∈ Icc a b}] fun τ ↦ Real.exp τ.im := by
  let l := atImInfty ⊓ 𝓟 {τ : ℍ | τ.re ∈ Icc a b}
  have him : Tendsto (fun τ : ℍ ↦ τ.im) l atTop := tendsto_comap.mono_left inf_le_left
  have hpow := (UpperHalfPlane.isBigO_coe_im_strip a b).pow order
  have hexp := (isLittleO_pow_exp_pos_mul_atTop order one_pos).comp_tendsto him
  have hpowexp : (fun τ : ℍ ↦ (τ : ℂ) ^ order) =O[l] fun τ ↦ Real.exp τ.im :=
    (hpow.trans hexp.isBigO).congr_right fun _ ↦ by
      simp only [Function.comp_apply, one_mul]
  refine (hpowexp.const_mul_left
    (a₀ * (2 * Real.pi * Complex.I) ^ order / order.factorial)).congr_left fun τ ↦ ?_
  simp only [weakEichlerConstantModePrimitive, mul_pow]
  ring

end TauCeti

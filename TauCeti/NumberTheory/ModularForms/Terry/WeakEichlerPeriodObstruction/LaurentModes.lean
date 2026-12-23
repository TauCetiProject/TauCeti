/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.NumberTheory.ModularForms.Terry.WeakEichlerPeriodObstruction.Core

/-!
# Normalized integration of individual Laurent modes

This file develops the nonconstant-mode coefficients, normalized derivatives, and finite
polar sums used by the all-cusp Laurent models.
-/

public noncomputable section

open Asymptotics Filter Set UpperHalfPlane ModularForm Function Matrix.SpecialLinearGroup Polynomial
open scoped Manifold MatrixGroups ModularForm Derivative Polynomial

namespace TauCeti

/-- The coefficient obtained by taking an `order`-fold normalized primitive of a nonconstant
Laurent mode of width `width`.  The zero mode is deliberately removed: its primitive is the
separate polynomial for the constant Laurent mode. -/
@[expose] def weakEichlerLaurentPrimitiveCoeff
    (order : ℕ) (width : ℝ) (a : ℤ → ℂ) (n : ℤ) : ℂ :=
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
@[expose] def weakEichlerLaurentPrimitivePolarPart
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

end TauCeti

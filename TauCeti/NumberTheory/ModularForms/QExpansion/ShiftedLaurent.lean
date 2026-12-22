/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.Data.PNat.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cusp.Shift
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Complex.Periodic.Basic

/-!
# Shifted Laurent expansions and their derivatives

A shifted Laurent tail is an exponential series indexed from an integer lower bound.
We identify it with the complex-shift cusp pullback of its Laurent germ and differentiate
it term by term under a uniform summable majorant on an open set.
-/

public noncomputable section

open Complex Filter UpperHalfPlane
open scoped Manifold Topology

namespace TauCeti

/-- A shifted Laurent mode at an arbitrary integer exponent. -/
def shiftedLaurentMode (h : ℕ+) (r : ℂ) (a : ℤ → ℂ) (n : ℤ) (z : ℂ) : ℂ :=
  a n * exp (2 * Real.pi * I * (((n : ℂ) + r) / (h : ℂ)) * z)

/-- Pointwise evaluation of a shifted Laurent mode. -/
theorem shiftedLaurentMode_apply (h : ℕ+) (r : ℂ) (a : ℤ → ℂ) (n : ℤ) (z : ℂ) :
    shiftedLaurentMode h r a n z =
      a n * exp (2 * Real.pi * I * (((n : ℂ) + r) / (h : ℂ)) * z) := (rfl)

/-- The `j`-th term of a shifted Laurent tail with lower exponent `n₀`. -/
def shiftedLaurentTerm (h : ℕ+) (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  shiftedLaurentMode h r a (n₀ + j) z

/-- The tail indexing is the arbitrary shifted mode at `n₀ + j`. -/
theorem shiftedLaurentTerm_eq_mode (h : ℕ+) (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ)
    (j : ℕ) (z : ℂ) :
    shiftedLaurentTerm h r n₀ a j z = shiftedLaurentMode h r a (n₀ + j) z := (rfl)

/-- The actual analytic function represented by a shifted Laurent tail. -/
def shiftedLaurentSum (h : ℕ+) (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑' j : ℕ, shiftedLaurentTerm h r n₀ a j z

/-- The shifted Laurent sum expanded in its tail index. -/
theorem shiftedLaurentSum_apply (h : ℕ+) (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ) (z : ℂ) :
    shiftedLaurentSum h r n₀ a z = ∑' j : ℕ, shiftedLaurentTerm h r n₀ a j z := (rfl)

/-- The Laurent germ `∑ⱼ a (n₀ + j) q ^ (n₀ + j)` in the cusp coordinate `q`. -/
def laurentGerm (n₀ : ℤ) (a : ℤ → ℂ) (q : ℂ) : ℂ :=
  ∑' j : ℕ, a (n₀ + j) * q ^ (n₀ + j : ℤ)

/-- The Laurent germ expanded in its tail index. -/
theorem laurentGerm_apply (n₀ : ℤ) (a : ℤ → ℂ) (q : ℂ) :
    laurentGerm n₀ a q = ∑' j : ℕ, a (n₀ + j) * q ^ (n₀ + j : ℤ) := (rfl)

/-- Each shifted exponential is the complex shift times the corresponding integer Laurent mode. -/
theorem qParam_mul_laurentTerm (h : ℕ+) (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ) (j : ℕ) (z : ℂ) :
    Function.Periodic.qParam (h : ℝ) (r * z) *
        (a (n₀ + j) * Function.Periodic.qParam (h : ℝ) z ^ (n₀ + j : ℤ)) =
      shiftedLaurentTerm h r n₀ a j z := by
  rw [TauCeti.Periodic.qParam_zpow]
  rw [shiftedLaurentTerm_eq_mode, shiftedLaurentMode_apply]
  simp only [Function.Periodic.qParam]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The shifted sum is the complex-shift cusp pullback of the Laurent germ; no branch of a
fractional power of `q_h` is introduced. -/
theorem shiftedLaurentSum_eq_complexShiftCuspPullback (h : ℕ+) (r : ℂ) (n₀ : ℤ)
    (a : ℤ → ℂ) (z : ℂ) :
    shiftedLaurentSum h r n₀ a z =
      TauCeti.UpperHalfPlane.complexShiftCuspPullback (h : ℝ) r (laurentGerm n₀ a) z := by
  rw [shiftedLaurentSum, TauCeti.UpperHalfPlane.complexShiftCuspPullback_apply, laurentGerm,
    ← tsum_mul_left]
  exact tsum_congr fun j ↦ (qParam_mul_laurentTerm h r n₀ a j z).symm

/-- The shifted Laurent tail restricted to the upper half-plane. -/
def shiftedLaurentFunction (h : ℕ+) (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ) : ℍ → ℂ :=
  fun τ ↦ shiftedLaurentSum h r n₀ a τ

/-- Evaluation of the restricted shifted sum on the upper half-plane. -/
@[simp] theorem shiftedLaurentFunction_apply (h : ℕ+) (r : ℂ) (n₀ : ℤ)
    (a : ℤ → ℂ) (τ : ℍ) :
    shiftedLaurentFunction h r n₀ a τ = shiftedLaurentSum h r n₀ a τ := (rfl)

/-- Native normalized differentiation of the complex-shift cusp pullback on `ℍ`. -/
theorem normalizedDerivOfComplex_complexShiftCuspPullback (h : ℕ+) (r : ℂ) {g : ℂ → ℂ} (τ : ℍ)
    (hg : DifferentiableAt ℂ g (Function.Periodic.qParam (h : ℝ) τ)) :
    Derivative.normalizedDerivOfComplex
        (fun τ : ℍ ↦ TauCeti.UpperHalfPlane.complexShiftCuspPullback (h : ℝ) r g τ) τ =
      Function.Periodic.qParam (h : ℝ) (r * τ) *
        TauCeti.shiftedEulerOp r g (Function.Periodic.qParam (h : ℝ) τ) / (h : ℂ) := by
  have hcomp : ((fun τ : ℍ ↦ TauCeti.UpperHalfPlane.complexShiftCuspPullback (h : ℝ) r g τ) ∘
      UpperHalfPlane.ofComplex) =ᶠ[𝓝 (τ : ℂ)]
        TauCeti.UpperHalfPlane.complexShiftCuspPullback (h : ℝ) r g :=
    (UpperHalfPlane.eventuallyEq_coe_comp_ofComplex τ.im_pos).fun_comp _
  rw [Derivative.normalizedDerivOfComplex, hcomp.deriv_eq,
    (TauCeti.UpperHalfPlane.hasDerivAt_complexShiftCuspPullback (h : ℝ) r hg).deriv]
  rw [Complex.ofReal_natCast]
  field_simp [Complex.I_ne_zero, Real.pi_ne_zero, show (h : ℂ) ≠ 0 by positivity]

/-- The derivative of one shifted Laurent mode has its expected actual exponent. -/
theorem hasDerivAt_shiftedLaurentTerm (h : ℕ+) (r : ℂ) (n₀ : ℤ) (a : ℤ → ℂ)
    (j : ℕ) (z : ℂ) :
    HasDerivAt (shiftedLaurentTerm h r n₀ a j)
      (2 * Real.pi * I * (((n₀ + j : ℤ) : ℂ) + r) / (h : ℂ) *
        shiftedLaurentTerm h r n₀ a j z) z := by
  convert (((Complex.hasDerivAt_exp _).comp z
      (hasDerivAt_const_mul
        (2 * Real.pi * I * ((((n₀ + j : ℤ) : ℂ) + r) / (h : ℂ))))).const_mul
          (a (n₀ + j))) using 1
  · ext w
    simp only [shiftedLaurentTerm_eq_mode, shiftedLaurentMode_apply, Function.comp_apply]
  · simp only [shiftedLaurentTerm_eq_mode, shiftedLaurentMode_apply]
    ring

/-- A summable uniform majorant on an open set gives normal convergence and differentiability of
the actual shifted Laurent tail there. -/
theorem differentiableOn_shiftedLaurentSum_of_summable_norm (h : ℕ+) (r : ℂ) (n₀ : ℤ)
    (a : ℤ → ℂ) {U : Set ℂ} {u : ℕ → ℝ} (hu : Summable u) (hU : IsOpen U)
    (hmaj : ∀ j z, z ∈ U → ‖shiftedLaurentTerm h r n₀ a j z‖ ≤ u j) :
    DifferentiableOn ℂ (shiftedLaurentSum h r n₀ a) U := by
  apply Complex.differentiableOn_tsum_of_summable_norm hu _ hU hmaj
  exact fun j z _ ↦
    (hasDerivAt_shiftedLaurentTerm h r n₀ a j z).differentiableAt.differentiableWithinAt

/-- Termwise differentiation of the actual normally convergent shifted Laurent tail. -/
theorem hasSum_deriv_shiftedLaurentTerm_of_summable_norm (h : ℕ+) (r : ℂ) (n₀ : ℤ)
    (a : ℤ → ℂ) {U : Set ℂ} {u : ℕ → ℝ} (hu : Summable u) (hU : IsOpen U)
    (hmaj : ∀ j z, z ∈ U → ‖shiftedLaurentTerm h r n₀ a j z‖ ≤ u j) {z : ℂ}
    (hz : z ∈ U) :
    HasSum (fun (j : ℕ) ↦ 2 * Real.pi * I * (((n₀ + j : ℤ) : ℂ) + r) / (h : ℂ) *
      shiftedLaurentTerm h r n₀ a j z) (deriv (shiftedLaurentSum h r n₀ a) z) := by
  convert Complex.hasSum_deriv_of_summable_norm hu
    (fun j z _ ↦
      (hasDerivAt_shiftedLaurentTerm h r n₀ a j z).differentiableAt.differentiableWithinAt)
    hU hmaj hz using 1
  · ext j
    exact (hasDerivAt_shiftedLaurentTerm h r n₀ a j z).deriv.symm
  · rfl

/-- At an upper-half-plane point, the normalized derivative is the sum obtained
by multiplying each coefficient by `(n + r) / h`. -/
theorem hasSum_normalizedDerivOfComplex_shiftedLaurentFunction (h : ℕ+) (r : ℂ) (n₀ : ℤ)
    (a : ℤ → ℂ) {U : Set ℂ} {u : ℕ → ℝ} (hu : Summable u) (hU : IsOpen U)
    (hmaj : ∀ j z, z ∈ U → ‖shiftedLaurentTerm h r n₀ a j z‖ ≤ u j) (τ : ℍ)
    (hτ : (τ : ℂ) ∈ U) :
    HasSum (fun (j : ℕ) ↦ ((((n₀ + j : ℤ) : ℂ) + r) / (h : ℂ)) *
      shiftedLaurentTerm h r n₀ a j τ)
      (Derivative.normalizedDerivOfComplex (shiftedLaurentFunction h r n₀ a) τ) := by
  have hsum := hasSum_deriv_shiftedLaurentTerm_of_summable_norm h r n₀ a hu hU hmaj hτ
  have hcomp : (shiftedLaurentFunction h r n₀ a ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (τ : ℂ)]
      shiftedLaurentSum h r n₀ a :=
    (UpperHalfPlane.eventuallyEq_coe_comp_ofComplex τ.im_pos).fun_comp _
  rw [Derivative.normalizedDerivOfComplex, hcomp.deriv_eq]
  convert hsum.mul_left ((2 * Real.pi * I)⁻¹) using 1
  · funext j
    field_simp [Complex.I_ne_zero, Real.pi_ne_zero]

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Conformal.KillingField
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Conformal Killing fields in dimensions two and three

The classification of the conformal Killing fields of Euclidean space
(`TauCeti.forall_conformalKillingOperator_eq_zero_iff`) needs dimension at least `3`. The field
`z ↦ z ^ 3` on the plane `ℂ` is a conformal Killing field, being holomorphic, but it is not of the
form `a + A z + c z + 2 ⟪b, z⟫ z - ‖z‖² b`, since it is not quadratic along the real axis.

In dimension `3` the conformal Killing fields form a space of dimension `10`.
-/

open ContinuousLinearMap Module TauCeti
open scoped RealInnerProductSpace

/-- The holomorphic field `z ↦ z ^ 3` on the plane is a conformal Killing field. -/
example (z : ℂ) : conformalKillingOperator (fun z : ℂ ↦ z ^ 3) z = 0 := by
  have h : DifferentiableAt ℂ (fun z : ℂ ↦ z ^ 3) z := by fun_prop
  exact (conformalKillingOperator_eq_zero_iff_differentiableAt_complex
    (h.restrictScalars ℝ)).mpr h

/-- The field `z ↦ z ^ 3` on the plane is not one of the explicit conformal Killing fields: its
third difference along the real axis is `6`, while that of an explicit field is `0`. -/
example : ¬ ∃ (a b : ℂ) (A : ℂ →L[ℝ] ℂ) (c : ℝ), adjoint A = -A ∧
    ∀ z : ℂ, z ^ 3 = a + A z + c • z + (2 * ⟪b, z⟫) • z - ‖z‖ ^ 2 • b := by
  rintro ⟨a, b, A, c, -, h⟩
  have key (t : ℝ) : (t : ℂ) ^ 3 =
      a + t * (A 1 + c) + t ^ 2 * (2 * (⟪b, 1⟫ : ℝ) - b) := by
    have hA : A (t : ℂ) = t * A 1 := by
      rw [← Complex.real_smul, ← map_smul, Complex.real_smul, mul_one]
    have hb : ⟪b, (t : ℂ)⟫ = t * ⟪b, 1⟫ := by
      rw [← real_inner_smul_right, Complex.real_smul, mul_one]
    rw [h t, hA, hb, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [Complex.real_smul]
    push_cast
    ring
  have h0 := key 0
  have h1 := key 1
  have h2 := key 2
  have h3 := key 3
  push_cast at h0 h1 h2 h3
  have : (6 : ℂ) = 0 := by linear_combination h3 - 3 * h2 + 3 * h1 - h0
  norm_num at this

/-- In dimension `3` the conformal Killing fields form a space of dimension `10`. -/
example : finrank ℝ (conformalKillingFields (EuclideanSpace ℝ (Fin 3))) = 10 := by
  rw [finrank_conformalKillingFields (by simp)]
  simp

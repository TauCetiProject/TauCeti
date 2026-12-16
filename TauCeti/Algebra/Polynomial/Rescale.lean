/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Units

/-!
# Rescaling a polynomial

Substitution of `t • X` for `X` multiplies the coefficient of degree `i`
by `t ^ i`. This applies to noncommutative coefficient semirings.
-/

public section

noncomputable section

namespace Polynomial

variable {R : Type*} [Semiring R]

section

variable {𝕜 : Type*} [CommSemiring 𝕜] [Algebra 𝕜 R]

/-- Substitute a scalar multiple of the indeterminate in a polynomial. -/
def rescale (t : 𝕜) : R[X] →ₐ[𝕜] R[X] :=
  eval₂AlgHom CAlgHom (t • X) (fun _ ↦ (commute_X _).symm.smul_right t)

theorem rescale_apply (t : 𝕜) (p : R[X]) : rescale t p = p.comp (t • X) :=
  -- The application of `eval₂AlgHom` at `t • X` is polynomial composition by definition.
  (rfl)

theorem rescale_eq_comp_C_mul_X (t : 𝕜) (p : R[X]) :
    rescale t p = p.comp (C (algebraMap 𝕜 R t) * X) := by
  rw [rescale_apply, Algebra.smul_def, algebraMap_apply]

@[simp] theorem rescale_C (t : 𝕜) (x : R) : rescale t (C x) = C x := by
  simp [rescale_apply]

@[simp] theorem rescale_X (t : 𝕜) : rescale t (X : R[X]) = t • X := by
  simp [rescale_apply]

/-- Rescaling by `s` multiplies the coefficient of order `i` by `s ^ i`. -/
@[simp] theorem coeff_rescale (s : 𝕜) (p : R[X]) (i : ℕ) :
    (rescale s p).coeff i = s ^ i • p.coeff i := by
  simp only [rescale_apply, Algebra.smul_def, algebraMap_apply, comp_C_mul_X_coeff, map_pow]
  rw [← map_pow, Algebra.commutes]

/-- Two rescalings compose by multiplication of the parameters. -/
@[simp]
theorem rescale_rescale (s t : 𝕜) (p : R[X]) : rescale s (rescale t p) = rescale (t * s) p := by
  ext i
  simp only [coeff_rescale, mul_pow, mul_smul, smul_comm (s ^ i) (t ^ i)]

/-- Rescaling by one fixes every polynomial. -/
@[simp]
theorem rescale_one (p : R[X]) : rescale (1 : 𝕜) p = p := by
  ext i
  simp

end

/-- Rescaling by a nonzero scalar in a semifield is undone by its inverse. -/
theorem rescale_inv_rescale {𝕜 : Type*} [Semifield 𝕜] [Algebra 𝕜 R] (s : 𝕜) (hs : s ≠ 0)
    (p : R[X]) : rescale s⁻¹ (rescale s p) = p := by
  rw [rescale_rescale, mul_inv_cancel₀ hs, rescale_one]

/-- Rescaling by a nonzero scalar cancels rescaling by its inverse. -/
theorem rescale_rescale_inv {𝕜 : Type*} [Semifield 𝕜] [Algebra 𝕜 R] (s : 𝕜) (hs : s ≠ 0)
    (p : R[X]) : rescale s (rescale s⁻¹ p) = p := by
  rw [rescale_rescale, inv_mul_cancel₀ hs, rescale_one]

end Polynomial

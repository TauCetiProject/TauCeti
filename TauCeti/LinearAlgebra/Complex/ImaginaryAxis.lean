/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module

/-!
# Real coordinates on the imaginary axis

Multiplication by `I` identifies `ℝ` with the kernel of the real part on `ℂ`.
-/

public section

namespace TauCeti

/-- The real-linear parametrization of the imaginary axis by imaginary part. -/
noncomputable def imaginaryAxisLinearEquiv : ℝ ≃ₗ[ℝ] ↥Complex.reLm.ker where
  toFun t := ⟨t • Complex.I, by simp [Complex.real_smul]⟩
  map_add' t u := Subtype.ext (add_smul t u Complex.I)
  map_smul' t u := Subtype.ext (smul_smul t u Complex.I).symm
  invFun z := (z : ℂ).im
  left_inv t := by simp [Complex.real_smul]
  right_inv z := by
    have hz : (z : ℂ).re = 0 := by
      simpa only [LinearMap.mem_ker, Complex.reLm_coe] using z.property
    apply Subtype.ext
    apply Complex.ext <;> simp [hz, Complex.real_smul]

/-- The point with imaginary coordinate `t` is `t • I`. -/
@[simp]
theorem coe_imaginaryAxisLinearEquiv_apply (t : ℝ) :
    (imaginaryAxisLinearEquiv t : ℂ) = t • Complex.I := (rfl)

/-- The inverse coordinate map reads off the imaginary part. -/
@[simp]
theorem imaginaryAxisLinearEquiv_symm_apply (z : ↥Complex.reLm.ker) :
    imaginaryAxisLinearEquiv.symm z = (z : ℂ).im := (rfl)

end TauCeti

namespace Submodule

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Restrict a real covector to `V` and regard its values as imaginary coordinates in `ℂ`. -/
noncomputable def imaginaryRestriction (V : Submodule ℝ E) (x : E →ₗ[ℝ] ℝ) : V →ₗ[ℝ] ℂ :=
  Complex.reLm.ker.subtype.comp
    (TauCeti.imaginaryAxisLinearEquiv.toLinearMap.comp (x.comp V.subtype))

@[simp] theorem imaginaryRestriction_apply (V : Submodule ℝ E) (x : E →ₗ[ℝ] ℝ)
    (v : V) : V.imaginaryRestriction x v = Complex.I * x v := by
  simp [imaginaryRestriction, Complex.real_smul, mul_comm]

end Submodule

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.RingTheory.Complex
import Mathlib.Tactic.Linarith

/-!
# The real trace form of a complex bilinear form

A complex bilinear form `B` on a complex vector space `V` gives the real bilinear form
`Tr_{ℂ/ℝ} ∘ B = 2 Re B` on `V` viewed as a real vector space (`TauCeti.complexTraceBilinForm`).
If `y ↦ B (·, y)` is injective, then so is `y ↦ Tr_{ℂ/ℝ} B (·, y)`
(`TauCeti.complexTraceBilinForm_flip_injective`): the real parts of `B (x, y)` and
`B (i x, y) = i B (x, y)` determine `B (x, y)`.
-/

public section

noncomputable section

open Complex Function

namespace TauCeti

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The real bilinear form `Tr_{ℂ/ℝ} ∘ B` of a complex bilinear form `B`. -/
def complexTraceBilinForm (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) : LinearMap.BilinForm ℝ V :=
  (B.restrictScalars₁₂ ℝ ℝ).compr₂ (Algebra.trace ℝ ℂ)

@[simp]
theorem complexTraceBilinForm_apply (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (x y : V) :
    complexTraceBilinForm B x y = 2 * (B x y).re := by
  simp [complexTraceBilinForm, Algebra.trace_complex_apply]

/-- `Tr_{ℂ/ℝ} ∘ B` is the transfer of `B` along the trace (`LinearMap.compBilinForm`). -/
theorem complexTraceBilinForm_eq_compBilinForm (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) :
    complexTraceBilinForm B = (Algebra.trace ℝ ℂ).compBilinForm B := by
  ext x y
  simp [complexTraceBilinForm]

/-- If `y ↦ B (·, y)` is injective, then so is `y ↦ Tr_{ℂ/ℝ} B (·, y)`. -/
theorem complexTraceBilinForm_flip_injective {B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ} (hB : Injective B.flip) :
    Injective (complexTraceBilinForm B).flip := by
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ hB ?_
  rw [map_zero]
  ext x
  have h1 := LinearMap.congr_fun hy x
  have h2 := LinearMap.congr_fun hy (I • x)
  rw [LinearMap.BilinForm.flip_apply, complexTraceBilinForm_apply, LinearMap.zero_apply] at h1 h2
  rw [LinearMap.flip_apply, LinearMap.zero_apply]
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at h2
  simp only [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub] at h2
  apply Complex.ext <;> simp <;> linarith

end TauCeti

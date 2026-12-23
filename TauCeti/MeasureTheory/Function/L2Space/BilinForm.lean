/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The L² pairing induced by a linear map

A linear family of square-integrable real functions defines a bilinear form by integrating
products. Working with representatives allows the same pairing to describe moments on a
function space and integrals of polynomial traces on a face.
-/

public section

open MeasureTheory

namespace LinearMap

variable {X V : Type*} [MeasurableSpace X] {μ : Measure X} [AddCommMonoid V] [Module ℝ V]
  (E : V →ₗ[ℝ] (X → ℝ)) (hE : ∀ v, MemLp (E v) 2 μ)

/-- The L² pairing of the functions represented by two vectors through `E`. -/
noncomputable def integralMulBilinForm : LinearMap.BilinForm ℝ V :=
  mk₂ ℝ (fun u v ↦ ∫ x, E u x * E v x ∂μ)
    (fun u u' v ↦ by
      simp only [map_add, Pi.add_apply, add_mul]
      exact integral_add ((hE u).integrable_mul (hE v)) ((hE u').integrable_mul (hE v)))
    (fun c u v ↦ by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul])
    (fun u v v' ↦ by
      simp only [map_add, Pi.add_apply, mul_add]
      exact integral_add ((hE u).integrable_mul (hE v)) ((hE u).integrable_mul (hE v')))
    (fun c u v ↦ by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul])

@[simp]
theorem integralMulBilinForm_apply (u v : V) :
    E.integralMulBilinForm hE u v = ∫ x, E u x * E v x ∂μ := by
  rw [integralMulBilinForm, mk₂_apply]

end LinearMap

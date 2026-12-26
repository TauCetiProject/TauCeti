/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.Holder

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
  let L : V →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun v ↦ (hE v).toLp (E v)
      map_add' := fun u v ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (.of_eq (map_add E u v))
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (.of_eq (map_smul E c v)) }
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 2 2).toBilinForm.compl₁₂ L L

@[simp]
theorem integralMulBilinForm_apply (u v : V) :
    E.integralMulBilinForm hE u v = ∫ x, E u x * E v x ∂μ := by
  exact ContinuousLinearMap.lpPairing_mul_toLp_toLp_eq_integral (𝕜 := ℝ) (hE u) (hE v)

end LinearMap

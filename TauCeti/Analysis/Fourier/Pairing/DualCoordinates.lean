/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Analysis.InnerProductSpace.Nondegenerate
import TauCeti.Analysis.SpecialFunctions.Complex.UnitaryAddChar

/-!
# Dual coordinates for a real Fourier pairing

Given coordinates on one side of a perfect real pairing, a nontrivial continuous
unitary character fixes the scale and sign of the coordinates on the other side.
We use the half-pairing normalization of the Heisenberg group.
-/

public section

open Complex TauCeti
open scoped InnerProductSpace

/-- In coordinates on a finite-dimensional real inner product space, a unitary character
of the half-pairing becomes the negative exponential Fourier kernel. -/
theorem LinearMap.exists_dual_coordinates
    {X Y E : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [T2Space Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (ψ : AddChar ℝ ℂ) (d : X ≃L[ℝ] E)
    (hB : Function.Bijective B.flip)
    (hψ : Continuous ψ) (hunit : ∀ t, ‖ψ t‖ = 1) (hne : ψ ≠ 1) :
    ∃ r : Y ≃L[ℝ] E, ∀ x y,
      ψ (B x y / 2) = exp (-(I * (⟪d x, r y⟫_ℝ : ℂ))) := by
  obtain ⟨ℓ, hℓ⟩ := ψ.exists_eq_exp_mul_I hψ hunit
  have hl (t : ℝ) : ℓ t = t * ℓ 1 := by simpa using ℓ.map_smul t 1
  have ha : ℓ 1 ≠ 0 := by
    intro h
    exact hne (DFunLike.ext _ _ fun t ↦ by simp [hℓ, hl t, h])
  let R := LinearEquiv.ofBijective (innerₗ E) bijective_innerₗ
  let A := ((LinearEquiv.ofBijective B.flip hB).trans d.symm.toLinearEquiv.dualMap).trans R.symm
  have : FiniteDimensional ℝ Y := A.symm.finiteDimensional
  let c : ℝˣ := Units.mk0 (-(ℓ 1 / 2)) (by simp [ha])
  refine ⟨(c • A).toContinuousLinearEquiv, fun x y ↦ ?_⟩
  have hA : ⟪d x, A y⟫_ℝ = B x y := by
    rw [real_inner_comm, ← innerₗ_apply_apply]
    simp [R, A]
  rw [hℓ, hl]
  simp [c, inner_smul_right, hA]
  congr 1
  ring

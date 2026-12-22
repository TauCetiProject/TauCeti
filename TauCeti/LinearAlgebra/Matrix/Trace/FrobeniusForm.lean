/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Module
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.Trace.Positive

/-!
# The symmetrized Frobenius form of a linear functional

Let `K` be an algebra with involution over a commutative ring `R` with trivial involution, and let
`τ : K → R` be `R`-linear. The *symmetrized Frobenius form* of `τ` on `Matrix n n K` is the
bilinear form `(y, z) ↦ τ (tr (yᴴ * z)) + τ (tr (zᴴ * y))` (`Matrix.frobeniusForm`). It is
symmetric (`Matrix.isSymm_frobeniusForm`), left multiplication by `xᴴ` is adjoint to left
multiplication by `x` for it (`Matrix.isAdjointPair_frobeniusForm`), and it is positive definite
when `τ (a * star a) > 0` for every nonzero `a` (`Matrix.posDef_frobeniusForm`), for instance for
the real part on `ℝ`, `ℂ` or the quaternions. Symmetrizing makes the form symmetric without
asking `τ` to commute with the involution.
-/

public section

open Algebra

open scoped Matrix

namespace Matrix

variable {n R K : Type*} [Fintype n] [CommRing R] [StarRing R] [TrivialStar R] [Ring K]
  [StarRing K] [Algebra R K] [StarModule R K]

/-- The symmetrized Frobenius form `(y, z) ↦ τ (tr (yᴴ * z)) + τ (tr (zᴴ * y))` of a linear
functional `τ`. -/
noncomputable def frobeniusForm (τ : K →ₗ[R] R) : LinearMap.BilinForm R (Matrix n n K) :=
  LinearMap.mk₂ R (fun y z ↦ τ (yᴴ * z).trace + τ (zᴴ * y).trace)
    (fun y y' z ↦ by
      simp only [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, trace_add, map_add]
      abel)
    (fun c y z ↦ by
      simp only [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
        map_smul, smul_eq_mul, mul_add])
    (fun y z z' ↦ by
      simp only [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, trace_add, map_add]
      abel)
    (fun c y z ↦ by
      simp only [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
        map_smul, smul_eq_mul, mul_add])

variable {τ : K →ₗ[R] R}

@[simp]
theorem frobeniusForm_apply (y z : Matrix n n K) :
    frobeniusForm τ y z = τ (yᴴ * z).trace + τ (zᴴ * y).trace :=
  (rfl)

/-- The symmetrized Frobenius form is symmetric. -/
theorem isSymm_frobeniusForm : (frobeniusForm (n := n) τ).IsSymm :=
  ⟨fun y z ↦ by rw [frobeniusForm_apply, frobeniusForm_apply, add_comm]⟩

/-- The symmetrized Frobenius form of `τ` is positive definite when `τ (a * star a) > 0` for every
nonzero `a`. -/
theorem posDef_frobeniusForm [PartialOrder R] [IsOrderedCancelAddMonoid R]
    (hτp : ∀ a, a ≠ 0 → 0 < τ (a * star a)) : (frobeniusForm (n := n) τ).toQuadraticMap.PosDef := by
  intro y hy
  have h := map_trace_mul_conjTranspose_self_pos τ hτp (x := yᴴ) (by simpa using hy)
  rw [conjTranspose_conjTranspose] at h
  simpa [frobeniusForm_apply] using add_pos h h

/-- Left multiplication by `xᴴ` is adjoint to left multiplication by `x` for the symmetrized
Frobenius form. -/
theorem isAdjointPair_frobeniusForm [DecidableEq n] (x : Matrix n n K) :
    LinearMap.IsAdjointPair (frobeniusForm τ) (frobeniusForm τ) (lmul R _ x)
      (lmul R _ (star x)) := by
  intro y z
  simp only [coe_lmul_eq_mul, LinearMap.mul_apply', frobeniusForm_apply, conjTranspose_mul,
    star_eq_conjTranspose, conjTranspose_conjTranspose, Matrix.mul_assoc]

end Matrix

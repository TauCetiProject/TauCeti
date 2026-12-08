/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Linear functionals on `ℝⁿ` in coordinates

A linear functional `φ` on `ℝⁿ = EuclideanSpace ℝ ι` is determined by its values `φ(eᵢ)` on the
standard basis vectors `eᵢ = EuclideanSpace.single i 1`. For a derivative `φ = Dℓ(x)` these are
the partial derivatives `∂ᵢℓ(x)`. This file identifies them with the coordinates of the Riesz
representative of `φ`, so that `‖φ‖² = ∑ᵢ φ(eᵢ)²`, and writes the quadratic form of a matrix `A`
at the Riesz representative as `∑ᵢⱼ Aᵢⱼ φ(eᵢ) φ(eⱼ)`. With these, bounds on the quadratic form of
`A`, such as uniform ellipticity, become bounds on terms like `∑ᵢⱼ aⁱʲ ∂ᵢℓ ∂ⱼℓ`.
-/

public section

open InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace EuclideanSpace

/-- The coordinates of the Riesz representative of a linear functional `φ` on `ℝⁿ` are its values
`φ(eᵢ)` on the standard basis. -/
theorem toDual_symm_apply (φ : StrongDual ℝ (EuclideanSpace ℝ ι)) (i : ι) :
    (toDual ℝ (EuclideanSpace ℝ ι)).symm φ i = φ (EuclideanSpace.single i 1) := by
  rw [← InnerProductSpace.toDual_symm_apply, EuclideanSpace.inner_single_right]
  simp

/-- The squared norm of a linear functional on `ℝⁿ` is the sum of the squares of its values on the
standard basis: `‖φ‖² = ∑ᵢ φ(eᵢ)²`. -/
theorem norm_sq_eq_sum_apply_single_sq (φ : StrongDual ℝ (EuclideanSpace ℝ ι)) :
    ‖φ‖ ^ 2 = ∑ i, φ (EuclideanSpace.single i 1) ^ 2 := by
  rw [← (toDual ℝ (EuclideanSpace ℝ ι)).symm.norm_map, EuclideanSpace.real_norm_sq_eq]
  simp only [toDual_symm_apply]

end EuclideanSpace

/-- The quadratic form of a real matrix `A` at the Riesz representative of a linear functional `φ`
on `ℝⁿ` is `∑ᵢⱼ Aᵢⱼ φ(eᵢ) φ(eⱼ)`. -/
theorem Matrix.toQuadraticForm'_toDual_symm (A : Matrix ι ι ℝ)
    (φ : StrongDual ℝ (EuclideanSpace ℝ ι)) :
    A.toQuadraticForm' ((toDual ℝ (EuclideanSpace ℝ ι)).symm φ) =
      ∑ i, ∑ j, A i j * (φ (EuclideanSpace.single i 1) * φ (EuclideanSpace.single j 1)) := by
  simp only [toQuadraticForm'_apply, dotProduct, mulVec, Finset.mul_sum,
    EuclideanSpace.toDual_symm_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

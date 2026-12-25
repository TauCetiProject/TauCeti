/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Multiplication by the square root of the point masses

Let `π` be a measure that gives every point positive real mass. Multiplication by `√π`,
`f ↦ (x ↦ √(π {x}) · f x)`, is a linear equivalence `MeasureTheory.Measure.sqrtWeight` from the
real functions on the points to the Euclidean space on them. On a finite type it carries the
weighted squared norm `Σ_x f(x)² π {x}` of `L²(π)` to the squared Euclidean norm
(`MeasureTheory.Measure.norm_sqrtWeight_sq`), so it transports weighted-`L²` questions, such as
the variational description of the eigenvalues of an operator self-adjoint for `π`, to the
Euclidean setting.
-/

public section

noncomputable section

namespace MeasureTheory.Measure

variable {S : Type*} [MeasurableSpace S]

/-- Multiplication by `√π`, from the real functions on the points to the Euclidean space on them,
for a measure `π` that gives every point positive real mass. It carries the weighted squared norm
`Σ_x f(x)² π {x}` to the squared Euclidean norm (`MeasureTheory.Measure.norm_sqrtWeight_sq`). -/
def sqrtWeight (π : Measure S) (hpos : ∀ x, 0 < π.real {x}) :
    (S → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ S where
  toFun f := WithLp.toLp 2 fun x => √(π.real {x}) * f x
  invFun g := fun x => g x / √(π.real {x})
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp [mul_left_comm]
  left_inv f := by funext x; simp [(Real.sqrt_pos.2 (hpos x)).ne']
  right_inv g := by
    ext x
    have := (Real.sqrt_pos.2 (hpos x)).ne'
    field_simp

/-- Multiplication by `√π` multiplies each value `f x` by `√(π {x})`. -/
@[simp]
theorem sqrtWeight_apply (π : Measure S) (hpos : ∀ x, 0 < π.real {x}) (f : S → ℝ) :
    π.sqrtWeight hpos f = WithLp.toLp 2 fun x => √(π.real {x}) * f x := (rfl)

/-- The inverse of multiplication by `√π` divides each value `g x` by `√(π {x})`. -/
@[simp]
theorem sqrtWeight_symm_apply (π : Measure S) (hpos : ∀ x, 0 < π.real {x})
    (g : EuclideanSpace ℝ S) : (π.sqrtWeight hpos).symm g = fun x => g x / √(π.real {x}) := (rfl)

/-- Multiplication by `√π` carries the weighted squared norm `Σ_x f(x)² π {x}` to the squared
Euclidean norm. -/
theorem norm_sqrtWeight_sq [Fintype S] (π : Measure S) (hpos : ∀ x, 0 < π.real {x})
    (f : S → ℝ) : ‖π.sqrtWeight hpos f‖ ^ 2 = ∑ x, f x ^ 2 * π.real {x} := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [mul_pow, Real.sq_sqrt (hpos x).le, mul_comm]

end MeasureTheory.Measure

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul

/-!
# The symbol of a first-order operator with matrix coefficients

The first-order operator `A⁰ ∂ₜ + Σⱼ Aʲ ∂ⱼ` on spacetime, with matrix coefficients `A⁰` and `Aʲ`,
has at a spacetime covector `ζ` the symbol `ζ₀ A⁰ + Σⱼ ζⱼ Aʲ` (`TauCeti.firstOrderSymbol`). The
symbols of linear and of quasilinear symmetric hyperbolic systems are this matrix for the
coefficients at a point of spacetime and at a state, respectively.

* `TauCeti.firstOrderSymbol_add`, `TauCeti.firstOrderSymbol_smul`: linearity in the covector.
* `TauCeti.dotProduct_firstOrderSymbol_mulVec`: the quadratic form of the symbol.
-/

public section

open Matrix

namespace TauCeti

variable {ι m : Type*} [Fintype ι] [DecidableEq ι] (A0 : Matrix m m ℝ) (A : ι → Matrix m m ℝ)

/-- The symbol `ζ₀ A⁰ + Σⱼ ζⱼ Aʲ` at a spacetime covector `ζ` of the first-order operator
`A⁰ ∂ₜ + Σⱼ Aʲ ∂ⱼ` with matrix coefficients. -/
noncomputable def firstOrderSymbol (ζ : (ℝ × EuclideanSpace ℝ ι) →L[ℝ] ℝ) : Matrix m m ℝ :=
  ζ (1, 0) • A0 + ∑ j, ζ (0, EuclideanSpace.single j 1) • A j

/-- The defining formula of the symbol. -/
theorem firstOrderSymbol_def (ζ : (ℝ × EuclideanSpace ℝ ι) →L[ℝ] ℝ) :
    firstOrderSymbol A0 A ζ = ζ (1, 0) • A0 + ∑ j, ζ (0, EuclideanSpace.single j 1) • A j := by
  rw [firstOrderSymbol]

/-- The symbol is additive in the covector. -/
@[simp]
theorem firstOrderSymbol_add (ζ η : (ℝ × EuclideanSpace ℝ ι) →L[ℝ] ℝ) :
    firstOrderSymbol A0 A (ζ + η) = firstOrderSymbol A0 A ζ + firstOrderSymbol A0 A η := by
  simp only [firstOrderSymbol, add_apply, add_smul, Finset.sum_add_distrib]
  abel

/-- The symbol commutes with scalar multiplication of covectors. -/
@[simp]
theorem firstOrderSymbol_smul (r : ℝ) (ζ : (ℝ × EuclideanSpace ℝ ι) →L[ℝ] ℝ) :
    firstOrderSymbol A0 A (r • ζ) = r • firstOrderSymbol A0 A ζ := by
  simp only [firstOrderSymbol, smul_apply, smul_eq_mul, mul_smul, smul_add, Finset.smul_sum]

/-- The symbol of the zero covector vanishes. -/
@[simp]
theorem firstOrderSymbol_zero : firstOrderSymbol A0 A 0 = 0 := by
  simpa using firstOrderSymbol_smul A0 A 0 0

/-- The symbol of a negated covector is the negated symbol. -/
@[simp]
theorem firstOrderSymbol_neg (ζ : (ℝ × EuclideanSpace ℝ ι) →L[ℝ] ℝ) :
    firstOrderSymbol A0 A (-ζ) = -firstOrderSymbol A0 A ζ := by
  rw [← neg_one_smul ℝ ζ, firstOrderSymbol_smul, neg_one_smul]

/-- The quadratic form of the symbol pairs the covector with the quadratic forms of the
coefficients. -/
theorem dotProduct_firstOrderSymbol_mulVec [Fintype m] (ζ : (ℝ × EuclideanSpace ℝ ι) →L[ℝ] ℝ)
    (ξ : m → ℝ) :
    ξ ⬝ᵥ firstOrderSymbol A0 A ζ *ᵥ ξ = ζ (1, 0) * (ξ ⬝ᵥ A0 *ᵥ ξ) +
      ∑ j, ζ (0, EuclideanSpace.single j 1) * (ξ ⬝ᵥ A j *ᵥ ξ) := by
  simp [firstOrderSymbol, add_mulVec, smul_mulVec, Matrix.sum_mulVec, dotProduct_add,
    dotProduct_sum, dotProduct_smul]

end TauCeti

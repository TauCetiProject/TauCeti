/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.Instances.Matrix

/-!
# The symbol of a first-order operator with matrix coefficients

The first-order operator `A⁰ ∂ₜ + Σⱼ Aʲ ∂ⱼ` on spacetime, with matrix coefficients `A⁰` and `Aʲ`,
has at a spacetime covector `ζ` the symbol `ζ₀ A⁰ + Σⱼ ζⱼ Aʲ` (`TauCeti.firstOrderSymbol`). The
symbols of linear and of quasilinear symmetric hyperbolic systems are this matrix for the
coefficients at a point of spacetime and at a state, respectively. The spatial part `Σⱼ Aʲ ∂ⱼ` has
at a spatial covector `σ` the symbol `A(σ) = Σⱼ σⱼ Aʲ` (`TauCeti.advectionSymbol`).

* `TauCeti.firstOrderSymbol_add`, `TauCeti.firstOrderSymbol_smul`: linearity in the covector.
* `TauCeti.dotProduct_firstOrderSymbol_mulVec`: the quadratic form of the symbol.
* `TauCeti.advectionSymbol_add`, `TauCeti.advectionSymbol_smul`: linearity of the advection symbol
  in the covector.
* `TauCeti.continuous_advectionSymbol`, `TauCeti.isSymm_advectionSymbol`: the advection symbol is
  continuous in the covector, and symmetric for symmetric coefficients.
* `TauCeti.firstOrderSymbol_eq_add_advectionSymbol`: the spacetime symbol is `ζ₀ A⁰` plus the
  advection symbol at the spatial part of the covector.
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

section Advection

variable {ι m : Type*} [Fintype ι]

/-- The symbol `A(σ) = ∑ⱼ σⱼ Aʲ` of the first-order part `∑ⱼ Aʲ ∂ⱼ` of a system. -/
noncomputable def advectionSymbol (A : ι → Matrix m m ℝ) (σ : EuclideanSpace ℝ ι) :
    Matrix m m ℝ :=
  ∑ j, σ j • A j

/-- The defining formula of the advection symbol. -/
theorem advectionSymbol_def (A : ι → Matrix m m ℝ) (σ : EuclideanSpace ℝ ι) :
    advectionSymbol A σ = ∑ j, σ j • A j := by
  rw [advectionSymbol]

/-- The spacetime symbol `ζ₀ A₀ + ∑ⱼ ζⱼ Aʲ` of the first-order operator `A₀ ∂ₜ + ∑ⱼ Aʲ ∂ⱼ` is
`ζ₀ A₀` plus the advection symbol at the spatial part of the covector. -/
theorem firstOrderSymbol_eq_add_advectionSymbol [DecidableEq ι] (A₀ : Matrix m m ℝ)
    (A : ι → Matrix m m ℝ) (ζ : (ℝ × EuclideanSpace ℝ ι) →L[ℝ] ℝ) :
    firstOrderSymbol A₀ A ζ = ζ (1, 0) • A₀ +
      advectionSymbol A (WithLp.toLp 2 fun j ↦ ζ (0, EuclideanSpace.single j 1)) := by
  rw [firstOrderSymbol_def, advectionSymbol_def]

/-- The advection symbol is additive in the covector. -/
@[simp]
theorem advectionSymbol_add (A : ι → Matrix m m ℝ) (σ τ : EuclideanSpace ℝ ι) :
    advectionSymbol A (σ + τ) = advectionSymbol A σ + advectionSymbol A τ := by
  simp [advectionSymbol, add_smul, Finset.sum_add_distrib]

/-- The advection symbol is homogeneous of degree one. -/
@[simp]
theorem advectionSymbol_smul (A : ι → Matrix m m ℝ) (r : ℝ) (σ : EuclideanSpace ℝ ι) :
    advectionSymbol A (r • σ) = r • advectionSymbol A σ := by
  simp [advectionSymbol, Finset.smul_sum, smul_smul]

/-- The advection symbol of the zero covector vanishes. -/
@[simp]
theorem advectionSymbol_zero (A : ι → Matrix m m ℝ) : advectionSymbol A 0 = 0 := by
  simpa using advectionSymbol_smul A 0 0

/-- The advection symbol is odd. -/
@[simp]
theorem advectionSymbol_neg (A : ι → Matrix m m ℝ) (σ : EuclideanSpace ℝ ι) :
    advectionSymbol A (-σ) = -advectionSymbol A σ := by
  simpa using advectionSymbol_smul A (-1) σ

/-- The advection symbol is continuous in the covector. -/
@[fun_prop]
theorem continuous_advectionSymbol (A : ι → Matrix m m ℝ) : Continuous (advectionSymbol A) := by
  unfold advectionSymbol
  fun_prop

/-- The advection symbol of symmetric matrices is symmetric. -/
theorem isSymm_advectionSymbol {A : ι → Matrix m m ℝ} (hA : ∀ j, (A j).IsSymm)
    (σ : EuclideanSpace ℝ ι) : (advectionSymbol A σ).IsSymm := by
  simp only [Matrix.IsSymm, advectionSymbol, transpose_sum, transpose_smul, (hA _).eq]

end Advection

end TauCeti

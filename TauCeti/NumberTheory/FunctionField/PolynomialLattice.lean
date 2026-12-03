/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Polynomial.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose

/-!
# Polynomial lattices and their adjoints

For `K` an algebra over `k[X]`, `polynomialLattice` is the image of the polynomial vectors
under an invertible matrix over `K`. The function-field case takes `K` to be
`RatFunc.CompletionAtInfty k` with the `k[X]`-algebra structure given by `RingHom.toAlgebra`
on the composite of the algebra maps through `RatFunc k`. The completion is defined in
`Mathlib.FieldTheory.RatFunc.Valuation`; see `TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic`
for the place at infinity underlying this completion.

The `adjointPolynomialLattice` uses `Matrix.GeneralLinearGroup.inverseTranspose`. Both lattice
formulas are invariant under right multiplication by an invertible polynomial matrix, and
applying the adjoint formula twice recovers the original lattice.
-/

public section

open scoped Polynomial
open Matrix Matrix.GeneralLinearGroup

namespace Matrix.GeneralLinearGroup

variable {k K n : Type*} [CommSemiring k] [CommSemiring K] [Algebra k[X] K]
  [Fintype n] [DecidableEq n]

/-- The `k[X]`-submodule of vectors obtained by applying `M` to vectors with polynomial
coordinates, as in Browning–Sawin (2020), §6, p. 937. -/
noncomputable def polynomialLattice (M : GL n K) : Submodule k[X] (n → K) :=
  LinearMap.range (((M : Matrix n n K).mulVecLin.restrictScalars k[X]).comp
    (Pi.algebraMap n k[X] K))

/-- A vector belongs to `polynomialLattice M` exactly when it is the image of a polynomial
vector under `M`. -/
@[simp]
theorem mem_polynomialLattice_iff (M : GL n K) {v : n → K} :
    v ∈ (polynomialLattice M : Submodule k[X] (n → K)) ↔
      ∃ x : n → k[X], (M : Matrix n n K) *ᵥ (algebraMap k[X] K ∘ x) = v := by
  rw [polynomialLattice]
  exact LinearMap.mem_range

/-- The adjoint polynomial lattice is the lattice of the inverse transpose of `M`, as in
Browning–Sawin (2020), §6, p. 937. -/
noncomputable def adjointPolynomialLattice (M : GL n K) : Submodule k[X] (n → K) :=
  polynomialLattice (inverseTranspose M)

/-- The `polynomialLattice` of the inverse transpose is the adjoint of the original
polynomial lattice. -/
@[simp]
theorem polynomialLattice_inverseTranspose (M : GL n K) :
    polynomialLattice (k := k) (inverseTranspose M) = adjointPolynomialLattice M := by
  rfl

/-- Right multiplication by an invertible polynomial matrix preserves `polynomialLattice`. -/
theorem polynomialLattice_mul (M : GL n K) (γ : GL n k[X]) :
    polynomialLattice (k := k)
      (M * Units.map (MonoidHom.ofClass ((algebraMap k[X] K).mapMatrix (m := n))) γ) =
      polynomialLattice M := by
  have hsurj : Function.Surjective (γ : Matrix n n k[X]).mulVecLin := by
    have h := (LinearMap.GeneralLinearGroup.toLinearEquiv
      (Units.map (Matrix.mulVecModuleEnd (R := k[X])) γ)).surjective
    simpa only [LinearMap.GeneralLinearGroup.coe_toLinearEquiv, Units.coe_map,
      Matrix.mulVecModuleEnd_apply] using h
  have commute (x : n → k[X]) :
      ((algebraMap k[X] K).mapMatrix (γ : Matrix n n k[X])) *ᵥ (algebraMap k[X] K ∘ x) =
        algebraMap k[X] K ∘ ((γ : Matrix n n k[X]) *ᵥ x) :=
    funext fun i ↦ ((algebraMap k[X] K).map_mulVec (γ : Matrix n n k[X]) x i).symm
  ext v
  simp only [mem_polynomialLattice_iff, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass,
    ← Matrix.mulVec_mulVec, commute]
  simpa only [Matrix.mulVecLin_apply] using
    (hsurj.exists (p := fun y ↦ (M : Matrix n n K) *ᵥ (algebraMap k[X] K ∘ y) = v)).symm

/-- Right multiplication by an invertible polynomial matrix preserves
`adjointPolynomialLattice`. -/
theorem adjointPolynomialLattice_mul (M : GL n K) (γ : GL n k[X]) :
    adjointPolynomialLattice (k := k)
      (M * Units.map (MonoidHom.ofClass ((algebraMap k[X] K).mapMatrix (m := n))) γ) =
      adjointPolynomialLattice M := by
  simp only [← polynomialLattice_inverseTranspose, map_mul, ← map_inverseTranspose]
  exact polynomialLattice_mul (inverseTranspose M) (inverseTranspose γ)

/-- Taking the adjoint of the lattice represented by the inverse transpose of `M` recovers
`polynomialLattice M`. -/
@[simp]
theorem adjointPolynomialLattice_inverseTranspose (M : GL n K) :
    adjointPolynomialLattice (k := k) (inverseTranspose M) = polynomialLattice M := by
  rw [← polynomialLattice_inverseTranspose, inverseTranspose_inverseTranspose]

end Matrix.GeneralLinearGroup

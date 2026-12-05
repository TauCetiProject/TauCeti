/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose

/-!
# Coefficient lattices and their adjoints

For `K` an algebra over `R`, `coefficientLattice` is the image of the coefficient vectors
under an invertible matrix over `K`. The polynomial-lattice specialization takes `R := k[X]`
and `K := RatFunc.CompletionAtInfty k`, with the algebra structure given by `RingHom.toAlgebra`
on the composite of the algebra maps through `RatFunc k`. The completion is defined in
`Mathlib.FieldTheory.RatFunc.Valuation`; see `TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic`
for the place at infinity underlying this completion.

The `adjointCoefficientLattice` uses `Matrix.GeneralLinearGroup.inverseTranspose`. Both lattice
formulas are invariant under right multiplication by an invertible coefficient matrix, and
applying the adjoint formula twice recovers the original lattice.
-/

public section

open Matrix Matrix.GeneralLinearGroup

namespace Matrix.GeneralLinearGroup

variable {R K n : Type*} [CommSemiring R] [CommSemiring K] [Algebra R K]
  [Fintype n] [DecidableEq n]

/-- The `R`-submodule obtained by applying `M` to vectors from `R`. For `R := k[X]`,
this is the polynomial lattice of Browning–Sawin (2020), §6, p. 937. -/
noncomputable def coefficientLattice (M : GL n K) : Submodule R (n → K) :=
  LinearMap.range (((M : Matrix n n K).mulVecLin.restrictScalars R).comp
    (Pi.algebraMap n R K))

/-- A vector belongs to `coefficientLattice M` exactly when it is the image of a coefficient
vector under `M`. -/
@[simp]
theorem mem_coefficientLattice_iff (M : GL n K) {v : n → K} :
    v ∈ (coefficientLattice M : Submodule R (n → K)) ↔
      ∃ x : n → R, (M : Matrix n n K) *ᵥ (algebraMap R K ∘ x) = v := by
  rw [coefficientLattice]
  simp only [LinearMap.mem_range, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply, Pi.algebraMap,
    LinearMap.coe_mk, AddHom.coe_mk]

/-- The adjoint lattice is the coefficient lattice of the inverse transpose of `M`. For
`R := k[X]`, this is the adjoint lattice of Browning–Sawin (2020), §6, p. 937. -/
noncomputable def adjointCoefficientLattice (M : GL n K) : Submodule R (n → K) :=
  coefficientLattice (inverseTranspose M)

/-- A vector belongs to `adjointCoefficientLattice M` exactly when it is the image of a
coefficient vector under the inverse transpose of `M`. -/
@[simp]
theorem mem_adjointCoefficientLattice_iff (M : GL n K) {v : n → K} :
    v ∈ (adjointCoefficientLattice M : Submodule R (n → K)) ↔
      ∃ x : n → R, (inverseTranspose M : Matrix n n K) *ᵥ (algebraMap R K ∘ x) = v :=
  mem_coefficientLattice_iff (inverseTranspose M)

/-- The `coefficientLattice` of the inverse transpose is the adjoint of the original
coefficient lattice. -/
@[simp]
theorem coefficientLattice_inverseTranspose (M : GL n K) :
    coefficientLattice (R := R) (inverseTranspose M) = adjointCoefficientLattice M := by
  rfl

/-- Right multiplication by an invertible coefficient matrix preserves `coefficientLattice`. -/
@[simp]
theorem coefficientLattice_mul (M : GL n K) (γ : GL n R) :
    coefficientLattice (R := R)
      (M * Units.map (MonoidHom.ofClass ((algebraMap R K).mapMatrix (m := n))) γ) =
      coefficientLattice M := by
  have hsurj : Function.Surjective (γ : Matrix n n R).mulVecLin := by
    exact ((Module.End.isUnit_iff _).mp
      (γ.isUnit.map (Matrix.mulVecModuleEnd (R := R)))).surjective
  have commute (x : n → R) :
      ((algebraMap R K).mapMatrix (γ : Matrix n n R)) *ᵥ (algebraMap R K ∘ x) =
        algebraMap R K ∘ ((γ : Matrix n n R) *ᵥ x) :=
    funext fun i ↦ ((algebraMap R K).map_mulVec (γ : Matrix n n R) x i).symm
  ext v
  simp only [mem_coefficientLattice_iff, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass,
    ← Matrix.mulVec_mulVec, commute]
  simpa only [Matrix.mulVecLin_apply] using
    (hsurj.exists (p := fun y ↦ (M : Matrix n n K) *ᵥ (algebraMap R K ∘ y) = v)).symm

/-- Right multiplication by an invertible coefficient matrix preserves
`adjointCoefficientLattice`. -/
@[simp]
theorem adjointCoefficientLattice_mul (M : GL n K) (γ : GL n R) :
    adjointCoefficientLattice (R := R)
      (M * Units.map (MonoidHom.ofClass ((algebraMap R K).mapMatrix (m := n))) γ) =
      adjointCoefficientLattice M := by
  simp only [← coefficientLattice_inverseTranspose, map_mul, ← map_inverseTranspose]
  exact coefficientLattice_mul (inverseTranspose M) (inverseTranspose γ)

/-- Taking the adjoint of the lattice represented by the inverse transpose of `M` recovers
`coefficientLattice M`. -/
@[simp]
theorem adjointCoefficientLattice_inverseTranspose (M : GL n K) :
    adjointCoefficientLattice (R := R) (inverseTranspose M) = coefficientLattice M := by
  rw [← coefficientLattice_inverseTranspose, inverseTranspose_inverseTranspose]

end Matrix.GeneralLinearGroup

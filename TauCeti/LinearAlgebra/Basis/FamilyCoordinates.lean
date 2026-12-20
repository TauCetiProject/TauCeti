/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.Pi

/-!
# The matrix entries of a family of endomorphisms

Let `V` be a module with a finite basis `b`. A family `φ : G → End V` has the matrix entries
`φ g i j`. They form a point of the affine space with coordinates `(g, i, j)`.

## Main definitions

* `Module.Basis.familyCoordinates`: the matrix entries of a family of endomorphisms, as a linear
  equivalence. So each point of the affine space comes from exactly one family.
-/

public section

namespace Module.Basis

variable {k G V ι : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V] [Fintype ι]
  [DecidableEq ι] (b : Basis ι k V)

/-- The matrix entries of a family of endomorphisms, as a point of affine space. This is a linear
equivalence: each point of the affine space comes from exactly one family. -/
noncomputable def familyCoordinates : (G → Module.End k V) ≃ₗ[k] (G × ι × ι → k) :=
  (LinearEquiv.piCongrRight fun _ : G ↦ LinearMap.toMatrix b b) ≪≫ₗ
    TauCeti.piMatrixLinearEquiv k (fun _ ↦ ι) (fun _ ↦ ι) k ≪≫ₗ
      LinearEquiv.funCongrLeft k k (Equiv.sigmaEquivProd G (ι × ι)).symm

/-- The coordinate `(g, i, j)` is the matrix entry `(i, j)` of `φ g`. -/
@[simp]
theorem familyCoordinates_apply (φ : G → Module.End k V) (g : G) (i j : ι) :
    b.familyCoordinates φ (g, i, j) = LinearMap.toMatrix b b (φ g) i j := by
  simp [familyCoordinates, LinearEquiv.funCongrLeft_apply]

end Module.Basis

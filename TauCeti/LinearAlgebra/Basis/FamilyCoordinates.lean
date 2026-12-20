/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The matrix entries of a family of endomorphisms

Let `V` be a module with a finite basis `b`. A family `φ : G → End V` has the matrix entries
`φ g i j`. They form a point of the affine space with coordinates `(g, i, j)`.

## Main definitions

* `Module.Basis.familyCoordinates`: the matrix entries of a family of endomorphisms, with
  `Module.Basis.familyCoordinates_bijective`: each point of the affine space comes from exactly one
  family.
-/

public section

namespace Module.Basis

variable {k G V ι : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V] [Fintype ι]
  [DecidableEq ι] (b : Basis ι k V)

/-- The matrix entries of a family of endomorphisms, as a point of affine space. -/
noncomputable def familyCoordinates (φ : G → Module.End k V) : G × ι × ι → k :=
  fun p ↦ LinearMap.toMatrix b b (φ p.1) p.2.1 p.2.2

/-- The coordinate `(g, i, j)` is the matrix entry `(i, j)` of `φ g`. -/
@[simp]
theorem familyCoordinates_apply (φ : G → Module.End k V) (g : G) (i j : ι) :
    b.familyCoordinates φ (g, i, j) = LinearMap.toMatrix b b (φ g) i j :=
  (rfl)

/-- Every point of the affine space of matrix entries comes from exactly one family of
endomorphisms. -/
theorem familyCoordinates_bijective :
    Function.Bijective (b.familyCoordinates (G := G)) := by
  refine ⟨fun φ ψ h ↦ funext fun g ↦ (LinearMap.toMatrix b b).injective ?_, fun x ↦
    ⟨fun g ↦ Matrix.toLin b b (.of fun i j ↦ x (g, i, j)), ?_⟩⟩
  · ext i j
    exact congrFun h (g, i, j)
  · ext ⟨g, i, j⟩
    simp [familyCoordinates_apply]

end Module.Basis

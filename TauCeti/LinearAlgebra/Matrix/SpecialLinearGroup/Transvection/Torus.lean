/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Elementary

/-!
# Elementary torus elements in the special linear group

The type-A torus element hᵢⱼ(u), represented by `diag2nUnit hij u`, is the
diagonal matrix with `u` at `i`, `u⁻¹` at `j`, and `1` elsewhere. It lies in
the elementary subgroup `Matrix.SpecialLinearGroup.elementary n R`.
-/

public section

namespace Matrix.SpecialLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] {i j : n}

/-- The type-A torus element hᵢⱼ(u) lies in the elementary subgroup of SLₙ(R). -/
@[simp]
theorem diag2nUnit_mem_elementary (hij : i ≠ j) (u : Rˣ) :
    diag2nUnit hij u ∈ elementary n R := by
  rw [diag2nUnit_decompose]
  repeat' first
    | apply (elementary n R).mul_mem
    | exact transvection_mem_elementary _ _

end Matrix.SpecialLinearGroup

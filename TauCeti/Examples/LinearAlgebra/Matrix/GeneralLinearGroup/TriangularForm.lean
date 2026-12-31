/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.TriangularForm

/-!
# Examples of triangular forms over the field with three elements

The first example fixes the direction of the diagonal ratio: conjugating by `diag(-1, 1)` negates
the upper right entry of a unipotent matrix. Together these two matrices generate a copy of `S₃` in
`GL₂(𝔽₃)`, whose subgroup of order three is the unipotent one.

The second example shows that the order of the central element must be the characteristic in
`MonoidHom.isMulCommutative_of_mem_center_of_orderOf_eq`: the scalar `-1` is central of order two in
the noncommutative group `GL₂(𝔽₃)`.
-/

public section

open Matrix TauCeti

namespace TauCeti.Examples

/-- For `s = diag(-1, 1)` and `u = !![1, 1; 0, 1]` over `𝔽₃`, the conjugate `s u s⁻¹` is
`!![1, -1; 0, 1]`. -/
example : GL2Borel.torusHom (-1, 1) * GL2Borel.unipotentHom (1 : ZMod 3) *
    (GL2Borel.torusHom (-1, 1))⁻¹ = GL2Borel.unipotentHom (-1) := by
  rw [← GL2Borel.unipotentHom_eq_conj]
  simp

/-- `GL₂(𝔽₃)` is not commutative but `-1` is central of order two. -/
example : ¬ IsMulCommutative (GL (Fin 2) (ZMod 3)) ∧
    (-1 : GL (Fin 2) (ZMod 3)) ∈ Subgroup.center (GL (Fin 2) (ZMod 3)) ∧
      orderOf (-1 : GL (Fin 2) (ZMod 3)) = 2 := by
  refine ⟨fun h ↦ ?_, Subgroup.mem_center_iff.2 fun g ↦ by simp, orderOf_eq_prime (by simp) ?_⟩
  · have h01 : (-1 : ZMod 3) = 1 := by
      simpa using congrArg (fun g : GL (Fin 2) (ZMod 3) ↦ g 0 1)
        (mul_comm' (GL2Borel.mk (-1) 1 0) (GL2Borel.mk 1 1 (1 : ZMod 3)))
    exact absurd h01 (by decide)
  · intro h
    have h00 : (-1 : ZMod 3) = 1 := by
      simpa using congrArg (fun g : GL (Fin 2) (ZMod 3) ↦ g 0 0) h
    exact absurd h00 (by decide)

end TauCeti.Examples

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.TensorProduct.KoszulComm
public import TauCeti.LinearAlgebra.ExteriorAlgebra.IntegerGrading

/-!
# The Koszul sign on the exterior algebra of one generator

Let `Λ(x)` be the exterior algebra on one generator `x` of degree one. The Koszul symmetry
`TauCeti.InternalGrading.koszulComm` of `Λ(x) ⊗ Λ(x)` sends `x ⊗ x` to `-(x ⊗ x)`, because it moves
one element of odd degree past another. The unsigned swap `TensorProduct.comm` fixes `x ⊗ x`. When
`2 ≠ 0` in the ground ring, `x ⊗ x` is not its own negative, so the two maps differ: this
computation tells the Koszul symmetry from a swap without the sign.

Here `Λ(x)` is `ExteriorAlgebra R R` with `x = ExteriorAlgebra.ι R 1`, graded by exterior degree
through `TauCeti.ExteriorAlgebra.integerGrading`.
-/

public section

open scoped TensorProduct

namespace TauCeti.KoszulCommChecks

variable (R : Type*) [CommRing R]

/-- The exterior algebra `Λ(x)` on one generator, internally graded by exterior degree. -/
noncomputable abbrev grading : InternalGrading R (ExteriorAlgebra R R) ℤ :=
  .ofDecomposition (ExteriorAlgebra.integerGrading R R)

/-- The generator `x` of `Λ(x)`. -/
noncomputable abbrev x : ExteriorAlgebra R R := ExteriorAlgebra.ι R 1

/-- The generator `x` has degree one. -/
theorem x_mem_grading_piece_one : x R ∈ (grading R).piece 1 := by
  rw [InternalGrading.ofDecomposition_piece]
  exact ExteriorAlgebra.ι_mem_integerGrading_one 1

/-- **The Koszul symmetry of `Λ(x)` sends `x ⊗ x` to `-(x ⊗ x)`.** -/
theorem koszulComm_x_tmul_x :
    (grading R).koszulComm (grading R) (x R ⊗ₜ[R] x R) = -(x R ⊗ₜ[R] x R) := by
  simp [InternalGrading.koszulComm_tmul _ _ (x_mem_grading_piece_one R) (x_mem_grading_piece_one R)]

/-- The unsigned swap of `Λ(x)` fixes `x ⊗ x`. -/
example : TensorProduct.comm R _ _ (x R ⊗ₜ[R] x R) = x R ⊗ₜ[R] x R :=
  TensorProduct.comm_tmul ..

variable {R} in
/-- When `2 ≠ 0` in the ground ring, the Koszul symmetry of `Λ(x)` is not the unsigned swap. -/
theorem koszulComm_ne_comm (h : (2 : R) ≠ 0) :
    (grading R).koszulComm (grading R) ≠ TensorProduct.comm R _ _ := by
  intro heq
  have hx := LinearEquiv.congr_fun heq (x R ⊗ₜ[R] x R)
  rw [koszulComm_x_tmul_x, TensorProduct.comm_tmul] at hx
  -- The product of the two coefficients of `x` is a linear functional with value `1` at `x ⊗ x`.
  have h1 := congrArg (LinearMap.mul' R R ∘ₗ
    TensorProduct.map ExteriorAlgebra.ιInv ExteriorAlgebra.ιInv) hx
  simp [ExteriorAlgebra.ι_leftInverse _, neg_eq_iff_add_eq_zero, one_add_one_eq_two, h] at h1

end TauCeti.KoszulCommChecks

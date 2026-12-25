/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Matrices preserved by a subgroup

For a matrix representation `f`, the matrices `A` with `(f g)ᴴ * A * f g = A` on a subgroup
form a submodule. Over a star ring these are the Gram matrices of the invariant sesquilinear
forms in the standard basis. Enlarging the subgroup shrinks this submodule.
-/

public section

open scoped MatrixGroups

namespace Matrix.GeneralLinearGroup

variable {G ι R : Type*} [Group G] [Fintype ι] [DecidableEq ι] [CommSemiring R] [Star R]
  (f : G →* GL ι R)

/-- The matrices preserved under conjugate-transpose congruence by the image of `K`. -/
def invariantMatrices (K : Subgroup G) : Submodule R (Matrix ι ι R) where
  carrier := {A | ∀ g ∈ K, star (f g).val * A * (f g).val = A}
  zero_mem' g _ := by rw [mul_zero, zero_mul]
  add_mem' {x y} hx hy g hg := by rw [mul_add, add_mul, hx g hg, hy g hg]
  smul_mem' c x hx g hg := by rw [mul_smul_comm, smul_mul_assoc, hx g hg]

@[simp]
theorem mem_invariantMatrices_iff {K : Subgroup G} {A : Matrix ι ι R} :
    A ∈ invariantMatrices f K ↔ ∀ g ∈ K, star (f g).val * A * (f g).val = A :=
  Iff.rfl

/-- Enlarging the subgroup imposes more equations on the matrix. -/
theorem antitone_invariantMatrices : Antitone (invariantMatrices f) := by
  intro K L h A hA
  simp only [mem_invariantMatrices_iff] at hA ⊢
  exact fun g hg ↦ hA g (h hg)

end Matrix.GeneralLinearGroup

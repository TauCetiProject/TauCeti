/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair

/-!
# Orthogonal complements of Lie submodules

`LieSubmodule.orthogonalOfAdjointClosed` bundles the right orthogonal complement of a Lie
submodule when each Lie action operator has a left adjoint given by another Lie action operator.
It uses `LinearMap.IsAdjointPair.apply_mem_orthogonalBilin` to transfer stability under the action
to the complement. For a Lie-invariant form the action of `-x` supplies the adjoint to the action
of `x`, as in Mathlib's `LieAlgebra.InvariantForm.orthogonal`. The underlying `toSubmodule` is
computed by `LieSubmodule.orthogonalOfAdjointClosed_toSubmodule`.
-/

public section

namespace LieSubmodule

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Bracketing `z` on the left by `x` preserves right orthogonality to `N` if the action of
`x` has a left adjoint given by the action of `x'`. -/
theorem lie_mem_orthogonal_of_isAdjointPair {B : LinearMap.BilinForm R M}
    (N : LieSubmodule R L M) {x x' : L}
    (h : LinearMap.IsAdjointPair B B (LieModule.toEnd R L M x') (LieModule.toEnd R L M x))
    {z : M} (hz : z ∈ B.orthogonal N.toSubmodule) : ⁅x, z⁆ ∈ B.orthogonal N.toSubmodule :=
  h.apply_mem_orthogonalBilin (fun _ hy ↦ N.lie_mem hy) hz

variable (N : LieSubmodule R L M) (B : LinearMap.BilinForm R M)
  (hAdj : ∀ x : L, ∃ x' : L, LinearMap.IsAdjointPair B B
    (LieModule.toEnd R L M x') (LieModule.toEnd R L M x))

/-- The right `B`-orthogonal complement of `N` as a Lie submodule, provided each action operator
has a left adjoint given by another action operator. This includes ideals in real inner-product
Lie algebras satisfying that adjoint hypothesis, without a finite-dimensionality assumption. -/
def orthogonalOfAdjointClosed : LieSubmodule R L M where
  __ := B.orthogonal N.toSubmodule
  lie_mem {x _} hz :=
    (hAdj x).elim fun _ hx ↦ N.lie_mem_orthogonal_of_isAdjointPair hx hz

/-- Forgetting the Lie action gives the usual right orthogonal complement. -/
@[simp] theorem orthogonalOfAdjointClosed_toSubmodule :
    (N.orthogonalOfAdjointClosed B hAdj).toSubmodule = B.orthogonal N.toSubmodule := by rfl

/-- Membership in the bundled complement is right orthogonality to every element of `N`. -/
@[simp] theorem mem_orthogonalOfAdjointClosed {z : M} :
    z ∈ N.orthogonalOfAdjointClosed B hAdj ↔ ∀ y ∈ N, B y z = 0 := by
  rw [← LieSubmodule.mem_toSubmodule, orthogonalOfAdjointClosed_toSubmodule]
  exact LinearMap.BilinForm.mem_orthogonal_iff

end LieSubmodule

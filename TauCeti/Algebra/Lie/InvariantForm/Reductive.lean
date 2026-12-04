/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Orthogonal complements of ideals

The theorem `LieIdeal.orthogonal_ideal_of_adjoint_closed` uses
`LinearMap.BilinForm.orthogonal` to show that orthogonality to an ideal is preserved by the
Lie bracket when the adjoint of each inner derivation is again inner. For a Lie-invariant form,
where the adjoint of \`ad x\` is \`ad (-x)\`, this is the setting of
\`LieAlgebra.InvariantForm.orthogonal\`.
-/

public section

namespace LieIdeal

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- If each inner derivation has an inner adjoint with respect to `B`, the right
`B`-orthogonal complement of a Lie ideal `I` is an ideal. This applies to real inner
products without requiring finite dimensionality, and neither symmetry nor nondegeneracy
of the form is needed. -/
theorem lie_mem_orthogonal_of_adjoint_closed {B : LinearMap.BilinForm R L} (I : LieIdeal R L)
    (hAdj : ∀ x : L, ∃ x' : L, LinearMap.IsAdjointPair B B
      (LieAlgebra.ad R L x') (LieAlgebra.ad R L x)) {x z : L}
    (hz : z ∈ B.orthogonal I.toSubmodule) : ⁅x, z⁆ ∈ B.orthogonal I.toSubmodule := by
  obtain ⟨x', hx'⟩ := hAdj x
  refine LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy ↦ ?_
  have hxy : ⁅x', y⁆ ∈ I := I.lie_mem hy
  have hPair : B ⁅x', y⁆ z = B y ⁅x, z⁆ := by
    simpa only [LieAlgebra.ad_apply] using hx' y z
  exact hPair.symm.trans (LinearMap.BilinForm.mem_orthogonal_iff.mp hz _ hxy)

theorem orthogonal_ideal_of_adjoint_closed {B : LinearMap.BilinForm R L} (I : LieIdeal R L)
    (hAdj : ∀ x : L, ∃ x' : L, LinearMap.IsAdjointPair B B
      (LieAlgebra.ad R L x') (LieAlgebra.ad R L x)) :
    ∃ J : LieIdeal R L, J.toSubmodule = B.orthogonal I.toSubmodule := by
  refine ⟨⟨B.orthogonal I.toSubmodule, ?_⟩, rfl⟩
  intro x z hz
  exact lie_mem_orthogonal_of_adjoint_closed I hAdj hz

end LieIdeal

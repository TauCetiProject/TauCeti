/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.PositiveEigenbasis
public import TauCeti.LinearAlgebra.Eigenspace.EigenPart.Nonpositive

/-!
# Positive eigenbases and nonpositive weights

The subspace of nonpositive logarithmic weights is the sum of the eigenspaces
with eigenvalues at most one. The chosen basis gives a coordinate test for
membership, but the subspace depends only on the endomorphism.
-/

public section

namespace Module.End.PositiveEigenbasis

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V]
  {F : Module.End ℝ V}
  (C : PositiveEigenbasis F ι)

/-- A vector belongs to the nonpositive weight space if and only if its expanding
coordinates vanish. -/
theorem mem_nonpositiveWeightSpace {x : V} :
    x ∈ F.nonpositiveWeightSpace ↔ ∀ i, 1 < C.eigenvalue i → C.b.repr x i = 0 := by
  simp [nonpositiveWeightSpace_def, C.b.mem_eigenPart_iff C.apply_basis, C.eigenvalue_pos]

end Module.End.PositiveEigenbasis

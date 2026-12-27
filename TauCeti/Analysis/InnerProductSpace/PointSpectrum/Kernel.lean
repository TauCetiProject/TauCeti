/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PointSpectrum

/-!
# The eigenvalue zero in a point-spectral subspace

The eigenspace of an endomorphism `A` at `0` is its kernel. So, in finite dimension, also selecting
the eigenvalue `0` adds the dimension of the kernel of `A` to that of a point-spectral subspace
(`Module.End.finrank_pointSpectralSubspace_insert_zero`). For instance, the eigenvalues of `A` in
`[0, ∞)`, counted with multiplicity, are the positive ones together with the dimension of the
kernel.
-/

public section

namespace Module.End

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E]
  {A : Module.End 𝕜 E} {Ω : Set ℝ}

/-- In finite dimension, if `0 ∉ Ω`, then the point-spectral subspace selected by `Ω` together with
`0` has the dimension of that selected by `Ω` plus the dimension of the kernel. -/
theorem finrank_pointSpectralSubspace_insert_zero (h : 0 ∉ Ω) :
    Module.finrank 𝕜 (A.pointSpectralSubspace (insert 0 Ω)) =
      Module.finrank 𝕜 (A.pointSpectralSubspace Ω) + Module.finrank 𝕜 (LinearMap.ker A) := by
  rw [Set.insert_eq, finrank_pointSpectralSubspace_union (Set.disjoint_singleton_left.2 h),
    pointSpectralSubspace_singleton, RCLike.ofReal_zero, eigenspace_zero, add_comm]

end Module.End

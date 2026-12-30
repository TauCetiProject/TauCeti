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
kernel. So for a symmetric operator the numbers of negative and of positive eigenvalues and the
dimension of the kernel add up to the dimension of the space, by
`finrank_pointSpectralSubspace_Iio_add_finrank_ker_add_finrank_pointSpectralSubspace_Ioi`
in the namespace `LinearMap.IsSymmetric`.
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

namespace LinearMap.IsSymmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {A : E →ₗ[𝕜] E}

/-- For a symmetric operator on a finite-dimensional space, the number of negative eigenvalues, the
dimension of the kernel and the number of positive eigenvalues, counted with multiplicity, add up to
the dimension of the space. -/
theorem finrank_pointSpectralSubspace_Iio_add_finrank_ker_add_finrank_pointSpectralSubspace_Ioi
    (hA : A.IsSymmetric) :
    Module.finrank 𝕜 (Module.End.pointSpectralSubspace A (Set.Iio 0)) +
        Module.finrank 𝕜 (LinearMap.ker A) +
        Module.finrank 𝕜 (Module.End.pointSpectralSubspace A (Set.Ioi 0)) =
      Module.finrank 𝕜 E := by
  rw [← hA.finrank_pointSpectralSubspace_add_finrank_pointSpectralSubspace_compl (Set.Iio 0),
    Set.compl_Iio, ← Set.insert_Ioi,
    Module.End.finrank_pointSpectralSubspace_insert_zero Set.self_notMem_Ioi, add_assoc,
    add_comm (Module.finrank 𝕜 (LinearMap.ker A))]

end LinearMap.IsSymmetric

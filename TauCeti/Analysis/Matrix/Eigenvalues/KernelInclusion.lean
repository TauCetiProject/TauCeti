/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Kernel inclusion and overlaps of eigenvectors

For Hermitian matrices `A` and `B`, the inclusion `ker B ≤ ker A` is a condition on the pairs of
eigenvectors of `A` and `B` with nonzero overlap
(`Matrix.IsHermitian.ker_mulVecLin_le_iff_forall_inner_ne_zero`). It is the support condition of
the quantum relative entropy, read off from the spectral data.
-/

public section

open scoped InnerProductSpace

namespace Matrix.IsHermitian

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι 𝕜}

/-- For Hermitian matrices, the kernel of `B` lies in the kernel of `A` exactly when every
eigenvector of `B` with eigenvalue zero is orthogonal to all eigenvectors of `A` with nonzero
eigenvalue, for the chosen orthonormal eigenbases. -/
theorem ker_mulVecLin_le_iff_forall_inner_ne_zero (hA : A.IsHermitian) (hB : B.IsHermitian) :
    LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin ↔
      ∀ i j, ⟪hA.eigenvectorBasis i, hB.eigenvectorBasis j⟫_𝕜 ≠ 0 →
        hB.eigenvalues j = 0 → hA.eigenvalues i = 0 := by
  refine ⟨fun h i j ↦ hA.eigenvalues_eq_zero_of_inner_ne_zero hB h, fun h x hx ↦ ?_⟩
  have hBx : toEuclideanLin B (WithLp.toLp 2 x) = 0 := by
    rw [toLpLin_toLp, ← mulVecLin_apply, LinearMap.mem_ker.1 hx, WithLp.toLp_zero]
  suffices hAx : toEuclideanLin A (WithLp.toLp 2 x) = 0 by
    simpa [toLpLin_toLp] using hAx
  refine InnerProductSpace.ext_inner_left_basis hA.eigenvectorBasis.toBasis fun i ↦ ?_
  rw [OrthonormalBasis.coe_toBasis, inner_zero_right, ← isSymmetric_toEuclideanLin_iff.2 hA,
    hA.toEuclideanLin_eigenvectorBasis, inner_smul_left, ← hB.eigenvectorBasis.sum_inner_mul_inner,
    Finset.mul_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  -- The coordinates of `x` vanish off the zero eigenvalues of `B`.
  have hj := isSymmetric_toEuclideanLin_iff.2 hB (hB.eigenvectorBasis j) (WithLp.toLp 2 x)
  rw [hBx, inner_zero_right, hB.toEuclideanLin_eigenvectorBasis, inner_smul_left, mul_eq_zero] at hj
  rcases hj with hj | hj
  · by_cases hij : ⟪hA.eigenvectorBasis i, hB.eigenvectorBasis j⟫_𝕜 = 0
    · simp [hij]
    · simp [h i j hij (by simpa using hj)]
  · simp [hj]

end Matrix.IsHermitian

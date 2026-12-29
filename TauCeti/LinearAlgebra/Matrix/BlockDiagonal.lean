/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Block-diagonal matrices: action, kernel and positivity

The matrix `Matrix.blockDiagonal M` of a family `M k` of matrices acts on vectors block by block.
So kernel inclusions and positive semidefiniteness can be checked on the blocks.

## Main results

* `Matrix.blockDiagonal_mulVec_apply`: the action of a block-diagonal matrix on a vector.
* `Matrix.mem_ker_mulVecLin_blockDiagonal_iff`: the kernel of a block-diagonal matrix, blockwise.
* `Matrix.ker_mulVecLin_blockDiagonal_le_iff`: the kernel of `blockDiagonal σ` is contained in that
  of `blockDiagonal ρ` exactly when this holds for every pair of blocks.
* `Matrix.posSemidef_blockDiagonal_iff`: `blockDiagonal M` is positive semidefinite exactly when
  every block is, for index types of any size. The positive definite case is
  `Matrix.posDef_blockDiagonal_iff`.
-/

public section

namespace Matrix

variable {R l m n o : Type*} [DecidableEq o]

/-- A block-diagonal matrix acts blockwise on vectors. -/
theorem blockDiagonal_mulVec_apply [NonUnitalNonAssocSemiring R] [Fintype n] [Fintype o]
    (M : o → Matrix m n R) (v : n × o → R) (i : m) (k : o) :
    (blockDiagonal M *ᵥ v) (i, k) = (M k *ᵥ fun j ↦ v (j, k)) i := by
  simp [mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type, ite_mul]

/-- A vector lies in the kernel of a block-diagonal matrix exactly when each of its parts lies in
the kernel of the corresponding block. -/
theorem mem_ker_mulVecLin_blockDiagonal_iff [CommSemiring R] [Fintype n] [Fintype o]
    (M : o → Matrix m n R) (v : n × o → R) :
    v ∈ LinearMap.ker (blockDiagonal M).mulVecLin ↔
      ∀ k, (fun j ↦ v (j, k)) ∈ LinearMap.ker (M k).mulVecLin := by
  simp only [LinearMap.mem_ker, mulVecLin_apply, funext_iff, Prod.forall,
    blockDiagonal_mulVec_apply, Pi.zero_apply]
  exact forall_comm

/-- The kernel of `blockDiagonal σ` is contained in that of `blockDiagonal ρ` exactly when the
kernel of every block `σ k` is contained in that of `ρ k`. -/
theorem ker_mulVecLin_blockDiagonal_le_iff [CommSemiring R] [Fintype n] [Fintype o]
    {ρ : o → Matrix l n R} {σ : o → Matrix m n R} :
    LinearMap.ker (blockDiagonal σ).mulVecLin ≤ LinearMap.ker (blockDiagonal ρ).mulVecLin ↔
      ∀ k, LinearMap.ker (σ k).mulVecLin ≤ LinearMap.ker (ρ k).mulVecLin := by
  refine ⟨fun h k v hv ↦ ?_, fun h v hv ↦ (mem_ker_mulVecLin_blockDiagonal_iff ρ v).2
    fun k ↦ h k ((mem_ker_mulVecLin_blockDiagonal_iff σ v).1 hv k)⟩
  -- Extend `v` by zero to the other blocks.
  have hw := (mem_ker_mulVecLin_blockDiagonal_iff ρ fun p ↦ if p.2 = k then v p.1 else 0).1
    (h ((mem_ker_mulVecLin_blockDiagonal_iff σ _).2 fun k' ↦ ?_)) k
  · simpa using hw
  · rcases eq_or_ne k' k with rfl | hk
    · simpa using hv
    · simp only [hk, ite_false]
      exact Submodule.zero_mem _

variable [Ring R] [PartialOrder R] [StarRing R]

/-- **A block-diagonal matrix is positive semidefinite exactly when each of its blocks is.** The
blocks may be infinitely many and of any size. -/
@[simp]
theorem posSemidef_blockDiagonal_iff [AddLeftMono R] {M : o → Matrix m m R} :
    (blockDiagonal M).PosSemidef ↔ ∀ k, (M k).PosSemidef := by
  classical
  refine ⟨fun h k ↦ ?_, fun hM ↦ ?_⟩
  · have hk : (blockDiagonal M).submatrix (fun i ↦ (i, k)) (fun i ↦ (i, k)) = M k := by
      ext i j
      simp
    exact hk ▸ h.submatrix _
  have := IsOrderedAddMonoid.of_addLeftMono (α := R)
  refine posSemidef_iff_submatrix_finset.2 fun s ↦ ?_
  -- Restrict to the finitely many rows and blocks that `s` meets.
  let f : s → s.image Prod.fst × s.image Prod.snd := fun x ↦
    (⟨x.val.1, Finset.mem_image_of_mem _ x.property⟩,
      ⟨x.val.2, Finset.mem_image_of_mem _ x.property⟩)
  have hs : (blockDiagonal M).submatrix ((↑) : s → m × o) (↑) =
      (blockDiagonal fun k : s.image Prod.snd ↦
        (M k).submatrix ((↑) : s.image Prod.fst → m) (↑)).submatrix f f := by
    ext x y
    simp [f, blockDiagonal_apply]
  rw [hs]
  suffices h : (blockDiagonal fun k : s.image Prod.snd ↦
      (M k).submatrix ((↑) : s.image Prod.fst → m) (↑)).PosSemidef from h.submatrix f
  refine .of_dotProduct_mulVec_nonneg
    (isHermitian_blockDiagonal_iff.2 fun k ↦ ((hM k).submatrix _).1) fun x ↦ ?_
  simp only [dotProduct, Fintype.sum_prod_type_right, blockDiagonal_mulVec_apply]
  exact Finset.sum_nonneg fun k _ ↦
    ((hM k).submatrix ((↑) : s.image Prod.fst → m)).dotProduct_mulVec_nonneg fun i ↦ x (i, k)

end Matrix

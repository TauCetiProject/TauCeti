/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Algebra.Star.Pi
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Kernel and range duality for conjugate transposes

Over a field with star `R`, the Fredholm alternative
(`Matrix.mem_range_mulVecLin_iff_forall_vecMul_eq_zero`) identifies kernel inclusion between two
matrices with the same number of columns with the reverse inclusion of the ranges of their
conjugate transposes (`Matrix.ker_mulVecLin_le_iff_range_conjTranspose_le`).

For Hermitian matrices `A` and `B` over a field with star, this identifies `ker A ≤ ker B` with
`range B ≤ range A` and `ker A = ker B` with `range A = range B`. Over any commutative star
semiring, kernel inclusion (respectively equality) transfers left annihilation: if `ker A ≤ ker B`
and `X * A = 0`, then `X * B = 0`, and conversely testing all square left annihilators recovers
`ker A ≤ ker B` (`Matrix.IsHermitian.ker_mulVecLin_le_iff_forall_mul_eq_zero`).
-/

public section

namespace Matrix

section Field

variable {R : Type*} [Field R] [StarRing R]
  {m₁ m₂ n : Type*} [Fintype n]

/-- Over a field with star, the kernel of `A` is contained in the kernel of `B` if and only if
the range of `Bᴴ` is contained in the range of `Aᴴ`. -/
theorem ker_mulVecLin_le_iff_range_conjTranspose_le [Fintype m₁] [Fintype m₂]
    (A : Matrix m₁ n R) (B : Matrix m₂ n R) :
    LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin ↔
      LinearMap.range Bᴴ.mulVecLin ≤ LinearMap.range Aᴴ.mulVecLin := by
  constructor
  · intro hker y hy
    obtain ⟨u, rfl⟩ := hy
    rw [mem_range_mulVecLin_iff_forall_vecMul_eq_zero]
    intro z hz
    rw [vecMul_conjTranspose, star_eq_zero] at hz
    have hkerz : star z ∈ LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      exact hz
    have hBz : B *ᵥ star z = 0 := by
      have := hker hkerz
      rwa [LinearMap.mem_ker, mulVecLin_apply] at this
    have hzB : z ᵥ* Bᴴ = 0 := by rw [vecMul_conjTranspose, hBz, star_zero]
    rw [mulVecLin_apply, dotProduct_mulVec, hzB, zero_dotProduct]
  · intro hrange x hx
    rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
    obtain ⟨G, hG⟩ := exists_mul_eq_of_range_le (fun j ↦ hrange (col_mem_range_mulVecLin Bᴴ j))
    have hG' : Gᴴ * A = B := by
      simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using congrArg conjTranspose hG
    rw [← hG', ← mulVec_mulVec, hx, mulVec_zero]

/-- Over a field with star, `A` and `B` have the same kernel if and only if `Aᴴ` and `Bᴴ` have
the same range. -/
theorem ker_mulVecLin_eq_iff_range_conjTranspose_eq [Fintype m₁] [Fintype m₂]
    (A : Matrix m₁ n R) (B : Matrix m₂ n R) :
    LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin ↔
      LinearMap.range Aᴴ.mulVecLin = LinearMap.range Bᴴ.mulVecLin := by
  rw [le_antisymm_iff, le_antisymm_iff, ker_mulVecLin_le_iff_range_conjTranspose_le,
    ker_mulVecLin_le_iff_range_conjTranspose_le, and_comm]

/-- For Hermitian matrices over a field with star, `ker A ≤ ker B` if and only if
`range B ≤ range A`. -/
theorem IsHermitian.ker_mulVecLin_le_iff_range_mulVecLin_le {A B : Matrix n n R}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin ↔
      LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin := by
  simpa only [hA.eq, hB.eq] using ker_mulVecLin_le_iff_range_conjTranspose_le A B

/-- For Hermitian matrices over a field with star, `ker A = ker B` if and only if
`range A = range B`. -/
theorem IsHermitian.ker_mulVecLin_eq_iff_range_mulVecLin_eq {A B : Matrix n n R}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin ↔
      LinearMap.range A.mulVecLin = LinearMap.range B.mulVecLin := by
  simpa only [hA.eq, hB.eq] using ker_mulVecLin_eq_iff_range_conjTranspose_eq A B

end Field

section CommSemiring

variable {R : Type*} [CommSemiring R] [StarRing R]
  {n : Type*} [Fintype n]

/-- For Hermitian matrices `A` and `B` over a commutative star semiring with `ker A ≤ ker B`,
every matrix `X` that annihilates `A` on the left also annihilates `B`. -/
theorem IsHermitian.mul_eq_zero_of_ker_mulVecLin_le {m₁ : Type*} {A B : Matrix n n R}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hker : LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin)
    {X : Matrix m₁ n R} (hX : X * A = 0) : X * B = 0 := by
  have hAX : A * Xᴴ = 0 := by
    have := congrArg (fun M : Matrix m₁ n R ↦ Mᴴ) hX
    simpa only [conjTranspose_mul, hA.eq, conjTranspose_zero] using this
  have hBX : B * Xᴴ = 0 := by
    ext i j
    have hcol : Xᴴ.col j ∈ LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, ← col_mul_eq_mulVec_col, hAX, Matrix.col_zero,
        Pi.zero_apply]
    have hBcol : B *ᵥ Xᴴ.col j = 0 := by
      have := hker hcol
      rwa [LinearMap.mem_ker, mulVecLin_apply] at this
    simpa only [← col_mul_eq_mulVec_col, col_apply, Matrix.zero_apply, Pi.zero_apply] using
      congrFun hBcol i
  have := congrArg (fun M : Matrix n m₁ R ↦ Mᴴ) hBX
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hB.eq, conjTranspose_zero] using this

/-- For Hermitian matrices `A` and `B` over a commutative star semiring with `ker A = ker B`, a
matrix `X` annihilates `A` on the left if and only if it annihilates `B`. -/
theorem IsHermitian.mul_eq_zero_iff_of_ker_mulVecLin_eq {m₁ : Type*} {A B : Matrix n n R}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hker : LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin)
    (X : Matrix m₁ n R) : X * A = 0 ↔ X * B = 0 :=
  ⟨hA.mul_eq_zero_of_ker_mulVecLin_le hB hker.le,
    hB.mul_eq_zero_of_ker_mulVecLin_le hA hker.symm.le⟩

/-- For Hermitian matrices `A` and `B` over a commutative star semiring, `ker A ≤ ker B` if and
only if every square matrix `X` that annihilates `A` on the left also annihilates `B`. -/
theorem IsHermitian.ker_mulVecLin_le_iff_forall_mul_eq_zero {A B : Matrix n n R}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin ↔
      ∀ X : Matrix n n R, X * A = 0 → X * B = 0 := by
  refine ⟨fun hker _ hX ↦ hA.mul_eq_zero_of_ker_mulVecLin_le hB hker hX, fun h v hv ↦ ?_⟩
  rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
  have hmul (M : Matrix n n R) (hM : M.IsHermitian) :
      replicateRow n (star v) * M = replicateRow n (star (M *ᵥ v)) := by
    rw [← replicateRow_vecMul, star_mulVec, hM.eq]
  have hA0 : replicateRow n (star v) * A = 0 := by
    rw [hmul A hA, hv, star_zero, replicateRow_zero]
  have hB0 : replicateRow n (star (B *ᵥ v)) = 0 := by
    rw [← hmul B hB]
    exact h _ hA0
  funext j
  have hj := congrFun (congrFun hB0 j) j
  simpa only [replicateRow_apply, Matrix.zero_apply, Pi.zero_apply, Pi.star_apply,
    star_eq_zero] using hj

end CommSemiring

end Matrix

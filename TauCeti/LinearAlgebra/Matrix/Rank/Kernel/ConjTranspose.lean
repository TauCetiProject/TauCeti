/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Algebra.Star.Pi
import TauCeti.LinearAlgebra.Matrix.MulVec.Kernel
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Kernel and range duality for conjugate transposes

Over a field with star `R`, the Fredholm alternative
(`Matrix.mem_range_mulVecLin_iff_forall_vecMul_eq_zero`) identifies kernel inclusion between two
matrices with the same number of columns with the reverse inclusion of the ranges of their
conjugate transposes (`Matrix.ker_mulVecLin_le_iff_range_conjTranspose_le`).

For Hermitian matrices `A` and `B` over a field with star, this identifies `ker A ≤ ker B` with
`range B ≤ range A` and `ker A = ker B` with `range A = range B`. Over any commutative star
semiring, kernel inclusion (respectively equality) between rectangular matrices `A` and `B` with
the same number of columns transfers left annihilation of conjugate transposes: if
`ker A ≤ ker B` and `X * Aᴴ = 0`, then `X * Bᴴ = 0`, and conversely testing all square left
annihilators recovers `ker A ≤ ker B`
(`Matrix.ker_mulVecLin_le_iff_forall_mul_conjTranspose_eq_zero`),
with Hermitian specializations (`Matrix.IsHermitian.mul_eq_zero_of_ker_mulVecLin_le`,
`Matrix.IsHermitian.mul_eq_zero_iff_of_ker_mulVecLin_eq`, and
`Matrix.IsHermitian.ker_mulVecLin_le_iff_forall_mul_eq_zero`).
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
  {m₁ m₂ n : Type*} [Fintype n]

/-- Over a commutative star semiring, if `ker A ≤ ker B`, every matrix `X` that annihilates `Aᴴ`
on the left also annihilates `Bᴴ`. -/
theorem mul_conjTranspose_eq_zero_of_ker_mulVecLin_le {k : Type*} {A : Matrix m₁ n R}
    {B : Matrix m₂ n R} (hker : LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin)
    {X : Matrix k n R} (hX : X * Aᴴ = 0) : X * Bᴴ = 0 := by
  rw [← conjTranspose_eq_zero, conjTranspose_mul, conjTranspose_conjTranspose] at hX ⊢
  exact mul_eq_zero_of_ker_mulVecLin_le hker hX

/-- Over a commutative star semiring, if `ker A = ker B`, a matrix `X` annihilates `Aᴴ` on the
left if and only if it annihilates `Bᴴ`. -/
theorem mul_conjTranspose_eq_zero_iff_of_ker_mulVecLin_eq {k : Type*} {A : Matrix m₁ n R}
    {B : Matrix m₂ n R} (hker : LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin)
    (X : Matrix k n R) : X * Aᴴ = 0 ↔ X * Bᴴ = 0 :=
  ⟨mul_conjTranspose_eq_zero_of_ker_mulVecLin_le hker.le,
    mul_conjTranspose_eq_zero_of_ker_mulVecLin_le hker.symm.le⟩

/-- Over a commutative star semiring, `ker A ≤ ker B` if and only if every square matrix `X` that
annihilates `Aᴴ` on the left also annihilates `Bᴴ`. -/
theorem ker_mulVecLin_le_iff_forall_mul_conjTranspose_eq_zero
    (A : Matrix m₁ n R) (B : Matrix m₂ n R) :
    LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin ↔
      ∀ X : Matrix n n R, X * Aᴴ = 0 → X * Bᴴ = 0 := by
  refine ⟨fun hker _ hX ↦ mul_conjTranspose_eq_zero_of_ker_mulVecLin_le hker hX, fun h v hv ↦ ?_⟩
  rcases isEmpty_or_nonempty n with _ | ⟨⟨i₀⟩⟩
  · rw [LinearMap.mem_ker, mulVecLin_apply]
    funext j
    simp [mulVec, dotProduct]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    have hA0 : replicateRow n (star v) * Aᴴ = 0 := by
      rw [← replicateRow_vecMul, vecMul_conjTranspose, star_star, hv, star_zero, replicateRow_zero]
    have hB0 : replicateRow n (star (B *ᵥ v)) = 0 := by
      rw [← star_star v, ← vecMul_conjTranspose, replicateRow_vecMul]
      exact h _ hA0
    funext j
    have hj := congrFun (congrFun hB0 i₀) j
    simpa only [replicateRow_apply, Matrix.zero_apply, Pi.zero_apply, Pi.star_apply,
      star_eq_zero] using hj

/-- For Hermitian matrices `A` and `B` over a commutative star semiring with `ker A ≤ ker B`,
every matrix `X` that annihilates `A` on the left also annihilates `B`. -/
theorem IsHermitian.mul_eq_zero_of_ker_mulVecLin_le {k : Type*} {A B : Matrix n n R}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hker : LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin)
    {X : Matrix k n R} (hX : X * A = 0) : X * B = 0 := by
  have hX' : X * Aᴴ = 0 := by simpa only [hA.eq] using hX
  simpa only [hB.eq] using mul_conjTranspose_eq_zero_of_ker_mulVecLin_le hker hX'

/-- For Hermitian matrices `A` and `B` over a commutative star semiring with `ker A = ker B`, a
matrix `X` annihilates `A` on the left if and only if it annihilates `B`. -/
theorem IsHermitian.mul_eq_zero_iff_of_ker_mulVecLin_eq {k : Type*} {A B : Matrix n n R}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hker : LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin)
    (X : Matrix k n R) : X * A = 0 ↔ X * B = 0 := by
  simpa only [hA.eq, hB.eq] using mul_conjTranspose_eq_zero_iff_of_ker_mulVecLin_eq hker X

/-- For Hermitian matrices `A` and `B` over a commutative star semiring, `ker A ≤ ker B` if and
only if every square matrix `X` that annihilates `A` on the left also annihilates `B`. -/
theorem IsHermitian.ker_mulVecLin_le_iff_forall_mul_eq_zero {A B : Matrix n n R}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin ↔
      ∀ X : Matrix n n R, X * A = 0 → X * B = 0 := by
  simpa only [hA.eq, hB.eq] using ker_mulVecLin_le_iff_forall_mul_conjTranspose_eq_zero A B

end CommSemiring

end Matrix

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Kernel and range duality for conjugate transposes

Over a field with star `R`, the Fredholm alternative
(`Matrix.mem_range_mulVecLin_iff_forall_vecMul_eq_zero`) identifies kernel inclusion between two
matrices with the same number of columns with the reverse inclusion of the ranges of their
conjugate transposes (`Matrix.ker_mulVecLin_le_iff_range_conjTranspose_le`).

For Hermitian matrices `A` and `B`, this identifies `ker A ≤ ker B` with `range B ≤ range A` and
`ker A = ker B` with `range A = range B`. It also transfers left annihilation: if `ker A ≤ ker B`
and `X * A = 0`, then `X * B = 0`.
-/

public section

namespace Matrix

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
    rw [vecMul_conjTranspose] at hz
    have hAz : A *ᵥ star z = 0 := funext fun i ↦ by simpa using congrFun hz i
    have hBz : B *ᵥ star z = 0 := hker hAz
    have hzB : z ᵥ* Bᴴ = 0 := funext fun i ↦ by
      simp [vecMul_conjTranspose, hBz]
    rw [mulVecLin_apply, dotProduct_mulVec, hzB, zero_dotProduct]
  · intro hrange x hx
    rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
    have hstar : star x ᵥ* Bᴴ = 0 := by
      classical
      ext u
      obtain ⟨v, hv⟩ := hrange ⟨Pi.single u 1, rfl⟩
      have h0 : (star x ᵥ* Bᴴ) ⬝ᵥ Pi.single u 1 = 0 := calc
        (star x ᵥ* Bᴴ) ⬝ᵥ Pi.single u 1 = star x ⬝ᵥ (Bᴴ *ᵥ Pi.single u 1) :=
          (dotProduct_mulVec _ _ _).symm
        _ = star x ⬝ᵥ (Aᴴ *ᵥ v) := by rw [← mulVecLin_apply, ← hv, mulVecLin_apply]
        _ = (star x ᵥ* Aᴴ) ⬝ᵥ v := dotProduct_mulVec _ _ _
        _ = 0 := by
          have hA' : star x ᵥ* Aᴴ = 0 := funext fun i ↦ by
            have : (star (star x) : n → R) = x := funext fun j ↦ star_star (x j)
            simp [vecMul_conjTranspose, this, hx]
          rw [hA', zero_dotProduct]
      simpa [dotProduct_single_one] using h0
    have hss : (star (star x) : n → R) = x := funext fun j ↦ star_star (x j)
    rw [vecMul_conjTranspose, hss] at hstar
    exact funext fun i ↦ by simpa using congrFun hstar i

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

/-- For Hermitian matrices `A` and `B` over a field with star with `ker A ≤ ker B`, every
matrix `X` that annihilates `A` on the left also annihilates `B`. -/
theorem IsHermitian.mul_eq_zero_of_ker_mulVecLin_le {A B : Matrix n n R}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hker : LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin)
    {X : Matrix m₁ n R} (hX : X * A = 0) : X * B = 0 := by
  rw [mul_eq_zero_iff_range_mulVecLin_le_ker] at hX ⊢
  exact ((hA.ker_mulVecLin_le_iff_range_mulVecLin_le hB).mp hker).trans hX

/-- For Hermitian matrices `A` and `B` over a field with star with `ker A = ker B`, a matrix
`X` annihilates `A` on the left if and only if it annihilates `B`. -/
theorem IsHermitian.mul_eq_zero_iff_of_ker_mulVecLin_eq {A B : Matrix n n R}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hker : LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin)
    (X : Matrix m₁ n R) : X * A = 0 ↔ X * B = 0 :=
  ⟨hA.mul_eq_zero_of_ker_mulVecLin_le hB hker.le,
    hB.mul_eq_zero_of_ker_mulVecLin_le hA hker.symm.le⟩

end Matrix

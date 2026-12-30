/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Kernel and range duality for conjugate transposes

Over a star-ordered field `R` (such as `ℚ`, `ℝ`, or `ℂ` with `ComplexOrder`), the kernel of a
matrix `A` and the range of its conjugate transpose `Aᴴ` are complementary subspaces
(`Matrix.isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose`). Consequently, kernel inclusion
between two matrices with the same number of columns is equivalent to the reverse inclusion of
the ranges of their conjugate transposes
(`Matrix.ker_mulVecLin_le_iff_range_conjTranspose_le`).

For Hermitian matrices `A` and `B`, this identifies `ker A ≤ ker B` with `range B ≤ range A` and
`ker A = ker B` with `range A = range B`. It also transfers left annihilation: if `ker A ≤ ker B`
and `X * A = 0`, then `X * B = 0`.
-/

public section

namespace Matrix

variable {R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  {m₁ m₂ n : Type*} [Fintype n]

/-- Over a star-ordered field, the kernel of `A` is contained in the kernel of `B` if and only if
the range of `Bᴴ` is contained in the range of `Aᴴ`. -/
theorem ker_mulVecLin_le_iff_range_conjTranspose_le [Fintype m₁] [Fintype m₂]
    (A : Matrix m₁ n R) (B : Matrix m₂ n R) :
    LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin ↔
      LinearMap.range Bᴴ.mulVecLin ≤ LinearMap.range Aᴴ.mulVecLin := by
  constructor
  · intro hker y hy
    obtain ⟨u, rfl⟩ := hy
    have hcod := (isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose A).codisjoint
    have hmem : Bᴴ.mulVecLin u ∈ LinearMap.ker A.mulVecLin ⊔ LinearMap.range Aᴴ.mulVecLin := by
      rw [hcod.eq_top]; trivial
    obtain ⟨k, hk, r, hr, hkr⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨v, rfl⟩ := hr
    have hk0 : k = 0 := by
      rw [← dotProduct_star_self_eq_zero]
      have hkeq : k = Bᴴ *ᵥ u - Aᴴ *ᵥ v := eq_sub_of_add_eq hkr
      calc
        star k ⬝ᵥ k = star k ⬝ᵥ (Bᴴ *ᵥ u) - star k ⬝ᵥ (Aᴴ *ᵥ v) := by
          rw [hkeq, dotProduct_sub]
        _ = star (B *ᵥ k) ⬝ᵥ u - star (A *ᵥ k) ⬝ᵥ v := by
          rw [← star_mulVec_dotProduct, ← star_mulVec_dotProduct]
        _ = 0 := by
          have hBk : B *ᵥ k = 0 := hker hk
          have hAk : A *ᵥ k = 0 := hk
          simp [hBk, hAk]
    rw [← hkr, hk0, zero_add]
    exact ⟨v, rfl⟩
  · intro hrange x hx
    rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
    obtain ⟨v, hv⟩ := hrange ⟨B *ᵥ x, rfl⟩
    rw [← dotProduct_star_self_eq_zero]
    calc
      star (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = star x ⬝ᵥ (Bᴴ *ᵥ (B *ᵥ x)) := by
        rw [star_mulVec_dotProduct]
      _ = star x ⬝ᵥ (Aᴴ *ᵥ v) := by rw [← mulVecLin_apply, ← hv, mulVecLin_apply]
      _ = star (A *ᵥ x) ⬝ᵥ v := by rw [← star_mulVec_dotProduct]
      _ = 0 := by simp [hx]

/-- Over a star-ordered field, `A` and `B` have the same kernel if and only if `Aᴴ` and `Bᴴ` have
the same range. -/
theorem ker_mulVecLin_eq_iff_range_conjTranspose_eq [Fintype m₁] [Fintype m₂]
    (A : Matrix m₁ n R) (B : Matrix m₂ n R) :
    LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin ↔
      LinearMap.range Aᴴ.mulVecLin = LinearMap.range Bᴴ.mulVecLin := by
  rw [le_antisymm_iff, le_antisymm_iff, ker_mulVecLin_le_iff_range_conjTranspose_le,
    ker_mulVecLin_le_iff_range_conjTranspose_le, and_comm]

/-- For Hermitian matrices over a star-ordered field, `ker A ≤ ker B` if and only if
`range B ≤ range A`. -/
theorem IsHermitian.ker_mulVecLin_le_iff_range_mulVecLin_le {A B : Matrix n n R}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin ↔
      LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin := by
  simpa only [hA.eq, hB.eq] using ker_mulVecLin_le_iff_range_conjTranspose_le A B

/-- For Hermitian matrices over a star-ordered field, `ker A = ker B` if and only if
`range A = range B`. -/
theorem IsHermitian.ker_mulVecLin_eq_iff_range_mulVecLin_eq {A B : Matrix n n R}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin ↔
      LinearMap.range A.mulVecLin = LinearMap.range B.mulVecLin := by
  simpa only [hA.eq, hB.eq] using ker_mulVecLin_eq_iff_range_conjTranspose_eq A B

/-- For Hermitian matrices `A` and `B` over a star-ordered field with `ker A ≤ ker B`, every
matrix `X` that annihilates `A` on the left also annihilates `B`. -/
theorem IsHermitian.mul_eq_zero_of_ker_mulVecLin_le {A B : Matrix n n R}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hker : LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin)
    {X : Matrix m₁ n R} (hX : X * A = 0) : X * B = 0 := by
  rw [mul_eq_zero_iff_range_mulVecLin_le_ker] at hX ⊢
  exact ((hA.ker_mulVecLin_le_iff_range_mulVecLin_le hB).mp hker).trans hX

/-- For Hermitian matrices `A` and `B` over a star-ordered field with `ker A = ker B`, a matrix
`X` annihilates `A` on the left if and only if it annihilates `B`. -/
theorem IsHermitian.mul_eq_zero_iff_of_ker_mulVecLin_eq {A B : Matrix n n R}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hker : LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin)
    (X : Matrix m₁ n R) : X * A = 0 ↔ X * B = 0 :=
  ⟨hA.mul_eq_zero_of_ker_mulVecLin_le hB hker.le,
    hB.mul_eq_zero_of_ker_mulVecLin_le hA hker.symm.le⟩

end Matrix

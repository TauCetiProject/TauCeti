/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.LinearAlgebra.LinearMap.Ker

/-!
# Kernel inclusions of matrix actions

Criteria for an inclusion `ker σ ≤ ker ρ` of the kernels of the actions `mulVecLin` of
matrices, as used for the support condition of a relative entropy.

## Main results

* `Matrix.ker_mulVecLin_smul`: over a commutative semiring without zero divisors, scaling a
  matrix by a nonzero scalar preserves the kernel of its action `mulVecLin`.
* `Matrix.mul_eq_zero_of_ker_mulVecLin_le`: if `ker A ≤ ker B` over a commutative semiring,
  every matrix `Y` annihilated by `A` on the left is also annihilated by `B`.
* `Matrix.ker_mulVecLin_diagonal_le_iff`: the kernel of `diagonal d` is contained in that of `A`
  exactly when every column `i` of `A` with `d i = 0` vanishes.
* `Matrix.ker_mulVecLin_diagonal_kronecker_le_iff`: the inclusion for a diagonal Kronecker
  product splits into the two factor inclusions when both target matrices are nonzero.
* `Matrix.ker_mulVecLin_mul_mul_conjTranspose_le_iff`: for `V` with `Vᴴ * V = 1`, the kernel of
  `V * σ * Vᴴ` is contained in that of `V * ρ * Vᴴ` exactly when the kernel of `σ` is contained
  in that of `ρ`.
-/

public section

open scoped Kronecker

namespace Matrix

variable {R : Type*} [CommSemiring R] {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The kernel of `diagonal d` is contained in that of `A` exactly when every column `i` of `A`
with `d i = 0` vanishes. -/
theorem ker_mulVecLin_diagonal_le_iff [NoZeroDivisors R] {d : ι → R}
    {A : Matrix κ ι R} :
    LinearMap.ker (diagonal d).mulVecLin ≤ LinearMap.ker A.mulVecLin ↔
      ∀ i, d i = 0 → ∀ k, A k i = 0 := by
  refine ⟨fun h i hi k ↦ ?_, fun h v hv ↦ ?_⟩
  · have hmem : Pi.single i 1 ∈ LinearMap.ker (diagonal d).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, diagonal_mulVec_single, hi, zero_mul, Pi.single_zero]
    have h' := h hmem
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_single_one] at h'
    exact congr_fun h' k
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    ext k
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj := congr_fun hv j
    rw [mulVec_diagonal, Pi.zero_apply] at hj
    rcases mul_eq_zero.1 hj with h0 | h0
    · simp [h j h0 k]
    · simp [h0]

/-- For nonzero matrices `A` and `B`, the kernel inclusion for a diagonal Kronecker product
against `A ⊗ₖ B` holds exactly when both factor inclusions hold. -/
theorem ker_mulVecLin_diagonal_kronecker_le_iff [NoZeroDivisors R] [Fintype κ] [DecidableEq κ]
    {m n : Type*} {A : Matrix m ι R} {B : Matrix n κ R} (h₁ : A ≠ 0) (h₂ : B ≠ 0)
    (d₁ : ι → R) (d₂ : κ → R) :
    LinearMap.ker (diagonal d₁ ⊗ₖ diagonal d₂).mulVecLin ≤ LinearMap.ker (A ⊗ₖ B).mulVecLin ↔
      LinearMap.ker (diagonal d₁).mulVecLin ≤ LinearMap.ker A.mulVecLin ∧
        LinearMap.ker (diagonal d₂).mulVecLin ≤ LinearMap.ker B.mulVecLin := by
  obtain ⟨a₁, i₁, ha₁⟩ : ∃ a i, A a i ≠ 0 := by
    by_contra! h
    exact h₁ (ext h)
  obtain ⟨a₂, i₂, ha₂⟩ : ∃ a i, B a i ≠ 0 := by
    by_contra! h
    exact h₂ (ext h)
  simp only [diagonal_kronecker_diagonal, ker_mulVecLin_diagonal_le_iff, Prod.forall,
    kronecker_apply, mul_eq_zero]
  refine ⟨fun h ↦ ⟨fun i hi a ↦ ?_, fun j hj b ↦ ?_⟩, ?_⟩
  · exact (h i i₂ (.inl hi) a a₂).resolve_right ha₂
  · exact (h i₁ j (.inr hj) a₁ b).resolve_left ha₁
  · rintro ⟨k₁, k₂⟩ i j (hi | hj) a b
    exacts [.inl (k₁ i hi a), .inr (k₂ j hj b)]

/-- **Kernels under an isometric conjugation.** For `V` with `Vᴴ * V = 1`, the kernel of
`V * σ * Vᴴ` is contained in that of `V * ρ * Vᴴ` exactly when the kernel of `σ` is contained in
that of `ρ`. -/
theorem ker_mulVecLin_mul_mul_conjTranspose_le_iff [Star R] [Fintype κ] {V : Matrix κ ι R}
    (hV : Vᴴ * V = 1) {ρ σ : Matrix ι ι R} :
    LinearMap.ker (V * σ * Vᴴ).mulVecLin ≤ LinearMap.ker (V * ρ * Vᴴ).mulVecLin ↔
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
  -- `Vᴴ * (V * X * Vᴴ) = X * Vᴴ` and `(V * X * Vᴴ) * V = V * X`.
  have hl (X : Matrix ι ι R) (w : κ → R) : Vᴴ *ᵥ ((V * X * Vᴴ) *ᵥ w) = X *ᵥ (Vᴴ *ᵥ w) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  have hr (X : Matrix ι ι R) (v : ι → R) : (V * X * Vᴴ) *ᵥ (V *ᵥ v) = V *ᵥ (X *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, hV, Matrix.mul_one]
  refine ⟨fun h v hv ↦ ?_, fun h w hw ↦ ?_⟩
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    have h' := h (show V *ᵥ v ∈ LinearMap.ker (V * σ * Vᴴ).mulVecLin by
      rw [LinearMap.mem_ker, mulVecLin_apply, hr, hv, mulVec_zero])
    rw [LinearMap.mem_ker, mulVecLin_apply, hr] at h'
    rw [← one_mulVec (ρ *ᵥ v), ← hV, ← mulVec_mulVec, h', mulVec_zero]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hw ⊢
    have h' := h (show Vᴴ *ᵥ w ∈ LinearMap.ker σ.mulVecLin by
      rw [LinearMap.mem_ker, mulVecLin_apply, ← hl, hw, mulVec_zero])
    rw [LinearMap.mem_ker, mulVecLin_apply] at h'
    rw [← mulVec_mulVec, ← mulVec_mulVec, h', mulVec_zero]

end Matrix

namespace Matrix

/-- Over a commutative semiring without zero divisors, scaling a matrix by a nonzero scalar
preserves the kernel of `mulVecLin`. -/
theorem ker_mulVecLin_smul {R m n : Type*} [CommSemiring R] [NoZeroDivisors R] [Fintype n]
    (M : Matrix m n R) {c : R} (hc : c ≠ 0) :
    LinearMap.ker (c • M).mulVecLin = LinearMap.ker M.mulVecLin := by
  let _ : NoZeroSMulDivisors R (m → R) :=
    ⟨fun h ↦ or_iff_not_imp_left.mpr fun ha ↦
      funext fun i ↦ (mul_eq_zero.mp (congrFun h i)).resolve_left ha⟩
  -- `Matrix.mulVecLin` is an abbreviation for `Matrix.mulVecBilin R R`.
  have hsmul : (c • M).mulVecLin = c • M.mulVecLin := by
    simp only [mulVecLin, map_smul]
  rw [hsmul, LinearMap.ker_smul_of_ne_zero _ hc]

/-- If `ker A ≤ ker B` over a commutative semiring, every matrix `Y` annihilated by `A` on
the left is also annihilated by `B`. -/
theorem mul_eq_zero_of_ker_mulVecLin_le {R m₁ m₂ n k : Type*} [CommSemiring R] [Fintype n]
    {A : Matrix m₁ n R} {B : Matrix m₂ n R}
    (hker : LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin)
    {Y : Matrix n k R} (hY : A * Y = 0) : B * Y = 0 := by
  ext i j
  have hcol : Y.col j ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, ← col_mul_eq_mulVec_col, hY, Matrix.col_zero,
      Pi.zero_apply]
  have hBcol : B *ᵥ Y.col j = 0 := by
    have := hker hcol
    rwa [LinearMap.mem_ker, mulVecLin_apply] at this
  simpa only [← col_mul_eq_mulVec_col, col_apply, Matrix.zero_apply, Pi.zero_apply] using
    congrFun hBcol i

end Matrix

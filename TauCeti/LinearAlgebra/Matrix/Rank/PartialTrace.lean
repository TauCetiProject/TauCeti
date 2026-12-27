/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.LinearAlgebra.Matrix.Rank.Factorization

/-!
# Submultiplicativity of rank under partial traces

For a Gram matrix `N * Nᴴ` (or `Nᴴ * N`) on a bipartite index `m × n` over a star-ordered field,
the rank is at most the product of the ranks of its two partial traces:

  `(N * Nᴴ).rank ≤ (N * Nᴴ).partialTraceRight.rank * (N * Nᴴ).partialTraceLeft.rank`.

Equivalently, for any positive semidefinite bipartite matrix `ρ` over `ℝ` or `ℂ`,
`ρ.rank ≤ ρ.partialTraceRight.rank * ρ.partialTraceLeft.rank`
(`Matrix.PosSemidef.rank_le_rank_partialTraceRight_mul_rank_partialTraceLeft`). This is the
rank-submultiplicativity counterpart of the subadditivity of von Neumann entropy.

The proof obtains left-fixing products `U₁ * W₁` and `U₂ * W₂` of ranks equal to those of the two
partial traces (`Matrix.exists_mul_mul_eq_self_of_rank_le`), lifts each left-fixing relation from
the partial trace to `N` via `Matrix.mul_self_mul_conjTranspose_eq_zero`, and composes them to
factor `N` through `U₁ ⊗ₖ U₂`.

## Main results

* `Matrix.rank_self_mul_conjTranspose_le_rank_partialTrace`:
  `(N * Nᴴ).rank ≤ (N * Nᴴ).partialTraceRight.rank * (N * Nᴴ).partialTraceLeft.rank`.
* `Matrix.rank_conjTranspose_mul_self_le_rank_partialTrace`:
  `(Nᴴ * N).rank ≤ (Nᴴ * N).partialTraceRight.rank * (Nᴴ * N).partialTraceLeft.rank`.
* `Matrix.PosSemidef.rank_le_rank_partialTraceRight_mul_rank_partialTraceLeft`:
  `ρ.rank ≤ ρ.partialTraceRight.rank * ρ.partialTraceLeft.rank` for positive semidefinite `ρ`.
-/

public section

open scoped ComplexOrder Kronecker

namespace Matrix

/-- Over a star-ordered ring with a proper star, if `P` fixes `A * Aᴴ` on the left then `P` fixes
`A` on the left. -/
private theorem mul_eq_self_of_mul_self_mul_conjTranspose {R m k : Type*} [Ring R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] [IsProperStar R] [Fintype m] [Fintype k]
    {P : Matrix m m R} {A : Matrix m k R} (hP : P * (A * Aᴴ) = A * Aᴴ) :
    P * A = A := by
  classical
  have h0 : (P - 1) * A = 0 :=
    (mul_self_mul_conjTranspose_eq_zero A (P - 1)).mp <| by
      rw [Matrix.sub_mul, Matrix.one_mul, hP, sub_self]
  rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0

/-- If `P` fixes `(N * Nᴴ).partialTraceRight` on the left, then `P ⊗ₖ 1` fixes `N` on the left. -/
private theorem kronecker_one_mul_eq_self_of_mul_partialTraceRight {R m n k : Type*} [Ring R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] [IsProperStar R] [Fintype m] [Fintype n]
    [Fintype k] [DecidableEq n] {P : Matrix m m R} {N : Matrix (m × n) k R}
    (hP : P * (N * Nᴴ).partialTraceRight = (N * Nᴴ).partialTraceRight) :
    (P ⊗ₖ (1 : Matrix n n R)) * N = N := by
  let N_L : Matrix m (n × k) R := Matrix.of fun i p ↦ N (i, p.fst) p.snd
  have hNL : N_L * N_Lᴴ = (N * Nᴴ).partialTraceRight := by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, N_L, of_apply, partialTraceRight_apply,
      Fintype.sum_prod_type]
  have hfix : P * N_L = N_L :=
    mul_eq_self_of_mul_self_mul_conjTranspose (hNL.symm ▸ hP)
  ext ⟨i, b⟩ s
  have h1 := congrFun (congrFun hfix i) (b, s)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, N_L, of_apply] at h1 ⊢
  exact h1

/-- If `P` fixes `(N * Nᴴ).partialTraceLeft` on the left, then `1 ⊗ₖ P` fixes `N` on the left. -/
private theorem one_kronecker_mul_eq_self_of_mul_partialTraceLeft {R m n k : Type*} [Ring R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] [IsProperStar R] [Fintype m] [Fintype n]
    [Fintype k] [DecidableEq m] {P : Matrix n n R} {N : Matrix (m × n) k R}
    (hP : P * (N * Nᴴ).partialTraceLeft = (N * Nᴴ).partialTraceLeft) :
    ((1 : Matrix m m R) ⊗ₖ P) * N = N := by
  let N_R : Matrix n (m × k) R := Matrix.of fun b p ↦ N (p.fst, b) p.snd
  have hNR : N_R * N_Rᴴ = (N * Nᴴ).partialTraceLeft := by
    ext b₁ b₂
    simp only [Matrix.mul_apply, conjTranspose_apply, N_R, of_apply, partialTraceLeft_apply,
      Fintype.sum_prod_type]
  have hfix : P * N_R = N_R :=
    mul_eq_self_of_mul_self_mul_conjTranspose (hNR.symm ▸ hP)
  ext ⟨i, b⟩ s
  have h1 := congrFun (congrFun hfix b) (i, s)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, N_R, of_apply] at h1 ⊢
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact h1

/-- **Submultiplicativity of rank under partial traces** for a Gram matrix `N * Nᴴ` over a
star-ordered field: `(N * Nᴴ).rank ≤ (N * Nᴴ).partialTraceRight.rank *
(N * Nᴴ).partialTraceLeft.rank`. -/
theorem rank_self_mul_conjTranspose_le_rank_partialTrace {R m n k : Type*} [Field R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype k]
    (N : Matrix (m × n) k R) :
    (N * Nᴴ).rank ≤ (N * Nᴴ).partialTraceRight.rank * (N * Nᴴ).partialTraceLeft.rank := by
  classical
  obtain ⟨U₁, W₁, h₁⟩ := exists_mul_mul_eq_self_of_rank_le (N * Nᴴ).partialTraceRight le_rfl
  obtain ⟨U₂, W₂, h₂⟩ := exists_mul_mul_eq_self_of_rank_le (N * Nᴴ).partialTraceLeft le_rfl
  have hL := kronecker_one_mul_eq_self_of_mul_partialTraceRight h₁
  have hR := one_kronecker_mul_eq_self_of_mul_partialTraceLeft h₂
  have hfix : (U₁ ⊗ₖ U₂) * ((W₁ ⊗ₖ W₂) * N) = N := by
    calc
      (U₁ ⊗ₖ U₂) * ((W₁ ⊗ₖ W₂) * N)
          = ((U₁ * W₁) ⊗ₖ (U₂ * W₂)) * N := by rw [← Matrix.mul_assoc, ← mul_kronecker_mul]
      _ = (((U₁ * W₁) ⊗ₖ 1) * (1 ⊗ₖ (U₂ * W₂))) * N := by
          rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      _ = N := by rw [Matrix.mul_assoc, hR, hL]
  conv_lhs => rw [rank_self_mul_conjTranspose, ← hfix]
  exact (rank_mul_le_left _ _).trans <| by
    simpa only [Fintype.card_prod, Fintype.card_fin] using (U₁ ⊗ₖ U₂).rank_le_card_width

/-- **Submultiplicativity of rank under partial traces** for a Gram matrix `Nᴴ * N` over a
star-ordered field: `(Nᴴ * N).rank ≤ (Nᴴ * N).partialTraceRight.rank *
(Nᴴ * N).partialTraceLeft.rank`. -/
theorem rank_conjTranspose_mul_self_le_rank_partialTrace {R m n k : Type*} [Field R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype k]
    (N : Matrix k (m × n) R) :
    (Nᴴ * N).rank ≤ (Nᴴ * N).partialTraceRight.rank * (Nᴴ * N).partialTraceLeft.rank := by
  simpa only [conjTranspose_conjTranspose] using
    rank_self_mul_conjTranspose_le_rank_partialTrace Nᴴ

/-- **Submultiplicativity of rank under partial traces** for a positive semidefinite bipartite
matrix over `ℝ` or `ℂ`: `ρ.rank ≤ ρ.partialTraceRight.rank * ρ.partialTraceLeft.rank`. -/
theorem PosSemidef.rank_le_rank_partialTraceRight_mul_rank_partialTraceLeft {𝕜 m n : Type*}
    [RCLike 𝕜] [Fintype m] [Fintype n] {ρ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.PosSemidef) :
    ρ.rank ≤ ρ.partialTraceRight.rank * ρ.partialTraceLeft.rank := by
  obtain ⟨A, rfl⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hρ
  exact rank_conjTranspose_mul_self_le_rank_partialTrace A

/-- Sharpness of `PosSemidef` in
`Matrix.PosSemidef.rank_le_rank_partialTraceRight_mul_rank_partialTraceLeft`: on `Fin 2 × Fin 2`,
`X ⊗ₖ X` is Hermitian and nonzero, while both partial traces vanish (rank `0`). -/
example :
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := X ⊗ₖ X
    ρ.IsHermitian ∧ ¬ (ρ.rank ≤ ρ.partialTraceRight.rank * ρ.partialTraceLeft.rank) := by
  intro X ρ
  have hXH : X.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  have htrX : X.trace = 0 := by simp [X, Matrix.trace, Fin.sum_univ_two]
  have hρne : ρ ≠ 0 := fun h ↦ by simpa [ρ, X] using congrFun (congrFun h (0, 0)) (1, 1)
  refine ⟨by rw [Matrix.IsHermitian, conjTranspose_kronecker, hXH.eq], ?_⟩
  simp [ρ, htrX, hρne]

end Matrix

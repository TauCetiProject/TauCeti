/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Linarith

/-!
# Integral tight frames from cleared inverses of `Bᵀ * B`

Let `B` be a matrix over a commutative semiring with `Bᵀ * B * D = c • 1`. Then
`(D * Bᵀ)ᵀ * (Bᵀ * B) = c • B`, and the columns of `D * Bᵀ` form a `c²`-tight frame for the
quadratic form of `Bᵀ * B`. Over a linearly ordered commutative ring each of these columns has
squared length at most `c²` in that form; the proof uses that `B * (D * Bᵀ)` satisfies
`Pᵀ * P = c • P` (for real matrices and `c ≠ 0`, `c⁻¹ • P` is the orthogonal projection onto the
column space of `B`). Over `ℤ` this gives an integral tight frame for the complex Hermitian form
of `Bᵀ * B`, indexed by the rows of `B` even when they are redundant. Finally, any `c`-tight
frame for a matrix `G` transports along a matrix `C` with right inverse `D` whenever
`⟨C (k T), ξ⟩_G = ⟨k T, D ξ⟩_G` (`Matrix.sum_star_dotProduct_mulVec_smul_mulVec_of_pairing`).

## References

* The projection argument follows `New.GL.exists_tightFrame` in
  `Lib/GLn/SchurModule/GramMatrix.lean` of grh-lean (https://github.com/lsernau/grh-lean, at
  commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
* Adapted from [Tau Ceti PR #49900](https://github.com/TauCetiProject/TauCeti/pull/49900) by
  @sqrt-of-2, at commit `cb6f17964e5743c834ec09f8a4970ab0a4e00192`.
-/

public section

open scoped Matrix

namespace Matrix

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- If `Bᵀ * B * D = c • 1`, then `(D * Bᵀ)ᵀ * (Bᵀ * B) = c • B`. -/
theorem transpose_mul_transpose_mul_self_eq_smul [CommSemiring R] {B : Matrix m n R}
    {D : Matrix n n R} {c : R} (h : Bᵀ * B * D = c • 1) : (D * Bᵀ)ᵀ * (Bᵀ * B) = c • B := by
  have h' : Bᵀ * B * (D * Bᵀ) = c • Bᵀ := by rw [← Matrix.mul_assoc, h, smul_mul, Matrix.one_mul]
  simpa only [transpose_mul, (isSymm_transpose_mul_self B).eq, transpose_smul,
    transpose_transpose] using congr(($h')ᵀ)

/-- **Tight frame identity.** If `Bᵀ * B * D = c • 1`, the columns of `D * Bᵀ` form a
`c²`-tight frame for the form of `Bᵀ * B`. -/
theorem mul_transpose_mul_transpose_mul_self_eq_sq_smul_one [CommSemiring R]
    {B : Matrix m n R} {D : Matrix n n R} {c : R} (h : Bᵀ * B * D = c • 1) :
    D * Bᵀ * (D * Bᵀ)ᵀ * (Bᵀ * B) = c ^ 2 • 1 := by
  -- As `Bᵀ * B` is symmetric, `Dᵀ` is a cleared left inverse.
  have hDt : Dᵀ * (Bᵀ * B) = c • 1 := by
    simpa only [transpose_mul, (isSymm_transpose_mul_self B).eq, transpose_smul,
      transpose_one] using congr(($h)ᵀ)
  calc
    _ = c • (D * (Bᵀ * B)) := by
      rw [Matrix.mul_assoc, transpose_mul_transpose_mul_self_eq_smul h, Matrix.mul_smul,
        Matrix.mul_assoc]
    _ = Dᵀ * (Bᵀ * B) * (D * (Bᵀ * B)) := by rw [hDt, smul_mul, Matrix.one_mul]
    _ = Dᵀ * (Bᵀ * B * D) * (Bᵀ * B) := by simp only [Matrix.mul_assoc]
    _ = c ^ 2 • 1 := by rw [h, Matrix.mul_smul, Matrix.mul_one, smul_mul, hDt, smul_smul, sq]

/-- If `Bᵀ * B * D = c • 1` over an ordered ring, each column of `D * Bᵀ` has squared length at
most `c²` in the form of `Bᵀ * B`. -/
theorem col_dotProduct_mulVec_col_le_sq [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {B : Matrix m n R} {D : Matrix n n R} {c : R} (h : Bᵀ * B * D = c • 1) (i : m) :
    (D * Bᵀ).col i ⬝ᵥ (Bᵀ * B) *ᵥ (D * Bᵀ).col i ≤ c ^ 2 := by
  have hlen : (D * Bᵀ).col i ⬝ᵥ (Bᵀ * B) *ᵥ (D * Bᵀ).col i =
      ∑ j, (B * (D * Bᵀ)) j i * (B * (D * Bᵀ)) j i := by
    rw [← mulVec_mulVec, dotProduct_transpose_mulVec]
    simp only [dotProduct, ← col_mul_eq_mulVec_col, col_apply]
  set P := B * (D * Bᵀ)
  -- The cleared projection `P` satisfies `Pᵀ * P = c • P`.
  have hP : Pᵀ * P = c • P := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ,
      ← Matrix.mul_assoc, transpose_mul_transpose_mul_self_eq_smul h, smul_mul]
  have hdiag : ∑ j, P j i * P j i = c * P i i := by
    simpa only [Matrix.mul_apply, transpose_apply, Matrix.smul_apply, smul_eq_mul]
      using congrFun (congrFun hP i) i
  have hi : P i i * P i i ≤ c * P i i :=
    hdiag ▸ Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (P j i)) (Finset.mem_univ i)
  rw [hlen, hdiag]
  nlinarith [sq_nonneg (c - P i i)]

/-- **Transport of a Gram tight frame by a matrix.** Let `k` be a `c`-tight frame for the Hermitian
form of `G`, and let `C`, `D` be matrices with `C * D = 1` whose Gram pairing satisfies
`⟨C (k T), ξ⟩_G = ⟨k T, D ξ⟩_G`. Then `fun T ↦ C *ᵥ k T` is again a `c`-tight frame for `G`. -/
theorem sum_star_dotProduct_mulVec_smul_mulVec_of_pairing [CommSemiring R] [Star R]
    {G C D : Matrix n n R} {k : m → n → R} {c : R} (hCD : C * D = 1)
    (hpair : ∀ (T : m) (ξ : n → R),
      star (C *ᵥ k T) ⬝ᵥ (G *ᵥ ξ) = star (k T) ⬝ᵥ (G *ᵥ (D *ᵥ ξ)))
    (hframe : ∀ ξ : n → R, ∑ T, (star (k T) ⬝ᵥ (G *ᵥ ξ)) • k T = c • ξ) (ξ : n → R) :
    ∑ T, (star (C *ᵥ k T) ⬝ᵥ (G *ᵥ ξ)) • (C *ᵥ k T) = c • ξ := by
  calc
    ∑ T, (star (C *ᵥ k T) ⬝ᵥ (G *ᵥ ξ)) • (C *ᵥ k T)
      = C *ᵥ ∑ T, (star (k T) ⬝ᵥ (G *ᵥ (D *ᵥ ξ))) • k T := by
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [hpair T, Matrix.mulVec_smul]
    _ = C *ᵥ (c • (D *ᵥ ξ)) := by rw [hframe]
    _ = c • ((C * D) *ᵥ ξ) := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    _ = c • ξ := by rw [hCD, Matrix.one_mulVec]

variable {B : Matrix m n ℤ} {D : Matrix n n ℤ} {c : ℤ}

/-- **Integral tight frame.** If `Bᵀ * B * D = c • 1` over `ℤ`, the integral columns of
`D * Bᵀ` reconstruct every complex vector with frame bound `c²` in the Hermitian form of
`Bᵀ * B`. -/
theorem sum_star_dotProduct_mulVec_smul_intCast_col (h : Bᵀ * B * D = c • 1) (x : n → ℂ) :
    ∑ i, (star (fun j ↦ ((D * Bᵀ) j i : ℂ)) ⬝ᵥ ((Bᵀ * B).map (Int.castRingHom ℂ) *ᵥ x)) •
      (fun j ↦ ((D * Bᵀ) j i : ℂ)) = (c : ℂ) ^ 2 • x := by
  let f := Int.castRingHom ℂ
  have he : (D * Bᵀ).map f * ((D * Bᵀ).map f)ᵀ * (Bᵀ * B).map f = (c : ℂ) ^ 2 • 1 := by
    rw [← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul,
      mul_transpose_mul_transpose_mul_self_eq_sq_smul_one h, smul_one_eq_diagonal,
      smul_one_eq_diagonal, diagonal_map (map_zero f)]
    simp [f]
  calc
    _ = (D * Bᵀ).map f *ᵥ (((D * Bᵀ).map f)ᵀ *ᵥ ((Bᵀ * B).map f *ᵥ x)) := by
      ext k
      simp [f, mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum, mul_comm]
    _ = _ := by simp only [mulVec_mulVec, ← Matrix.mul_assoc, he, smul_mulVec, one_mulVec]

/-- If `Bᵀ * B * D = c • 1` over `ℤ`, each integral column of `D * Bᵀ` has squared length at most
`c²` in the complex Hermitian form of `Bᵀ * B`. -/
theorem re_star_dotProduct_mulVec_intCast_col_le_sq (h : Bᵀ * B * D = c • 1) (i : m) :
    (star (fun j ↦ ((D * Bᵀ) j i : ℂ)) ⬝ᵥ
      ((Bᵀ * B).map (Int.castRingHom ℂ) *ᵥ (fun j ↦ ((D * Bᵀ) j i : ℂ)))).re ≤ (c : ℝ) ^ 2 := by
  have hcast : (star (fun j ↦ ((D * Bᵀ) j i : ℂ)) ⬝ᵥ
      ((Bᵀ * B).map (Int.castRingHom ℂ) *ᵥ (fun j ↦ ((D * Bᵀ) j i : ℂ)))) =
      (((D * Bᵀ).col i ⬝ᵥ (Bᵀ * B) *ᵥ (D * Bᵀ).col i : ℤ) : ℂ) := by
    simp [dotProduct, mulVec, col_apply]
  rw [hcast, Complex.intCast_re]
  exact_mod_cast col_dotProduct_mulVec_col_le_sq h i

/-- The integral tight frame of `sum_star_dotProduct_mulVec_smul_intCast_col` and
`re_star_dotProduct_mulVec_intCast_col_le_sq`, as the existence statement of a frame. -/
theorem exists_int_tight_frame_of_transpose_mul_self_mul_eq_smul_one (h : Bᵀ * B * D = c • 1) :
    ∃ e : m → n → ℤ,
      (∀ x : n → ℂ, ∑ i, (star (fun j ↦ (e i j : ℂ)) ⬝ᵥ
        ((Bᵀ * B).map (Int.castRingHom ℂ) *ᵥ x)) • (fun j ↦ (e i j : ℂ)) =
          (c : ℂ) ^ 2 • x) ∧
      ∀ i, (star (fun j ↦ (e i j : ℂ)) ⬝ᵥ
        ((Bᵀ * B).map (Int.castRingHom ℂ) *ᵥ (fun j ↦ (e i j : ℂ)))).re ≤ (c : ℝ) ^ 2 :=
  ⟨fun i j ↦ (D * Bᵀ) j i, sum_star_dotProduct_mulVec_smul_intCast_col h,
    re_star_dotProduct_mulVec_intCast_col_le_sq h⟩

end Matrix

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Bidiagonal
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Householder.ColumnReduction

/-!
# Golub–Kahan bidiagonalization

`Matrix.exists_householder_isUpperBidiagonal` reduces a rectangular matrix `A` over `ℝ` or `ℂ`
to upper bidiagonal form `Pᴴ * A * Q` by products of Householder reflectors. For a matrix with
at least as many rows as columns, `Matrix.IsUpperBidiagonal.spec` then identifies a square
bidiagonal matrix with the singular values of `A`.

At step `k` the left reflector clears column `k` below the diagonal. The right reflector clears
row `k` beyond the superdiagonal by acting on column `k` of the adjoint. Both operations use
`Matrix.unitaryGroupOf.exists_reflection_mulVec_eq_add_single` on a tail of a column, as in
`Matrix.exists_householder_isUpperHessenberg`. The two tails start one coordinate apart, so the
right reflector fixes the column just reduced.

## References

* L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Lecture 31, p. 236.
* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  §6.7, pp. 436–437.
-/

open scoped Matrix

namespace Matrix

open unitaryGroupOf

variable {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- After `k` steps, both the first `k` columns and the first `k` rows have the required
zeros. Only the first `n - 2` rows can require a right reflector. -/
private theorem exists_reflectorProduct_columnsVanishBelow (A : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) :
    ∃ (P : Matrix (Fin m) (Fin m) 𝕜) (Q : Matrix (Fin n) (Fin n) 𝕜),
      P.IsReflectorProduct k 0 ∧ Q.IsReflectorProduct (min k (n - 2)) 1 ∧
      ColumnsVanishBelow (Pᴴ * A * Q) k 0 ∧ ColumnsVanishBelow (Pᴴ * A * Q)ᴴ k 1 := by
  induction k with
  | zero =>
    exact ⟨1, 1, isReflectorProduct_one, isReflectorProduct_one, columnsVanishBelow_zero _,
      columnsVanishBelow_zero _⟩
  | succ k ih =>
    obtain ⟨P, Q, hP, hQ, hc, hr⟩ := ih
    -- Clear column `k` on the left, preserving the previously reduced rows.
    obtain ⟨u, hu, hc'⟩ := hc.exists_reflection_mul
    have hr' := hr.mul_reflection hu
    by_cases hk : k < n - 2
    · rw [min_eq_left hk.le] at hQ
      rw [min_eq_left hk]
      -- Clear row `k` via the adjoint, preserving columns through `k`.
      obtain ⟨v, hv, hr''⟩ := hr'.exists_reflection_mul
      refine ⟨_, _, hP.mul_reflection hu, hQ.mul_reflection hv, ?_, ?_⟩
      · simpa only [conjTranspose_mul, conjTranspose_val_reflection_one, Matrix.mul_assoc] using
          hc'.mul_reflection hv
      · simpa only [conjTranspose_mul, conjTranspose_conjTranspose,
          conjTranspose_val_reflection_one, Matrix.mul_assoc] using hr''
    · -- No entry lies beyond the superdiagonal in row `k`.
      rw [min_eq_right (le_of_not_gt hk)] at hQ
      rw [min_eq_right (Nat.le_succ_of_le (le_of_not_gt hk))]
      refine ⟨_, Q, hP.mul_reflection hu, hQ, ?_, ?_⟩
      · simpa only [conjTranspose_mul, conjTranspose_val_reflection_one, Matrix.mul_assoc] using hc'
      · apply columnsVanishBelow_iff.mpr
        intro i j hj hij
        have hz := columnsVanishBelow_iff.mp hr' i j (by omega) hij
        simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using hz

/-- **Golub–Kahan bidiagonalization.** Every `m × n` matrix over `ℝ` or `ℂ` has upper
bidiagonal form `Pᴴ * A * Q` for unitary products of `n` left and `n - 2` right Householder
reflectors. The left direction at step `k` vanishes before coordinate `k`, and the right
direction vanishes through coordinate `k`. A zero direction gives the identity, so the
statement also covers wide matrices and zero columns. -/
public theorem exists_householder_isUpperBidiagonal (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ (u : Fin n → Fin m → 𝕜) (v : Fin (n - 2) → Fin n → 𝕜),
      (∀ k i, i.val < k.val → u k i = 0) ∧ (∀ k i, i.val ≤ k.val → v k i = 0) ∧
      let P := (List.ofFn fun k ↦ ((reflection (isHermitian_one (α := 𝕜)) (u k) :
        GL (Fin m) 𝕜) : Matrix (Fin m) (Fin m) 𝕜)).prod
      let Q := (List.ofFn fun k ↦ ((reflection (isHermitian_one (α := 𝕜)) (v k) :
        GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)).prod
      P ∈ unitary (Matrix (Fin m) (Fin m) 𝕜) ∧ Q ∈ unitary (Matrix (Fin n) (Fin n) 𝕜) ∧
        (Pᴴ * A * Q).IsUpperBidiagonal := by
  obtain ⟨P, Q, hP, hQ, hc, hr⟩ := exists_reflectorProduct_columnsVanishBelow A n
  rw [min_eq_right (Nat.sub_le n 2)] at hQ
  obtain ⟨hPu, u, hu, rfl⟩ := isReflectorProduct_iff.mp hP
  obtain ⟨hQu, v, hv, rfl⟩ := isReflectorProduct_iff.mp hQ
  rw [columnsVanishBelow_iff] at hc hr
  refine ⟨u, v, hu, fun k i hi ↦ hv k i (Nat.lt_succ_of_le hi), hPu, hQu,
    isUpperBidiagonal_iff.2 ⟨fun i j hij ↦ hc i j j.isLt hij, fun i j hij ↦ ?_⟩⟩
  simpa only [conjTranspose_apply, star_eq_zero] using hr j i (by omega) hij

end Matrix

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Diagram
public import TauCeti.LinearAlgebra.Matrix.Determinant.OffsetSign

/-!
# Signs and powers in Jacobi–Trudi determinants

The Jacobi–Trudi matrix of a skew shape `λ/μ` with at most `a` rows has its `(i, j)` entry in
degree `λᵢ - μⱼ - i + j`, and these degrees are row offsets plus column offsets with total
`|λ| - |μ|`. So inserting the power `u^(λᵢ - μⱼ - i + j)` into the entries of a matrix that vanishes
where this degree is negative multiplies the determinant by `u^(|λ| - |μ|)`. This compares such a
determinant with the one of its coefficients.

For a Young diagram `μ` with at most `a` rows and `u = -1`, inserting the sign
`(-1)^(μ.rowLen i - i + j)` into the entries of its Jacobi–Trudi matrix multiplies the
determinant by `(-1)^|μ|`. The coefficient family may take values in any commutative ring
and must vanish at negative indices. This identifies signed complementary-coefficient
determinants with the unsigned determinants used for Schur decorations.

## Main results

* `Matrix.det_pow_toNat_mul_rowLen`: powers of `u` in the Jacobi–Trudi shape of `λ/μ`.
* `TauCeti.det_neg_one_pow_toNat_mul_rowLen`: signs in the Jacobi–Trudi shape of `μ`.
-/

public section

/-- Let `A` be an `a × a` matrix and let `inner` and `outer` be Young diagrams with at most `a`
rows. If the entry `A i j` vanishes when `outer.rowLen i - inner.rowLen j - i + j` is negative,
then inserting the power of `u` with this exponent into each entry multiplies the determinant by
`u^(|outer| - |inner|)`. -/
theorem Matrix.det_pow_toNat_mul_rowLen {R : Type*} [CommRing R] {inner outer : YoungDiagram}
    {a : ℕ} (A : Matrix (Fin a) (Fin a) R) (hinner : inner.colLen 0 ≤ a)
    (houter : outer.colLen 0 ≤ a)
    (hA : ∀ i j : Fin a, (outer.rowLen i : ℤ) - inner.rowLen j - (i : ℕ) + (j : ℕ) < 0 → A i j = 0)
    (u : R) :
    (Matrix.of fun i j : Fin a ↦
        u ^ ((outer.rowLen i : ℤ) - inner.rowLen j - (i : ℕ) + (j : ℕ)).toNat * A i j).det =
      u ^ (outer.card - inner.card) * A.det := by
  have hdeg (i j : Fin a) : (outer.rowLen i : ℤ) - inner.rowLen j - (i : ℕ) + (j : ℕ) =
      ((outer.rowLen i : ℤ) - (i : ℕ)) + ((j : ℕ) - (inner.rowLen j : ℤ)) := by ring
  have hsum : (∑ i : Fin a, ((outer.rowLen i : ℤ) - (i : ℕ)) +
      ∑ j : Fin a, (((j : ℕ) : ℤ) - inner.rowLen j)).toNat = outer.card - inner.card := by
    rw [outer.card_eq_sum_range_rowLen houter, inner.card_eq_sum_range_rowLen hinner,
      ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, ← Int.toNat_sub]
    simp only [Finset.sum_sub_distrib, Nat.cast_sum, sub_add_sub_cancel]
  simp only [hdeg] at hA ⊢
  rw [← hsum]
  exact A.det_pow_toNat_mul _ _ hA u

namespace TauCeti

/-- In the Jacobi–Trudi shape of a Young diagram `μ` with at most `a` rows, entries indexed
by `μ.rowLen i - i + j`, inserting the sign `(-1)^(μ.rowLen i - i + j)` multiplies the
determinant by `(-1)^|μ|`. -/
theorem det_neg_one_pow_toNat_mul_rowLen {R : Type*} [CommRing R]
    (x : ℤ → R) (hx : ∀ r < 0, x r = 0) (μ : YoungDiagram) {a : ℕ} (hμ : μ.colLen 0 ≤ a) :
    (Matrix.of fun i j : Fin a ↦ (-1 : R) ^ ((μ.rowLen i : ℤ) - (i : ℤ) + (j : ℤ)).toNat *
        x ((μ.rowLen i : ℤ) - (i : ℤ) + (j : ℤ))).det =
      (-1 : R) ^ μ.card *
        (Matrix.of fun i j : Fin a ↦ x ((μ.rowLen i : ℤ) - (i : ℤ) + (j : ℤ))).det := by
  have hbot : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
  simpa [hbot] using (Matrix.of fun i j : Fin a ↦
    x ((μ.rowLen i : ℤ) - (i : ℤ) + (j : ℤ))).det_pow_toNat_mul_rowLen (inner := ⊥) (outer := μ)
      (by simp) hμ (fun i j hij ↦ hx _ (by simpa using hij)) (-1)

end TauCeti

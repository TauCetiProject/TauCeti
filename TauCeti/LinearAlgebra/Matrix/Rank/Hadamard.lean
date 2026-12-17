/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hadamard
public import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Algebra.BigOperators.Finset.Pairs

/-!
# Ranks of entrywise products

Over a field, the rank of the entrywise (Hadamard) product `A ⊙ B` is at most `rk A · rk B`,
and the rank of the entrywise square `A ⊙ A` is at most `rk A (rk A + 1) / 2`. These bounds
are the linear-algebraic input of the absolute bound for association schemes, from the proof of
Theorem 2.3.3 of Brouwer, Cohen and Neumaier. The bounds are stated for finitely many columns.
Without any finiteness they fail: the identity matrix on `ℕ` has the junk rank `0`, but its
entrywise product with a matrix of rank one has rank one.

The proof factors `A = L * R` and `B = L' * R'` through `Fin (rk A)` and `Fin (rk B)`. The
entrywise product of two products is again a product, through the product of the two inner
index types (`Matrix.mul_hadamard_mul` in `TauCeti.LinearAlgebra.Matrix.Hadamard`). For
`A ⊙ A` the inner sum is symmetric in the two indices, so the diagonal pairs `(a, a)` and the
pairs `(a, b)` with `a < b` suffice (`TauCeti.sum_symmetric_pairs`); there are
`(rk A + 1).choose 2` of them.

## Main results

* `Matrix.rank_hadamard_le`: `rk (A ⊙ B) ≤ rk A · rk B`.
* `Matrix.two_mul_rank_hadamard_self_le`: `2 rk (A ⊙ A) ≤ rk A (rk A + 1)`.
* `Matrix.card_le_choose_of_isUnit_hadamard_self`: the absolute bound. If a square matrix `A`
  has rank at most `d` and its entrywise square is invertible, then `A` has at most
  `(d + 1).choose 2` rows.
* `Matrix.two_mul_card_le_rank_mul_of_mul_diagonal_mul_transpose`: if `α ↦ A diag(α) Aᵀ` is
  injective, then `A` has at most `rk A (rk A + 1) / 2` columns, over every field.

## References

* A. E. Brouwer, A. M. Cohen, A. Neumaier, *Distance-Regular Graphs*, Ergebnisse der Mathematik
  und ihrer Grenzgebiete (3) 18, Springer, 1989, Theorem 2.3.3, p. 51.
* F. K. Bell, P. Rowlinson, *On the multiplicities of graph eigenvalues*, Bull. London Math. Soc.
  35 (2003) 401–408.
* D. Cvetković, P. Rowlinson, S. Simić, *Spectral Generalizations of Line Graphs*, Cambridge
  University Press, 2004, Theorem 5.3.1.
-/

public section

namespace Matrix

section Field

variable {m n K : Type*} [Finite n] [Field K]

/-- **The rank of an entrywise product.** Over a field, for matrices with finitely many columns,
`rk (A ⊙ B) ≤ rk A · rk B`. -/
theorem rank_hadamard_le (A B : Matrix m n K) : (A ⊙ B).rank ≤ A.rank * B.rank := by
  obtain ⟨L, R, hA⟩ := A.exists_eq_mul_fin_rank
  obtain ⟨L', R', hB⟩ := B.exists_eq_mul_fin_rank
  have h := mul_hadamard_mul L R L' R'
  rw [← hA, ← hB] at h
  rw [h]
  refine (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans ?_)
  simp

/-- There are `r (r + 1) / 2` pairs `(a, b)` in `Fin r` with `a ≤ b`: the `r` diagonal pairs and
the pairs with `a < b`. -/
private theorem two_mul_card_fin_sum_lt (r : ℕ) :
    2 * Fintype.card (Fin r ⊕ {p : Fin r × Fin r // p.1 < p.2}) = r * (r + 1) := by
  have hcard : Fintype.card (Fin r ⊕ {p : Fin r × Fin r // p.1 < p.2}) = (r + 1).choose 2 := by
    rw [Fintype.card_sum, Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin,
      Nat.choose_succ_succ, Nat.choose_one_right]
  rw [hcard, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (r + 1),
    Nat.mul_div_cancel' (Nat.even_mul_succ_self r).two_dvd]

/-- **The rank of an entrywise square.** Over a field, for a matrix with finitely many columns,
`2 rk (A ⊙ A) ≤ rk A (rk A + 1)`. -/
theorem two_mul_rank_hadamard_self_le (A : Matrix m n K) :
    2 * (A ⊙ A).rank ≤ A.rank * (A.rank + 1) := by
  obtain ⟨L, R, hA⟩ := A.exists_eq_mul_fin_rank
  let S := Fin A.rank ⊕ {p : Fin A.rank × Fin A.rank // p.1 < p.2}
  have h : A ⊙ A =
      (of fun i => Sum.elim (fun a => L i a * L i a)
        (fun p => 2 * (L i p.val.1 * L i p.val.2)) : Matrix m S K) *
      (of fun s j => Sum.elim (fun a => R a j * R a j) (fun p => R p.val.1 j * R p.val.2 j) s :
        Matrix S n K) := by
    conv_lhs => rw [hA, mul_hadamard_mul]
    ext i j
    simp only [Matrix.mul_apply, of_apply, Fintype.sum_prod_type]
    rw [TauCeti.sum_symmetric_pairs (fun a b => L i a * L i b * (R a j * R b j))
      fun a b => by ring, Fintype.sum_sum_type]
    simp [nsmul_eq_mul, Finset.mul_sum, mul_assoc]
  calc 2 * (A ⊙ A).rank ≤ 2 * Fintype.card S := by
        rw [h]
        exact Nat.mul_le_mul_left _ ((rank_mul_le_left _ _).trans (rank_le_card_width _))
    _ = A.rank * (A.rank + 1) := two_mul_card_fin_sum_lt A.rank

/-- **The absolute bound.** If a square matrix of rank at most `d` has an invertible entrywise
square, then it has at most `(d + 1).choose 2` rows. This is the step of the absolute bound of
Delsarte, Goethals and Seidel that turns `Matrix.two_mul_rank_hadamard_self_le` into a bound on
the size of a family of vectors from its Gram matrix. -/
theorem card_le_choose_of_isUnit_hadamard_self [Fintype m] [DecidableEq m] {A : Matrix m m K}
    (h : IsUnit (A ⊙ A)) {d : ℕ} (hd : A.rank ≤ d) : Fintype.card m ≤ (d + 1).choose 2 := by
  have h2 := two_mul_rank_hadamard_self_le A
  rw [rank_of_isUnit _ h] at h2
  rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.le_div_iff_mul_le two_pos, mul_comm,
    mul_comm (d + 1)]
  exact h2.trans (Nat.mul_le_mul hd (Nat.add_le_add_right hd 1))

end Field

section Injective

open Finset

variable {m n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- **The rank bound for an injective congruence by diagonal matrices** (Bell–Rowlinson). If
`α ↦ A diag(α) Aᵀ` is injective, then `2 |n| ≤ rk A (rk A + 1)`. The field is arbitrary. -/
theorem two_mul_card_le_rank_mul_of_mul_diagonal_mul_transpose (A : Matrix m n K)
    (h : ∀ α : n → K, A * diagonal α * Aᵀ = 0 → α = 0) :
    2 * Fintype.card n ≤ A.rank * (A.rank + 1) := by
  -- Factor `A = L * R` through `Fin (rk A)`. Then `A diag(α) Aᵀ = L (R diag(α) Rᵀ) Lᵀ`, and the
  -- symmetric matrix `R diag(α) Rᵀ` is determined by its entries `(a, b)` with `a ≤ b`. These
  -- entries are the coordinates of `M *ᵥ α`, so `M` has independent columns.
  obtain ⟨L, R, hA⟩ := A.exists_eq_mul_fin_rank
  let S := Fin A.rank ⊕ {p : Fin A.rank × Fin A.rank // p.1 < p.2}
  let M : Matrix S n K :=
    of fun s u => Sum.elim (fun a => R a u * R a u) (fun p => R p.val.1 u * R p.val.2 u) s
  have hinj : Function.Injective M.mulVec := by
    intro x y hxy
    rw [← sub_eq_zero]
    apply h
    have h0 : M *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
    have hle : ∀ a b, a ≤ b → ∑ u, R a u * R b u * (x - y) u = 0 := by
      intro a b hab
      rcases hab.lt_or_eq with hab | rfl
      · exact congrFun h0 (Sum.inr ⟨(a, b), hab⟩)
      · exact congrFun h0 (Sum.inl a)
    have hR : R * diagonal (x - y) * Rᵀ = 0 := by
      ext a b
      have hN : (R * diagonal (x - y) * Rᵀ) a b = ∑ u, R a u * R b u * (x - y) u := by
        simp only [Matrix.mul_apply (M := R * diagonal _), mul_diagonal, transpose_apply]
        exact sum_congr rfl fun u _ => by ring
      rw [hN, Matrix.zero_apply]
      rcases le_total a b with hab | hab
      · exact hle a b hab
      · rw [← hle b a hab]
        exact sum_congr rfl fun u _ => by ring
    calc A * diagonal (x - y) * Aᵀ = L * (R * diagonal (x - y) * Rᵀ) * Lᵀ := by
          conv_lhs => rw [hA, transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hR, Matrix.mul_zero, Matrix.zero_mul]
  have hle := rank_le_card_height M
  rw [(rank_eq_card_iff_mulVec_injective M).2 hinj] at hle
  calc 2 * Fintype.card n ≤ 2 * Fintype.card S := Nat.mul_le_mul_left _ hle
    _ = A.rank * (A.rank + 1) := two_mul_card_fin_sum_lt A.rank

end Injective

end Matrix

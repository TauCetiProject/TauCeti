/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Johnson
public import TauCeti.Combinatorics.SimpleGraph.Johnson.Basic
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.RingTheory.Polynomial.Roots

/-!
# The adjacency spectra of the Johnson and Kneser graphs

Let `α` have `n` elements and let `k ≤ n`. The Johnson graph `J(n, k)` and the Kneser graph
`KG(n, k)` have the `k`-subsets of `α` as vertices, and join two of them when they meet in `k - 1`
points, respectively in none (and are distinct). For `j = 0, …, min k (n - k)` their adjacency
spectra contain

* `(k - j)(n - k - j) - j` for `J(n, k)`,
* `(-1)^j C(n - k - j, k - j)` for `KG(n, k)`, when `k ≥ 1`,

with multiplicity `1` for `j = 0` and `C(n, j) - C(n, j - 1)` for `j ≥ 1`. Values that coincide for
different `j` add their multiplicities. For `1 ≤ k` and `2 * k ≤ n` the absolute values
`C(n - k - j, k - j)` of the Kneser eigenvalues do not increase in `j`, so the least eigenvalue is
`-C(n - k - 1, k - 1)`, the value for `j = 1`. The spectrum of the Petersen graph `KG(5, 2)` is in
`TauCeti.Combinatorics.SimpleGraph.Spectrum.Petersen`.

Both are cases of one statement: a graph on the `k`-subsets in which two vertices are adjacent
exactly when they meet in `k - i` points has the matrix `A_i` of the Johnson relations as adjacency
matrix, and the characteristic polynomial of `A_i` is `TauCeti.charpoly_adjMat_johnsonRel`. The
eigenvalues are the Eberlein values `TauCeti.eberlein n k i j`; the Johnson graph is the case
`i = 1` and the Kneser graph the case `i = k`.

For `2 * k ≤ n` the range of `j` is `0, …, k`, which is the case in the references. For
`n < 2 * k` it is `0, …, n - k`: the Johnson graph `J(4, 3)` is the complete graph on four vertices,
with spectrum `3, (-1)³`, and the Kneser graph has no edge. The Kneser formula fails for `k = 0`,
where the graph has one vertex and the spectrum `0`, and both formulas fail for `k > n`, where the
graphs have no vertex.

Brouwer–Haemers and Ellis state the eigenvalues without a complete proof. Let `U_j` be spanned by
the functions `T.containsVec k` with `|T| = j`. The usual argument decomposes the functions on the
`k`-subsets into the orthogonal complements of `U_(j - 1)` in `U_j`. Here the filtration is enough:
`A_i` acts on `U_j / U_(j - 1)` as a scalar, and the dimensions of the `U_j` give the
multiplicities.

## Main results

* `TauCeti.adjSpectrum_eq_of_adj_iff_card_inter_eq`: the spectrum of a graph on the `k`-subsets with
  adjacency `|s ∩ t| = k - i`.
* `TauCeti.adjSpectrum_johnsonGraph`: the spectrum of `J(n, k)`, for `k ≤ n`.
* `TauCeti.adjSpectrum_kneserGraph`: the spectrum of `KG(n, k)`, for `1 ≤ k ≤ n`.
* `TauCeti.isLeast_adjSpectrum_kneserGraph`, `TauCeti.smallestEigenvalue_kneserGraph`: for `1 ≤ k`
  and `2 * k ≤ n`, the least eigenvalue of `KG(n, k)` is `-C(n - k - 1, k - 1)`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §12.4.2,
  p. 179 (the Johnson graphs).
* D. Ellis, *Intersection problems in extremal combinatorics: theorems, techniques and questions old
  and new*, arXiv:2107.06371, p. 8 (the Kneser graphs and the eigenspaces).
* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, Theorem 9.4.3, p. 200 (the least eigenvalue of the Kneser graphs).
-/

public section

open Finset Polynomial

namespace TauCeti

variable {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}

/-- **The spectrum of a graph of the Johnson scheme.** Let `k ≤ n` and `i ≤ k`, and let `G` be a
graph on the `k`-subsets of an `n`-set in which two vertices are adjacent exactly when they meet in
`k - i` points; as `G` has no loops, this forces `i ≠ 0`. Its adjacency spectrum consists of the
Eberlein value `eberlein n k i 0`, once, and of `eberlein n k i j` with multiplicity
`C(n, j) - C(n, j - 1)` for `1 ≤ j ≤ min k (n - k)`; the sum below is over `j - 1`. -/
theorem adjSpectrum_eq_of_adj_iff_card_inter_eq (hk : k ≤ Fintype.card α) (i : Fin (k + 1))
    {G : SimpleGraph {s : Finset α | s.card = k}} [DecidableRel G.Adj]
    (hG : ∀ s t, G.Adj s t ↔ #((s : Finset α) ∩ t) = k - i) :
    G.adjSpectrum = (eberlein (Fintype.card α) k i 0 : ℝ) ::ₘ
      ∑ j ∈ range (min k (Fintype.card α - k)),
        Multiset.replicate ((Fintype.card α).choose (j + 1) - (Fintype.card α).choose j)
          (eberlein (Fintype.card α) k i (j + 1) : ℝ) := by
  -- The vertex type of `G` is `Set.powersetCard α k` with its membership predicate written out, so
  -- `e` does not change the underlying finset.
  let e : Set.powersetCard α k ≃ {s : Finset α | s.card = k} :=
    Equiv.subtypeEquivRight fun _ ↦ Set.powersetCard.mem_iff
  have hA : G.adjMatrix ℝ = Matrix.reindex e e (adjMat johnsonRel i) := by
    ext s t
    rw [SimpleGraph.adjMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply, adjMat_apply]
    simp only [hG, johnsonRel_eq_iff_card_inter, e, Equiv.subtypeEquivRight_symm_apply_coe]
  rw [G.adjSpectrum_eq_roots_charpoly, hA, Matrix.charpoly_reindex, charpoly_adjMat_johnsonRel hk,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (prod_ne_zero_iff.2 fun j _ ↦
      pow_ne_zero _ (X_sub_C_ne_zero _))), roots_X_sub_C, Multiset.singleton_add,
    roots_prod_X_sub_C_pow]
  simp only [Multiset.nsmul_singleton]

/-- **The adjacency spectrum of the Johnson graph.** For `k ≤ n`, the adjacency spectrum of
`J(n, k)` consists of the degree `k (n - k)`, once, and of `(k - j)(n - k - j) - j` with
multiplicity `C(n, j) - C(n, j - 1)` for `1 ≤ j ≤ min k (n - k)`; the sum below is over `j - 1`. For
`2 * k ≤ n` the last `j` is `k`. -/
theorem adjSpectrum_johnsonGraph (hk : k ≤ Fintype.card α) :
    (johnsonGraph α k).adjSpectrum = ((k : ℝ) * (Fintype.card α - k)) ::ₘ
      ∑ j ∈ range (min k (Fintype.card α - k)),
        Multiset.replicate ((Fintype.card α).choose (j + 1) - (Fintype.card α).choose j)
          (((k : ℝ) - (j + 1)) * (Fintype.card α - k - (j + 1)) - (j + 1)) := by
  rcases k.eq_zero_or_pos with rfl | hk0
  · -- `J(n, 0)` has a single vertex.
    have h : johnsonGraph α 0 = ⊥ := by ext; simp
    simp [h]
  have hG (s t : {s : Finset α | s.card = k}) :
      (johnsonGraph α k).Adj s t ↔ #((s : Finset α) ∩ t) = k - 1 := by
    rw [johnsonGraph_adj]
    refine ⟨fun h ↦ by omega, fun h ↦ ⟨?_, by omega⟩⟩
    rintro rfl
    rw [inter_self, s.property] at h
    omega
  rw [adjSpectrum_eq_of_adj_iff_card_inter_eq hk ⟨1, by omega⟩ hG]
  congr 1
  · simp [hk]
  · refine sum_congr rfl fun j hj ↦ ?_
    have hj := mem_range.1 hj
    rw [eberlein_one_left]
    congr 1
    push_cast [Nat.cast_sub (by omega : j + 1 ≤ k), Nat.cast_sub hk,
      Nat.cast_sub (by omega : j + 1 ≤ Fintype.card α - k)]
    ring

/-- **The adjacency spectrum of the Kneser graph.** For `1 ≤ k ≤ n`, the adjacency spectrum of
`KG(n, k)` consists of the degree `C(n - k, k)`, once, and of `(-1)^j C(n - k - j, k - j)` with
multiplicity `C(n, j) - C(n, j - 1)` for `1 ≤ j ≤ min k (n - k)`; the sum below is over `j - 1`. For
`2 * k ≤ n` the last `j` is `k`; for `n < 2 * k` the graph has no edge and all values are `0`. -/
theorem adjSpectrum_kneserGraph (hk0 : 0 < k) (hk : k ≤ Fintype.card α) :
    (kneserGraph α k).adjSpectrum = ((Fintype.card α - k).choose k : ℝ) ::ₘ
      ∑ j ∈ range (min k (Fintype.card α - k)),
        Multiset.replicate ((Fintype.card α).choose (j + 1) - (Fintype.card α).choose j)
          ((-1) ^ (j + 1) * ((Fintype.card α - k - (j + 1)).choose (k - (j + 1)) : ℝ)) := by
  rw [adjSpectrum_eq_of_adj_iff_card_inter_eq hk (Fin.last k) fun s t ↦ by
    rw [kneserGraph_adj_iff_disjoint hk0, disjoint_iff_inter_eq_empty, Fin.val_last, Nat.sub_self,
      card_eq_zero]]
  congr 1
  · simp
  · refine sum_congr rfl fun j hj ↦ ?_
    have hj := mem_range.1 hj
    rw [Fin.val_last, eberlein_self (by omega)]
    congr 1
    push_cast
    ring

/-- **The least adjacency eigenvalue of the Kneser graph** (Godsil–Royle, Theorem 9.4.3). For
`1 ≤ k` and `2 * k ≤ n`, the least element of the adjacency spectrum of `KG(n, k)` is
`-C(n - k - 1, k - 1)`, the eigenvalue for `j = 1`. -/
theorem isLeast_adjSpectrum_kneserGraph (hk : 1 ≤ k) (hv : 2 * k ≤ Fintype.card α) :
    IsLeast {x | x ∈ (kneserGraph α k).adjSpectrum}
      (-((Fintype.card α - k - 1).choose (k - 1) : ℝ)) := by
  have hmin : min k (Fintype.card α - k) = k := min_eq_left (by omega)
  rw [adjSpectrum_kneserGraph hk (by omega : k ≤ Fintype.card α), hmin]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · -- The value for `j = 1` has multiplicity `n - 1 ≥ 1`.
    refine Multiset.mem_cons_of_mem (Multiset.mem_sum.2 ⟨0, mem_range.2 hk, ?_⟩)
    rw [Multiset.mem_replicate, Nat.choose_one_right, Nat.choose_zero_right, zero_add]
    exact ⟨by omega, by simp⟩
  rcases Multiset.mem_cons.1 hx with rfl | hx
  · -- The degree is nonnegative.
    exact (neg_nonpos.2 (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
  obtain ⟨j, hj, hx⟩ := Multiset.mem_sum.1 hx
  obtain rfl := Multiset.eq_of_mem_replicate hx
  have hj := mem_range.1 hj
  -- The absolute values `C(n - k - j, k - j)` do not increase in `j`, by symmetry and
  -- monotonicity of the binomial coefficients in the upper index.
  have hle : (Fintype.card α - k - (j + 1)).choose (k - (j + 1)) ≤
      (Fintype.card α - k - 1).choose (k - 1) := by
    have h₁ := Nat.choose_symm (n := Fintype.card α - k - (j + 1)) (k := k - (j + 1)) (by omega)
    have h₂ := Nat.choose_symm (n := Fintype.card α - k - 1) (k := k - 1) (by omega)
    have h₃ : Fintype.card α - k - (j + 1) - (k - (j + 1)) = Fintype.card α - k - 1 - (k - 1) := by
      omega
    rw [← h₁, ← h₂, h₃]
    exact Nat.choose_le_choose _ (by omega)
  have habs : |(-1 : ℝ) ^ (j + 1) * ((Fintype.card α - k - (j + 1)).choose (k - (j + 1)) : ℝ)| ≤
      (Fintype.card α - k - 1).choose (k - 1) := by
    simpa [abs_mul] using (Nat.cast_le (α := ℝ)).2 hle
  exact neg_le_of_abs_le habs

/-- The smallest adjacency eigenvalue of `KG(n, k)` is `-C(n - k - 1, k - 1)` for `1 ≤ k` and
`2 * k ≤ n`. -/
theorem smallestEigenvalue_kneserGraph [Nonempty {s : Finset α | s.card = k}] (hk : 1 ≤ k)
    (hv : 2 * k ≤ Fintype.card α) :
    (kneserGraph α k).smallestEigenvalue = -((Fintype.card α - k - 1).choose (k - 1) : ℝ) :=
  (kneserGraph α k).smallestEigenvalue_eq_of_isLeast (isLeast_adjSpectrum_kneserGraph hk hv)

/-! ### Small cases -/

/-- For `2 * k ≤ n` the sum in the spectrum of `J(n, k)` runs over `j = 1, …, k`. -/
example (hk : 2 * k ≤ Fintype.card α) :
    (johnsonGraph α k).adjSpectrum = ((k : ℝ) * (Fintype.card α - k)) ::ₘ ∑ j ∈ range k,
      Multiset.replicate ((Fintype.card α).choose (j + 1) - (Fintype.card α).choose j)
        (((k : ℝ) - (j + 1)) * (Fintype.card α - k - (j + 1)) - (j + 1)) := by
  rw [adjSpectrum_johnsonGraph (by omega), min_eq_left (by omega)]

-- `J(5, 2)` has the spectrum `6, 1⁴, (-2)⁵`.
example : (johnsonGraph (Fin 5) 2).adjSpectrum =
    (6 : ℝ) ::ₘ (Multiset.replicate 4 1 + Multiset.replicate 5 (-2)) := by
  rw [adjSpectrum_johnsonGraph (by simp)]
  norm_num [sum_range_succ, Nat.choose]

-- `J(4, 3)`, with `n < 2 * k`, is the complete graph on four vertices.
example : (johnsonGraph (Fin 4) 3).adjSpectrum = (3 : ℝ) ::ₘ Multiset.replicate 3 (-1) := by
  rw [adjSpectrum_johnsonGraph (by simp)]
  norm_num [sum_range_succ, Nat.choose]

-- `KG(6, 3)` is a perfect matching on twenty vertices; the values for `j = 0, 2` and for
-- `j = 1, 3` coincide.
example : (kneserGraph (Fin 6) 3).adjSpectrum = (1 : ℝ) ::ₘ
    (Multiset.replicate 5 (-1) + Multiset.replicate 9 1 + Multiset.replicate 5 (-1)) := by
  have h : min 3 (Fintype.card (Fin 6) - 3) = 3 := by simp
  rw [adjSpectrum_kneserGraph three_pos (by simp), h, sum_range_succ, sum_range_succ, sum_range_one]
  norm_num [Nat.choose]

-- The least eigenvalue of `KG(7, 3)` is `-C(3, 2) = -3`.
example : IsLeast {x | x ∈ (kneserGraph (Fin 7) 3).adjSpectrum} (-3) := by
  simpa [Nat.choose] using isLeast_adjSpectrum_kneserGraph (α := Fin 7) (k := 3) (by norm_num)
    (by simp)

-- `KG(n, 0)` has a single vertex and the spectrum `0`, not `C(n, 0) = 1`; hence `0 < k`.
example : (kneserGraph α 0).adjSpectrum = {0} := by
  have h : kneserGraph α 0 = ⊥ := (kneserGraph_eq_bot_iff ..).2 (.inl rfl)
  simp [h]

end TauCeti

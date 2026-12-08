/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import TauCeti.Analysis.Matrix.Eigenvalues.ScalarSquare
public import TauCeti.Combinatorics.SimpleGraph.Hamming
import TauCeti.InformationTheory.Hamming

/-!
# Huang's signing of the hypercube

Huang's proof of the sensitivity conjecture rests on a signed adjacency matrix `B` of the
hypercube `Q_d` with `B² = d I`. This file defines such a signing on the words `Fin d → Bool`:
the entry for the edge from `x` that flips the coordinate `i` is `(-1) ^ #{j < i | x j}`, and all
other entries are `0`. It proves that `B` has the hypercube as its pattern, is symmetric, has
trace `0` and squares to `d I`, so that for `d ≥ 1` its eigenvalues are `√d` and `-√d`, each with
multiplicity `2 ^ (d - 1)`.

## Main definitions

* `SimpleGraph.hypercubeSigning d`: the signed adjacency matrix of `Q_d`.

## Main results

* `SimpleGraph.hypercube_adj_iff_exists_update_not`: the neighbours of a word in the hypercube
  are its coordinate flips.
* `SimpleGraph.hypercubeSigning_apply_update`, `SimpleGraph.hypercubeSigning_apply_of_not_adj`:
  the entries of the signing on edges and on non-edges.
* `SimpleGraph.abs_hypercubeSigning`: `|B x y|` is the adjacency matrix of the hypercube.
* `SimpleGraph.hypercubeSigning_transpose`, `SimpleGraph.hypercubeSigning_isHermitian`,
  `SimpleGraph.trace_hypercubeSigning`: `B` is symmetric with trace `0`.
* `SimpleGraph.hypercubeSigning_mul_self`: `B * B = d • 1`.
* `SimpleGraph.map_eigenvalues₀_hypercubeSigning`, `SimpleGraph.hypercubeSigning_spectrum`: for
  `d ≥ 1` the eigenvalues of `B` are `√d` and `-√d`, each of multiplicity `2 ^ (d - 1)`.

## References

* H. Huang, *Induced subgraphs of hypercubes and a proof of the Sensitivity Conjecture*, Annals
  of Mathematics 190 (2019), 949–955, Lemma 2.2. Huang defines a signing of the same pattern by
  the block recursion `A_d = [[A_{d-1}, I], [I, -A_{d-1}]]`.
* K. Naderi and K. Pankrashkin, *Introduction to Spectral Graph Theory*, Compact Textbooks in
  Mathematics, Birkhäuser, 2025, Exercise 2.4.6, pp. 80–81.

The definition and its evaluation lemma are adapted from B. Braams, `lean-ASGT`
(<https://github.com/bjbraams/lean-ASGT>), file `ASGT/GraphSpectra/Interlacing.lean`
(`hypercubeSigning`, `hypercubeSigning_apply`); the proofs are new.
-/

public section

open Finset Function

namespace SimpleGraph

variable {d : ℕ}

/-- **Huang's signing of the `d`-cube**: the entry for the edge from `x` that flips the
coordinate `i` is `(-1) ^ #{j < i | x j}`, and the entries off the edges are `0`. -/
def hypercubeSigning (d : ℕ) : Matrix (Fin d → Bool) (Fin d → Bool) ℝ :=
  Matrix.of fun x y ↦ ∑ i : Fin d,
    if y = Function.update x i (!x i) then
      (-1) ^ (Finset.univ.filter fun j : Fin d ↦ j < i ∧ x j = true).card
    else 0

/-- The defining formula of `hypercubeSigning`: at most one summand is nonzero. -/
theorem hypercubeSigning_apply (d : ℕ) (x y : Fin d → Bool) :
    hypercubeSigning d x y = ∑ i : Fin d,
      if y = Function.update x i (!x i) then
        (-1) ^ (Finset.univ.filter fun j : Fin d ↦ j < i ∧ x j = true).card
      else 0 :=
  (rfl)

/-- The neighbours of a word in the hypercube are its coordinate flips. -/
theorem hypercube_adj_iff_exists_update_not {x y : Fin d → Bool} :
    (hypercube d).Adj x y ↔ ∃ i, y = update x i (!x i) := by
  rw [hammingGraph_adj]
  refine ⟨fun h ↦ ?_, fun ⟨i, hy⟩ ↦ hy ▸
    TauCeti.hammingDist_update_eq_one x i (Bool.not_ne_self _).symm⟩
  obtain ⟨i, hi, hy⟩ := TauCeti.hammingDist_eq_one_iff.1 h
  have hyi : y i = !x i := by
    cases hx : x i <;> cases hy' : y i <;> simp [hx, hy'] at hi ⊢
  exact ⟨i, hyi ▸ hy⟩

/-- The sign `(-1) ^ #{j < i | x j}` that Huang's signing attaches to the flip of the coordinate
`i` at the word `x`. -/
private def flipSign (x : Fin d → Bool) (i : Fin d) : ℝ :=
  (-1) ^ (Finset.univ.filter fun j : Fin d ↦ j < i ∧ x j = true).card

private theorem flipSign_def (x : Fin d → Bool) (i : Fin d) :
    flipSign x i = (-1) ^ (Finset.univ.filter fun j : Fin d ↦ j < i ∧ x j = true).card :=
  (rfl)

private theorem flipSign_mul_self (x : Fin d → Bool) (i : Fin d) :
    flipSign x i * flipSign x i = 1 := by
  rw [flipSign_def, ← mul_pow, neg_mul_neg, one_mul, one_pow]

private theorem abs_flipSign (x : Fin d → Bool) (i : Fin d) : |flipSign x i| = 1 := by
  rw [flipSign_def, abs_pow, abs_neg, abs_one, one_pow]

/-- Changing a coordinate `k ≥ i` does not change the sign of the flip of `i`. -/
private theorem flipSign_update_of_le (x : Fin d → Bool) {i k : Fin d} (h : i ≤ k) (b : Bool) :
    flipSign (update x k b) i = flipSign x i := by
  rw [flipSign_def, flipSign_def]
  congr 2
  ext j
  simp only [mem_filter_univ, and_congr_right_iff]
  intro hj
  rw [update_of_ne (hj.trans_le h).ne]

/-- Flipping a coordinate `i < k` reverses the sign of the flip of `k`. -/
private theorem flipSign_update_of_lt (x : Fin d → Bool) {i k : Fin d} (h : i < k) :
    flipSign (update x i (!x i)) k = -flipSign x k := by
  rw [flipSign_def, flipSign_def]
  cases hx : x i with
  | false =>
    have hset : (univ.filter fun j : Fin d ↦ j < k ∧ update x i (!false) j = true) =
        insert i (univ.filter fun j : Fin d ↦ j < k ∧ x j = true) := by
      ext j
      rcases eq_or_ne j i with rfl | hj
      · simp [h]
      · simp [hj]
    rw [hset, card_insert_of_notMem (by simp [hx]), pow_succ, mul_neg_one]
  | true =>
    have hset : (univ.filter fun j : Fin d ↦ j < k ∧ update x i (!true) j = true) =
        (univ.filter fun j : Fin d ↦ j < k ∧ x j = true).erase i := by
      ext j
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [hj]
    have hmem : i ∈ univ.filter fun j : Fin d ↦ j < k ∧ x j = true := by simp [h, hx]
    rw [hset, ← card_erase_add_one hmem, pow_succ, mul_neg_one, neg_neg]

/-- The two paths between words that differ in the coordinates `i < k` have opposite signs. -/
private theorem flipSign_mul_add_eq_zero (x : Fin d → Bool) {i k : Fin d} (h : i < k) :
    flipSign x i * flipSign (update x i (!x i)) k +
      flipSign x k * flipSign (update x k (!x k)) i = 0 := by
  rw [flipSign_update_of_lt x h, flipSign_update_of_le x h.le]
  ring

/-- The entry of the signing for the edge from `x` that flips the coordinate `i`. -/
theorem hypercubeSigning_apply_update (x : Fin d → Bool) (i : Fin d) :
    hypercubeSigning d x (update x i (!x i)) =
      (-1) ^ (Finset.univ.filter fun j : Fin d ↦ j < i ∧ x j = true).card := by
  -- two flips of `x` agree only if they flip the same coordinate
  have hne (k : Fin d) (hk : k ≠ i) : update x i (!x i) ≠ update x k (!x k) := fun h ↦ by
    have hi := congrFun h i
    rw [update_self, update_of_ne hk.symm] at hi
    exact Bool.not_ne_self _ hi
  rw [hypercubeSigning_apply, Finset.sum_eq_single i (fun k _ hk ↦ ite_eq_right (hne k hk))
    (fun h ↦ absurd (mem_univ i) h), ite_eq_left rfl]

/-- The entry of the signing for the edge into `x` that flips the coordinate `i` back: it equals
the entry of the opposite edge. -/
theorem hypercubeSigning_apply_update_left (x : Fin d → Bool) (i : Fin d) :
    hypercubeSigning d (update x i (!x i)) x =
      (-1) ^ (Finset.univ.filter fun j : Fin d ↦ j < i ∧ x j = true).card := by
  have hback : update (update x i (!x i)) i (!(update x i (!x i)) i) = x := by
    rw [update_self, Bool.not_not, update_idem, update_eq_self]
  have h := hypercubeSigning_apply_update (update x i (!x i)) i
  rw [hback, ← flipSign_def, flipSign_update_of_le x le_rfl] at h
  exact h

/-- The signing vanishes off the edges of the hypercube. -/
theorem hypercubeSigning_apply_of_not_adj {x y : Fin d → Bool} (h : ¬(hypercube d).Adj x y) :
    hypercubeSigning d x y = 0 := by
  rw [hypercubeSigning_apply]
  exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun hy ↦
    h (hypercube_adj_iff_exists_update_not.2 ⟨i, hy⟩)

/-- The diagonal of the signing is `0`. -/
@[simp]
theorem hypercubeSigning_apply_self (d : ℕ) (x : Fin d → Bool) : hypercubeSigning d x x = 0 :=
  hypercubeSigning_apply_of_not_adj (hypercube d).irrefl

/-- The signing has the hypercube as its pattern: `|B x y|` is the adjacency matrix of the
hypercube. -/
theorem abs_hypercubeSigning (d : ℕ) (x y : Fin d → Bool) :
    |hypercubeSigning d x y| = (hypercube d).adjMatrix ℝ x y := by
  rw [adjMatrix_apply]
  by_cases h : (hypercube d).Adj x y
  · obtain ⟨i, rfl⟩ := hypercube_adj_iff_exists_update_not.1 h
    rw [ite_eq_left h, hypercubeSigning_apply_update, ← flipSign_def, abs_flipSign]
  · rw [ite_eq_right h, hypercubeSigning_apply_of_not_adj h, abs_zero]

/-- The signing is a symmetric matrix. -/
@[simp]
theorem hypercubeSigning_transpose (d : ℕ) :
    (hypercubeSigning d).transpose = hypercubeSigning d := by
  ext y x
  rw [Matrix.transpose_apply]
  by_cases h : (hypercube d).Adj x y
  · obtain ⟨i, rfl⟩ := hypercube_adj_iff_exists_update_not.1 h
    rw [hypercubeSigning_apply_update, hypercubeSigning_apply_update_left]
  · rw [hypercubeSigning_apply_of_not_adj h, hypercubeSigning_apply_of_not_adj (mt Adj.symm h)]

/-- The signing is a Hermitian matrix. -/
theorem hypercubeSigning_isHermitian (d : ℕ) : (hypercubeSigning d).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    hypercubeSigning_transpose]

/-- The signing has trace `0`. -/
@[simp]
theorem trace_hypercubeSigning (d : ℕ) : (hypercubeSigning d).trace = 0 := by
  rw [Matrix.trace]
  exact Finset.sum_eq_zero fun x _ ↦ hypercubeSigning_apply_self d x

/-- A product with the signing on the left is a signed sum over the coordinate flips of the row
index. -/
theorem hypercubeSigning_mul_apply (M : Matrix (Fin d → Bool) (Fin d → Bool) ℝ)
    (x z : Fin d → Bool) :
    (hypercubeSigning d * M) x z = ∑ i : Fin d,
      (-1) ^ (Finset.univ.filter fun j : Fin d ↦ j < i ∧ x j = true).card *
        M (update x i (!x i)) z := by
  simp only [Matrix.mul_apply, hypercubeSigning_apply, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_ite_eq' _ _ _ |>.trans (ite_eq_left (mem_univ _))

/-- **Huang's signing squares to `d I`.** The two paths between words at distance `2` have
opposite signs, and each word has `d` neighbours. -/
theorem hypercubeSigning_mul_self (d : ℕ) :
    hypercubeSigning d * hypercubeSigning d = (d : ℝ) • (1 : Matrix _ _ ℝ) := by
  ext x z
  -- the contribution of the path that flips `i` and then `k`
  set f : Fin d → Fin d → ℝ := fun i k ↦ flipSign x i *
    (if z = update (update x i (!x i)) k (!(update x i (!x i)) k) then
      flipSign (update x i (!x i)) k else 0) with hf
  have hexp : (hypercubeSigning d * hypercubeSigning d) x z = ∑ i, ∑ k, f i k := by
    rw [hypercubeSigning_mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hypercubeSigning_apply, Finset.mul_sum]
    simp only [hf, flipSign_def]
  have hdiag (i : Fin d) : f i i = if z = x then 1 else 0 := by
    simp only [hf, update_self, Bool.not_not, update_idem, update_eq_self,
      flipSign_update_of_le x le_rfl, mul_ite, mul_zero, flipSign_mul_self]
  have hoff (i k : Fin d) (hik : i ≠ k) : f i k + f k i = 0 := by
    have hcomm : update (update x k (!x k)) i (!(update x k (!x k)) i) =
        update (update x i (!x i)) k (!(update x i (!x i)) k) := by
      rw [update_of_ne hik, update_of_ne hik.symm, update_comm hik]
    simp only [hf, hcomm]
    split_ifs
    · rcases lt_or_gt_of_ne hik with h | h
      · exact flipSign_mul_add_eq_zero x h
      · rw [add_comm]
        exact flipSign_mul_add_eq_zero x h
    · rw [mul_zero, mul_zero, add_zero]
  -- the off-diagonal paths cancel in pairs, so twice the sum is twice its diagonal part
  have htwo : (∑ i, ∑ k, f i k) + ∑ i, ∑ k, f i k = (∑ i, f i i) + ∑ i, f i i := by
    nth_rewrite 2 [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.sum_eq_single i (fun k _ hk ↦ hoff i k hk.symm) (fun h ↦ absurd (mem_univ i) h)
  have hS : ∑ i, ∑ k, f i k = ∑ i, f i i := by linarith
  rw [hexp, hS]
  simp only [hdiag, Finset.sum_const, card_univ, Fintype.card_fin, Matrix.smul_apply,
    Matrix.one_apply, eq_comm (a := z), nsmul_eq_mul, smul_eq_mul]

/-- For `d ≥ 1` the eigenvalues of Huang's signing are `√d` and `-√d`, each of multiplicity
`2 ^ (d - 1)`. -/
theorem map_eigenvalues₀_hypercubeSigning {d : ℕ} (hd : 1 ≤ d) :
    Multiset.map (hypercubeSigning_isHermitian d).eigenvalues₀ Finset.univ.val =
      Multiset.replicate (2 ^ (d - 1)) √d + Multiset.replicate (2 ^ (d - 1)) (-√d) := by
  have hcard : Fintype.card (Fin d → Bool) / 2 = 2 ^ (d - 1) := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_succ,
      Nat.mul_div_cancel _ two_pos, Nat.add_sub_cancel]
  rw [← hcard]
  exact Matrix.IsHermitian.map_eigenvalues₀_eq_replicate_add_replicate_of_mul_self_eq_smul_one
    _ (Nat.cast_ne_zero.2 (by omega)) (hypercubeSigning_mul_self d) (trace_hypercubeSigning d)

/-- **The spectrum of Huang's signing.** The signing is symmetric and, for `d ≥ 1`, has the
eigenvalues `√d` and `-√d`, each of multiplicity `2 ^ (d - 1)`. -/
theorem hypercubeSigning_spectrum {d : ℕ} (hd : 1 ≤ d) :
    ∃ h : (hypercubeSigning d).IsHermitian,
      Multiset.map h.eigenvalues₀ Finset.univ.val =
        Multiset.replicate (2 ^ (d - 1)) √d + Multiset.replicate (2 ^ (d - 1)) (-√d) :=
  ⟨hypercubeSigning_isHermitian d, map_eigenvalues₀_hypercubeSigning hd⟩

end SimpleGraph

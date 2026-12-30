/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Combinatorics.SimpleGraph.ShannonCapacity
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank.Kronecker

/-!
# Haemers' rank bound for strong graph powers and Shannon capacity

A matrix fits a graph if its diagonal entries are nonzero and its entries at distinct
nonadjacent vertices vanish. Symmetry is not required.

* `SimpleGraph.indepNum_le_rank` bounds the independence number of a finite graph by the rank
  of any fitting matrix over a semiring with the strong rank condition and right cancellation
  by nonzero elements.
* `SimpleGraph.kroneckerPower_fits_strongPow` shows that if `B` fits `G`, then
  `B.kroneckerPower (Fin k)` fits `G.strongPow k`, even for infinite graphs and for `k = 0`.
  The entries may lie in any nontrivial commutative monoid with zero and no zero divisors.
* For a finite graph, `SimpleGraph.indepNum_strongPow_le_rank_pow` bounds the independence
  number of its `k`-th strong power by the `k`-th power of the rank of any fitting matrix over
  a field. This estimate underlies Haemers' upper bound on Shannon capacity.

* `SimpleGraph.shannonCapacity_le_rank`: **Haemers' rank bound**, `Θ(G) ≤ rank B` for every
  matrix `B` over a field that fits the finite graph `G`.
* `SimpleGraph.shannonCapacity_le_card_sub_count_adjSpectrum`: `Θ(G) ≤ n - m(θ)`, where `m(θ)` is
  the multiplicity of `θ ≠ 0` in the adjacency spectrum of a graph on `n` vertices.

## References

* W. Haemers, *An upper bound for the Shannon capacity of a graph*.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, §3.7, pp. 43–45, Theorem 3.7.8.
-/

namespace SimpleGraph

variable {V : Type*} [Finite V]

/-- Over a semiring with the strong rank condition and right cancellation by nonzero elements,
the independence number of a finite graph is at most the rank of any fitting matrix. -/
public theorem indepNum_le_rank {R : Type*} [Semiring R] [StrongRankCondition R]
    [IsRightCancelMulZero R] (G : SimpleGraph V)
    (B : Matrix V V R) (hdiag : ∀ x, B x x ≠ 0)
    (hoff : ∀ x y, x ≠ y → ¬ G.Adj x y → B x y = 0) :
    G.indepNum ≤ B.rank := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have := Fintype.ofFinite V
  have h := B.cRank_submatrix_le (Subtype.val : s → V) (Subtype.val : s → V)
  rw [Matrix.cRank_eq_lift_mk_of_diag_ne_zero_of_offDiag_eq_zero] at h
  · simpa [hs.card_eq] using
      Cardinal.toNat_le_toNat h (B.cRank_le_card_width.trans_lt Cardinal.natCast_lt_aleph0)
  · intro i
    rw [Matrix.submatrix_apply]
    exact hdiag i
  · intro i j hij
    rw [Matrix.submatrix_apply]
    have hne := Subtype.coe_ne_coe.mpr hij
    exact hoff _ _ hne (G.isIndepSet_iff.mp hs.isIndepSet
      (Finset.mem_coe.mpr i.property) (Finset.mem_coe.mpr j.property) hne)

omit [Finite V] in
/-- Over a nontrivial commutative monoid with zero and no zero divisors, the `k`-th Kronecker
power of a fitting matrix fits the `k`-th strong power of the graph. -/
public theorem kroneckerPower_fits_strongPow {K : Type*} [CommMonoidWithZero K]
    [Nontrivial K] [NoZeroDivisors K] (G : SimpleGraph V) (B : Matrix V V K)
    (hdiag : ∀ x, B x x ≠ 0)
    (hoff : ∀ x y, x ≠ y → ¬ G.Adj x y → B x y = 0) (k : ℕ) :
    (∀ x, B.kroneckerPower (Fin k) x x ≠ 0) ∧
    (∀ x y, x ≠ y → ¬ (G.strongPow k).Adj x y → B.kroneckerPower (Fin k) x y = 0) := by
  constructor
  · intro x
    simp [Finset.prod_ne_zero_iff, hdiag]
  · intro x y hxy hnonadj
    rw [strongPow_adj, and_iff_right hxy, not_forall] at hnonadj
    obtain ⟨i, hi⟩ := hnonadj
    obtain ⟨hne, hna⟩ := not_or.mp hi
    rw [Matrix.kroneckerPower_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hoff _ _ hne hna)

/-- **Haemers' bound for strong powers.** If a matrix over a field has nonzero diagonal and
vanishes at distinct nonadjacent pairs of a finite graph, then the independence number of
the `k`-th strong power is at most the `k`-th power of the matrix rank. -/
public theorem indepNum_strongPow_le_rank_pow {K : Type*} [Field K] (G : SimpleGraph V)
    (B : Matrix V V K) (hdiag : ∀ x, B x x ≠ 0)
    (hoff : ∀ x y, x ≠ y → ¬ G.Adj x y → B x y = 0) (k : ℕ) :
    (G.strongPow k).indepNum ≤ B.rank ^ k := by
  obtain ⟨hd, ho⟩ := G.kroneckerPower_fits_strongPow B hdiag hoff k
  refine ((G.strongPow k).indepNum_le_rank (B.kroneckerPower (Fin k)) hd ho).trans ?_
  simpa only [Fintype.card_fin] using B.rank_kroneckerPower_le (Fin k)

/-- **Haemers' rank bound.** If a matrix `B` over a field has nonzero diagonal and vanishes at
distinct nonadjacent pairs of a finite graph `G`, then the Shannon capacity of `G` is at most the
rank of `B`. -/
public theorem shannonCapacity_le_rank (G : SimpleGraph V) {K : Type*} [Field K]
    (B : Matrix V V K) (hdiag : ∀ x, B x x ≠ 0)
    (hoff : ∀ x y, x ≠ y → ¬ G.Adj x y → B x y = 0) :
    G.shannonCapacity ≤ B.rank := by
  refine G.shannonCapacity_le fun k hk ↦ ?_
  rw [one_div, Real.rpow_inv_le_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by positivity), Real.rpow_natCast]
  exact_mod_cast G.indepNum_strongPow_le_rank_pow B hdiag hoff k

omit [Finite V] in
/-- The Shannon capacity of a graph on `n` vertices is at most `n` minus the multiplicity of `θ` in
the adjacency spectrum, for every `θ ≠ 0`. If `θ` is not an eigenvalue, the bound is `n`. -/
public theorem shannonCapacity_le_card_sub_count_adjSpectrum [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq V] {θ : ℝ} (hθ : θ ≠ 0) :
    G.shannonCapacity ≤ (Fintype.card V : ℝ) - G.adjSpectrum.count θ := by
  have h := G.shannonCapacity_le_rank (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)
    (fun x ↦ by simpa using hθ) (fun x y hxy hadj ↦ by simp [hxy, hadj])
  rwa [G.count_adjSpectrum_eq_card_sub_rank, Nat.cast_sub (Matrix.rank_le_card_width _),
    sub_sub_cancel]

end SimpleGraph

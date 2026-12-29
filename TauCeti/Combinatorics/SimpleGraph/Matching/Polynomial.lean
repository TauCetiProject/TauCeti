/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import TauCeti.Combinatorics.SimpleGraph.Matching.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.LinearCombination
import TauCeti.Combinatorics.SimpleGraph.Maps
import TauCeti.Combinatorics.SimpleGraph.Subgraph
import TauCeti.Combinatorics.SimpleGraph.Sum
import TauCeti.Data.Finset.Card

/-!
# The matching polynomial of a finite simple graph

For a simple graph `G`, the number `G.matchingCount k` counts the matchings of `G` with exactly
`k` edges, a matching being a subgraph `M` with `M.IsMatching`. Since a matching is determined by
its edge set (`SimpleGraph.Subgraph.IsMatching.injOn_edgeSet`), this is the number of sets of `k`
pairwise disjoint edges of `G`.

On a finite vertex type with `n` vertices the *matching polynomial* is
`μ(G, x) = Σ_(0 ≤ k ≤ n/2) (-1)^k m_k x^(n - 2k)`, an element of `ℤ[X]`. With this sign
convention a single edge has `μ = x² - 1`, which has real roots; the matching polynomial is a
relative of the characteristic polynomial of the adjacency matrix, and for forests the two agree.

## Main definitions

* `SimpleGraph.matchingCount G k`: the number `m_k` of matchings of `G` with `k` edges.
* `SimpleGraph.matchingPolynomial G`: the matching polynomial of `G`, meaningful for `[Finite V]`.

## Main results

* `SimpleGraph.matchingCount_zero`, `SimpleGraph.matchingCount_one`: `m_0 = 1` and `m_1` is the
  number of edges.
* `SimpleGraph.matchingCount_eq_zero_of_card_lt_two_mul`: there is no matching with more than
  `n / 2` edges.
* `SimpleGraph.matchingCount_card_div_two`: for `n` even, `m_(n/2)` counts the perfect matchings.
* `SimpleGraph.matchingCount_eq_card_filter_powersetCard`: `m_k` is the number of sets of `k`
  edges covering `2 k` vertices, a decidable count.
* `SimpleGraph.coeff_matchingPolynomial_card_sub_two_mul`: the coefficient of `x^(n - 2k)` is
  `(-1)^k m_k`, and `SimpleGraph.coeff_matchingPolynomial_eq_zero_of_odd`: only powers `x^j` with
  `j ≡ n (mod 2)` occur.
* `SimpleGraph.monic_matchingPolynomial`, `SimpleGraph.natDegree_matchingPolynomial`: `μ(G)` is
  monic of degree `n`.
* `SimpleGraph.natTrailingDegree_matchingPolynomial`: the least power in `μ(G)` is `t^(n - 2ν)`,
  where `ν` is the matching number, stated as `natTrailingDegree μ(G) + 2ν = n` in `ℕ∞`.
* `SimpleGraph.coeff_matchingPolynomial_card_sub_one`,
  `SimpleGraph.coeff_matchingPolynomial_card_sub_two`: on a nonempty vertex type the coefficient
  of `x^(n - 1)` is `0` and that of `x^(n - 2)` is minus the number of edges.
* `SimpleGraph.coeff_zero_matchingPolynomial`: the constant coefficient is `(-1)^(n/2)` times the
  number of perfect matchings.
* `SimpleGraph.matchingPolynomial_eq_finsum`: `μ(G)` is the sum of `(-1)^|M| x^(n - 2|M|)` over
  the matchings `M` of `G`.
* `SimpleGraph.matchingPolynomial_induce`: `μ(G.induce s)` is the sum of
  `(-1)^|M| x^(|s| - 2|M|)` over the matchings `M` of `G` whose vertices lie in `s`.
* `SimpleGraph.matchingPolynomial_sum`: `μ` is multiplicative on disjoint unions,
  `μ(G ⊕g H) = μ(G) μ(H)` (Godsil, Theorem 2.1 (a)).
* `SimpleGraph.derivative_matchingPolynomial`: the derivative of `μ(G)` is `Σ_v μ(G - v)`, where
  `G - v` is `G.induce {v}ᶜ` (Godsil, Theorem 2.1 (d)). Both follow by regrouping the sum over
  matchings: a matching of `G ⊕g H` is a pair of matchings, and a matching of `G` with `k` edges
  misses exactly `n - 2k` vertices.
* `SimpleGraph.matchingCount_congr`, `SimpleGraph.matchingPolynomial_congr`: isomorphic graphs
  have the same matching numbers and the same matching polynomial.
* `SimpleGraph.matchingPolynomial_induce_eq_mul_induce_sdiff`: if no edge joins `t ⊆ s` to
  `s \ t`, then `μ(G[s]) = μ(G[t]) μ(G[s \ t])` for the induced graphs, and
  `SimpleGraph.matchingPolynomial_induce_induce`: inducing twice is inducing once.
* `SimpleGraph.matchingPolynomial_iSup_map_sigmaMk`: `μ` of the disjoint union of finitely many
  graphs `G i` on the fibres of a sigma type is `∏ i, μ(G i)`.

* `SimpleGraph.matchingPolynomial_eq_X_mul_sub_sum`: the vertex-deletion recurrence
  `μ(G) = x μ(G - u) - Σ_(w ~ u) μ(G - u - w)` (Godsil, Theorem 2.1 (c)).
* `SimpleGraph.matchingPolynomial_eq_deleteEdges_sub`: the edge-deletion recurrence
  `μ(G) = μ(G - uv) - μ(G - u - v)` (Godsil, Theorem 2.1 (b)), obtained by comparing the
  vertex recurrences at `u` before and after deleting `uv`.

## References

* C. D. Godsil, *Algebraic matching theory*, Electron. J. Combin. 2 (1995), #R8, §§1–2.
* A. W. Marcus, D. A. Spielman, N. Srivastava, *Interlacing families I: bipartite Ramanujan
  graphs of all degrees*, Ann. of Math. 182 (2015), §3.

The trailing degree is adapted from lean-ASGT, <https://github.com/bjbraams/lean-ASGT>,
file `ASGT/GraphPolynomials/Matching.lean` (`natTrailingDegree_matchingPolynomial`), where
the matching number is a natural number defined through finsets of edges.
-/

public section

open Polynomial

namespace SimpleGraph

variable {V : Type*}

/-- The number `m_k` of matchings of `G` with exactly `k` edges. A matching is a subgraph `M` of
`G` with `M.IsMatching`, so its vertex set is exactly the set of matched vertices. -/
noncomputable def matchingCount (G : SimpleGraph V) (k : ℕ) : ℕ :=
  {M : G.Subgraph | M.IsMatching ∧ M.edgeSet.ncard = k}.ncard

/-- The matching polynomial `μ(G, x) = Σ_(0 ≤ k ≤ n/2) (-1)^k m_k x^(n - 2k)` of a simple graph
on a finite vertex type with `n` vertices, where `m_k = G.matchingCount k`. It is monic of degree
`n` (`SimpleGraph.monic_matchingPolynomial`, `SimpleGraph.natDegree_matchingPolynomial`). The
definition makes sense on any vertex type, but is meaningful only for `[Finite V]`: on an infinite
type `Nat.card V = 0` and it is a junk constant. -/
noncomputable def matchingPolynomial (G : SimpleGraph V) : ℤ[X] :=
  ∑ k ∈ Finset.range (Nat.card V / 2 + 1),
    C ((-1) ^ k * (G.matchingCount k : ℤ)) * X ^ (Nat.card V - 2 * k)

variable {k : ℕ}

theorem matchingCount_def (G : SimpleGraph V) (k : ℕ) :
    G.matchingCount k = {M : G.Subgraph | M.IsMatching ∧ M.edgeSet.ncard = k}.ncard := by
  rw [matchingCount]

theorem matchingPolynomial_def (G : SimpleGraph V) :
    G.matchingPolynomial = ∑ k ∈ Finset.range (Nat.card V / 2 + 1),
      C ((-1) ^ k * (G.matchingCount k : ℤ)) * X ^ (Nat.card V - 2 * k) := by
  rw [matchingPolynomial]

/-! ### The matching numbers -/

/-- The empty subgraph is the only matching without edges. -/
@[simp]
theorem matchingCount_zero [Finite V] (G : SimpleGraph V) : G.matchingCount 0 = 1 := by
  rw [matchingCount_def, Set.ncard_eq_one]
  refine ⟨⊥, Set.eq_singleton_iff_unique_mem.2 ⟨⟨Subgraph.isMatching_bot, by simp⟩, ?_⟩⟩
  rintro M ⟨hM, hk⟩
  rw [Subgraph.eq_bot_iff_verts_eq_empty, ← Set.ncard_eq_zero, hM.ncard_verts, hk]

/-- A matching with `k` edges covers `2 k` vertices, so there is none when `n < 2 k`. -/
theorem matchingCount_eq_zero_of_card_lt_two_mul [Finite V] (G : SimpleGraph V)
    (hk : Nat.card V < 2 * k) : G.matchingCount k = 0 := by
  rw [matchingCount_def, Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem]
  rintro M ⟨hM, rfl⟩
  exact (Subgraph.IsMatching.two_mul_ncard_edgeSet_le_card hM).not_gt hk

/-- The matchings with one edge are the single edges of `G`. -/
theorem matchingCount_one (G : SimpleGraph V) :
    G.matchingCount 1 = G.edgeSet.ncard := by
  have hinj : Set.InjOn Subgraph.edgeSet {M : G.Subgraph | M.IsMatching ∧ M.edgeSet.ncard = 1} :=
    Subgraph.IsMatching.injOn_edgeSet.mono fun _ hM ↦ hM.1
  rw [matchingCount_def, ← hinj.ncard_image,
    ← Set.ncard_image_of_injective G.edgeSet Set.singleton_injective]
  refine congrArg Set.ncard (Set.ext fun s ↦ ?_)
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨M, ⟨-, hM⟩, rfl⟩
    obtain ⟨e, he⟩ := Set.ncard_eq_one.1 hM
    exact ⟨e, M.edgeSet_subset (he ▸ Set.mem_singleton e), he.symm⟩
  · rintro ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | mk v w =>
      rw [mem_edgeSet] at he
      exact ⟨G.subgraphOfAdj he, ⟨Subgraph.IsMatching.subgraphOfAdj he, by simp⟩, by simp⟩

/-- On a vertex type with an even number `n` of vertices, the matchings with `n / 2` edges are the
perfect matchings. -/
theorem matchingCount_card_div_two [Finite V] (G : SimpleGraph V) (hn : Even (Nat.card V)) :
    G.matchingCount (Nat.card V / 2) = {M : G.Subgraph | M.IsPerfectMatching}.ncard := by
  rw [matchingCount_def]
  congr 1
  ext M
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hM, hk⟩
    refine ⟨hM, fun v ↦ ?_⟩
    by_contra hv
    have h := Set.ncard_lt_card (s := M.verts) fun h ↦ hv (h ▸ Set.mem_univ v)
    rw [hM.ncard_verts, hk] at h
    obtain ⟨m, hm⟩ := hn
    omega
  · intro hM
    have := hM.two_mul_ncard_edgeSet
    exact ⟨hM.1, by omega⟩

/-- The graph without edges has only the empty matching. -/
theorem matchingCount_bot (k : ℕ) :
    (⊥ : SimpleGraph V).matchingCount k = if k = 0 then 1 else 0 := by
  rw [matchingCount_def]
  simp only [Subgraph.isMatching_of_bot_iff]
  split_ifs with hk
  · subst hk
    rw [← Set.ncard_singleton (⊥ : (⊥ : SimpleGraph V).Subgraph)]
    exact congrArg Set.ncard
      (Set.ext fun M ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [Set.mem_singleton_iff.1 h]⟩⟩)
  · rw [← Set.ncard_empty (⊥ : SimpleGraph V).Subgraph]
    exact congrArg Set.ncard
      (Set.eq_empty_iff_forall_notMem.2 fun M ⟨hM, h⟩ ↦ hk (by simp [← h, hM]))

open scoped Finset in
/-- On a graph with finitely many edges, `m_k` is the number of sets of `k` edges of `G` that
cover `2 k` vertices, that is, of sets of `k` pairwise disjoint edges. The right-hand side is
decidable, so this computes `m_k` for explicit graphs. -/
theorem matchingCount_eq_card_filter_powersetCard [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (k : ℕ) :
    G.matchingCount k =
      #{t ∈ G.edgeFinset.powersetCard k | #(t.biUnion Sym2.toFinset) = 2 * k} := by
  have hinj : Set.InjOn Subgraph.edgeSet {M : G.Subgraph | M.IsMatching ∧ M.edgeSet.ncard = k} :=
    Subgraph.IsMatching.injOn_edgeSet.mono fun _ hM ↦ hM.1
  rw [matchingCount_def, ← hinj.ncard_image, ← Set.ncard_coe_finset,
    ← Set.ncard_image_of_injective _ Finset.coe_injective]
  congr 1
  ext s
  simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_powersetCard]
  constructor
  · -- The edge set of a matching with `k` edges covers its `2 k` vertices.
    rintro ⟨M, ⟨hM, rfl⟩, rfl⟩
    have hfin : M.edgeSet.Finite := G.edgeSet.toFinite.subset M.edgeSet_subset
    refine ⟨hfin.toFinset, ⟨⟨fun e he ↦ ?_, (Set.ncard_eq_toFinset_card _ hfin).symm⟩, ?_⟩,
      hfin.coe_toFinset⟩
    · exact mem_edgeFinset.2 (M.edgeSet_subset (hfin.mem_toFinset.1 he))
    · have hverts : (↑(hfin.toFinset.biUnion Sym2.toFinset) : Set V) = M.verts := by
        rw [hM.verts_eq_biUnion_edgeSet]
        ext v
        simp [Sym2.mem_toFinset]
      rw [← Set.ncard_coe_finset, hverts, hM.ncard_verts, Set.ncard_eq_toFinset_card _ hfin]
  · -- `k` edges covering `2 k` vertices are pairwise disjoint, so they form a matching.
    rintro ⟨t, ⟨⟨hsub, rfl⟩, hcov⟩, rfl⟩
    have ht : (t : Set (Sym2 V)) ⊆ G.edgeSet := fun e he ↦ mem_edgeFinset.1 (hsub he)
    have hsum : ∑ e ∈ t, #e.toFinset = 2 * #t := by
      rw [Finset.sum_congr rfl fun e he ↦
        Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (ht he))]
      simp [mul_comm]
    have hdisj : (t : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := by
      rw [← Finset.card_biUnion_eq_sum_card_iff, hcov, hsum]
    obtain ⟨M, hM, hMt⟩ := Subgraph.exists_isMatching_edgeSet_eq ht hdisj
    exact ⟨M, ⟨hM, by rw [hMt, Set.ncard_coe_finset]⟩, hMt⟩

/-! ### Coefficients, degree and leading coefficient -/

/-- Every coefficient of the matching polynomial, as a sum over the summands of its definition. -/
private theorem coeff_matchingPolynomial_eq_sum (G : SimpleGraph V) (j : ℕ) :
    G.matchingPolynomial.coeff j = ∑ k ∈ Finset.range (Nat.card V / 2 + 1),
      if j = Nat.card V - 2 * k then (-1) ^ k * (G.matchingCount k : ℤ) else 0 := by
  simp only [matchingPolynomial_def, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite,
    mul_one, mul_zero]

/-- The coefficient of `x^(n - 2k)` in the matching polynomial is `(-1)^k m_k`. -/
theorem coeff_matchingPolynomial_card_sub_two_mul (G : SimpleGraph V)
    (hk : 2 * k ≤ Nat.card V) :
    G.matchingPolynomial.coeff (Nat.card V - 2 * k) = (-1) ^ k * (G.matchingCount k : ℤ) := by
  rw [coeff_matchingPolynomial_eq_sum, Finset.sum_eq_single k]
  · simp
  · intro i hi hik
    rw [Finset.mem_range] at hi
    rw [ite_eq_right (by omega)]
  · intro hk'
    rw [Finset.mem_range] at hk'
    omega

/-- Only the powers `x^j` with `j ≡ n (mod 2)` occur in the matching polynomial. -/
theorem coeff_matchingPolynomial_eq_zero_of_odd (G : SimpleGraph V) {j : ℕ}
    (hj : Odd (Nat.card V + j)) : G.matchingPolynomial.coeff j = 0 := by
  rw [coeff_matchingPolynomial_eq_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ite_eq_right ?_
  rintro rfl
  rw [Finset.mem_range] at hk
  obtain ⟨m, hm⟩ := hj
  omega

/-- The matching polynomial has degree at most the number of vertices. -/
theorem natDegree_matchingPolynomial_le (G : SimpleGraph V) :
    G.matchingPolynomial.natDegree ≤ Nat.card V := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun j hj ↦ ?_
  rw [coeff_matchingPolynomial_eq_sum]
  exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by omega)

/-- The leading coefficient `m_0` of the matching polynomial. -/
@[simp]
theorem coeff_matchingPolynomial_card [Finite V] (G : SimpleGraph V) :
    G.matchingPolynomial.coeff (Nat.card V) = 1 := by
  simpa using G.coeff_matchingPolynomial_card_sub_two_mul (k := 0) (Nat.zero_le _)

/-- The matching polynomial has degree exactly the number of vertices. -/
@[simp]
theorem natDegree_matchingPolynomial [Finite V] (G : SimpleGraph V) :
    G.matchingPolynomial.natDegree = Nat.card V :=
  natDegree_eq_of_le_of_coeff_ne_zero G.natDegree_matchingPolynomial_le (by simp)

/-- The matching polynomial is monic. -/
theorem monic_matchingPolynomial [Finite V] (G : SimpleGraph V) : G.matchingPolynomial.Monic := by
  rw [Monic, leadingCoeff, natDegree_matchingPolynomial, coeff_matchingPolynomial_card]

/-- There is no matching with more edges than the matching number. -/
theorem matchingCount_eq_zero_of_matchingNum_lt {G : SimpleGraph V} (h : G.matchingNum < k) :
    G.matchingCount k = 0 := by
  have hempty : {M : G.Subgraph | M.IsMatching ∧ M.edgeSet.ncard = k} = ∅ :=
    Set.eq_empty_of_forall_notMem fun M ⟨hM, hk⟩ ↦
      (hk ▸ hM.ncard_edgeSet_le_matchingNum).not_gt h
  rw [matchingCount_def, hempty, Set.ncard_empty]

/-- On a finite vertex type there is a matching whose number of edges is the matching number. -/
theorem matchingCount_toNat_matchingNum_ne_zero {G : SimpleGraph V} [Finite V] :
    G.matchingCount G.matchingNum.toNat ≠ 0 := by
  obtain ⟨M, hM, he⟩ := G.matchingNum_exists matchingNum_ne_top_of_finite
  rw [matchingCount_def]
  exact Set.ncard_ne_zero_of_mem (a := M) ⟨hM, by rw [Set.ncard_def, he]⟩

/-- **The lowest term of the matching polynomial.** The least power of `t` occurring in the
matching polynomial of a graph on `n` vertices is `t^(n - 2ν)`, where `ν` is the matching number;
stated in `ℕ∞` without subtraction. -/
theorem natTrailingDegree_matchingPolynomial [Finite V] (G : SimpleGraph V) :
    (G.matchingPolynomial.natTrailingDegree : ℕ∞) + 2 * G.matchingNum = Nat.card V := by
  set ν := G.matchingNum.toNat
  have hν : G.matchingNum = ν := (ENat.natCast_toNat matchingNum_ne_top_of_finite).symm
  have h2ν : 2 * ν ≤ Nat.card V := by
    have h := G.two_mul_matchingNum_le_card
    rw [hν, ENat.card_eq_coe_natCard] at h
    exact_mod_cast h
  suffices G.matchingPolynomial.natTrailingDegree = Nat.card V - 2 * ν by
    rw [this, hν]
    norm_cast
    omega
  refine le_antisymm (natTrailingDegree_le_of_ne_zero ?_)
    (le_natTrailingDegree G.monic_matchingPolynomial.ne_zero fun j hj ↦ ?_)
  · rw [G.coeff_matchingPolynomial_card_sub_two_mul h2ν]
    simpa using matchingCount_toNat_matchingNum_ne_zero
  -- Below `t^(n - 2ν)` only the powers `t^(n - 2k)` with `k > ν` have the parity of `n`.
  rcases Nat.even_or_odd (Nat.card V + j) with ⟨m, hm⟩ | hodd
  · obtain ⟨k, hk, rfl⟩ : ∃ k, 2 * k ≤ Nat.card V ∧ j = Nat.card V - 2 * k :=
      ⟨(Nat.card V - j) / 2, by omega, by omega⟩
    have hνk : G.matchingNum < k := by
      rw [hν]
      exact_mod_cast (by omega : ν < k)
    rw [G.coeff_matchingPolynomial_card_sub_two_mul hk,
      matchingCount_eq_zero_of_matchingNum_lt hνk, Nat.cast_zero, mul_zero]
  · exact G.coeff_matchingPolynomial_eq_zero_of_odd hodd

/-- On a nonempty vertex type the coefficient of `x^(n - 1)` vanishes. -/
theorem coeff_matchingPolynomial_card_sub_one [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.matchingPolynomial.coeff (Nat.card V - 1) = 0 := by
  have := Nat.card_pos (α := V)
  exact G.coeff_matchingPolynomial_eq_zero_of_odd ⟨Nat.card V - 1, by omega⟩

/-- On a nonempty vertex type the coefficient of `x^(n - 2)` is minus the number of edges. -/
theorem coeff_matchingPolynomial_card_sub_two [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.matchingPolynomial.coeff (Nat.card V - 2) = -(G.edgeSet.ncard : ℤ) := by
  rw [← matchingCount_one]
  rcases Nat.lt_or_ge (Nat.card V) 2 with hn | hn
  · have := Nat.card_pos (α := V)
    rw [G.matchingCount_eq_zero_of_card_lt_two_mul (by omega), Nat.cast_zero, neg_zero]
    exact G.coeff_matchingPolynomial_eq_zero_of_odd ⟨0, by omega⟩
  · simpa using G.coeff_matchingPolynomial_card_sub_two_mul (k := 1) hn

/-- The constant coefficient of the matching polynomial is `(-1)^(n/2)` times the number of
perfect matchings; both sides vanish when `n` is odd. -/
theorem coeff_zero_matchingPolynomial [Finite V] (G : SimpleGraph V) :
    G.matchingPolynomial.coeff 0 =
      (-1) ^ (Nat.card V / 2) * ({M : G.Subgraph | M.IsPerfectMatching}.ncard : ℤ) := by
  rcases Nat.even_or_odd (Nat.card V) with hn | hn
  · rw [← G.matchingCount_card_div_two hn,
      ← G.coeff_matchingPolynomial_card_sub_two_mul (Nat.mul_div_le _ _)]
    obtain ⟨m, hm⟩ := hn
    congr 1
    omega
  · rw [G.ncard_isPerfectMatching_eq_zero_of_odd hn, Nat.cast_zero, mul_zero]
    exact G.coeff_matchingPolynomial_eq_zero_of_odd (by simpa using hn)

/-! ### The matching polynomial as a sum over matchings -/

/-- The matching polynomial is the sum of `(-1)^|M| x^(n - 2|M|)` over all matchings `M` of `G`,
where `|M|` is the number of edges of `M`. -/
theorem matchingPolynomial_eq_finsum [Finite V] (G : SimpleGraph V) :
    G.matchingPolynomial = ∑ᶠ M : {M : G.Subgraph // M.IsMatching},
      C ((-1) ^ M.val.edgeSet.ncard) * X ^ (Nat.card V - 2 * M.val.edgeSet.ncard) := by
  classical
  have := Fintype.ofFinite {M : G.Subgraph // M.IsMatching}
  have hmaps : ∀ M ∈ (Finset.univ : Finset {M : G.Subgraph // M.IsMatching}),
      M.val.edgeSet.ncard ∈ Finset.range (Nat.card V / 2 + 1) := fun M _ ↦ by
    have := M.property.two_mul_ncard_edgeSet_le_card
    rw [Finset.mem_range]
    omega
  rw [finsum_eq_sum_of_fintype, matchingPolynomial_def, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcard : (Finset.univ.filter fun M : {M : G.Subgraph // M.IsMatching} ↦
      M.val.edgeSet.ncard = k).card = G.matchingCount k := by
    rw [matchingCount_def, ← Set.ncard_coe_finset,
      ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext M
    simp [and_comm]
  rw [Finset.sum_congr rfl fun M hM ↦ by rw [(Finset.mem_filter.1 hM).2], Finset.sum_const,
    hcard, nsmul_eq_mul, C_mul, map_natCast]
  ring

/-! ### Disjoint unions -/

section sum

variable {W : Type*}

/-- The matching polynomial is multiplicative on disjoint unions:
`μ(G ⊕g H) = μ(G) μ(H)`. -/
theorem matchingPolynomial_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).matchingPolynomial = G.matchingPolynomial * H.matchingPolynomial := by
  classical
  have := Fintype.ofFinite {A : G.Subgraph // A.IsMatching}
  have := Fintype.ofFinite {B : H.Subgraph // B.IsMatching}
  have := Fintype.ofFinite {M : (G ⊕g H).Subgraph // M.IsMatching}
  rw [matchingPolynomial_eq_finsum, matchingPolynomial_eq_finsum, matchingPolynomial_eq_finsum,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  -- Matchings of `G ⊕g H` are pairs of matchings of `G` and of `H`.
  refine (Fintype.sum_equiv (G.matchingSumEquiv H).symm _ _ fun AB ↦ ?_).symm
  obtain ⟨A, B⟩ := AB
  have ha := A.property.two_mul_ncard_edgeSet_le_card
  have hb := B.property.two_mul_ncard_edgeSet_le_card
  rw [matchingSumEquiv_symm_apply_coe,
    ncard_edgeSet_subgraphSumEquiv_symm (Set.toFinite _) (Set.toFinite _), Nat.card_sum,
    show Nat.card V + Nat.card W - 2 * (A.val.edgeSet.ncard + B.val.edgeSet.ncard) =
      (Nat.card V - 2 * A.val.edgeSet.ncard) + (Nat.card W - 2 * B.val.edgeSet.ncard) by omega,
    pow_add, pow_add, C_mul]
  ring

end sum

/-! ### Invariance under isomorphism -/

section congr

variable {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Isomorphic graphs have the same number of matchings with `k` edges. -/
theorem matchingCount_congr (f : G ≃g H) (k : ℕ) : G.matchingCount k = H.matchingCount k := by
  have hleft : Function.LeftInverse (Subgraph.map f.symm.toHom) (Subgraph.map f.toHom) :=
    fun M ↦ by simp [← Subgraph.map_comp]
  have hright : Function.RightInverse (Subgraph.map f.symm.toHom) (Subgraph.map f.toHom) :=
    fun N ↦ by simp [← Subgraph.map_comp]
  rw [matchingCount_def, matchingCount_def, ← Set.ncard_image_of_injective _ hleft.injective]
  congr 1
  ext N
  constructor
  · rintro ⟨M, ⟨hM, hk⟩, rfl⟩
    exact ⟨(Subgraph.Iso.isMatching_map f).2 hM,
      by rw [Subgraph.ncard_edgeSet_map _ _ f.injective.injOn, hk]⟩
  · rintro ⟨hN, hk⟩
    refine ⟨N.map f.symm.toHom, ⟨(Subgraph.Iso.isMatching_map f.symm).2 hN, ?_⟩, hright N⟩
    rw [Subgraph.ncard_edgeSet_map _ _ f.symm.injective.injOn, hk]

/-- Isomorphic graphs have the same matching polynomial. -/
theorem matchingPolynomial_congr (f : G ≃g H) : G.matchingPolynomial = H.matchingPolynomial := by
  simp only [matchingPolynomial_def, Nat.card_congr f.toEquiv, matchingCount_congr f]

end congr

/-! ### Induced subgraphs and the derivative -/

/-- The matching polynomial of the induced graph `G.induce s` as a sum over the matchings `M` of `G`
whose vertices lie in `s`. -/
theorem matchingPolynomial_induce [Finite V] (G : SimpleGraph V) (s : Set V) :
    (G.induce s).matchingPolynomial =
      ∑ᶠ (M : {M : G.Subgraph // M.IsMatching}) (_ : M.val.verts ⊆ s),
        C ((-1) ^ M.val.edgeSet.ncard) * X ^ (s.ncard - 2 * M.val.edgeSet.ncard) := by
  -- Matchings of `G.induce s` are the matchings of `G` whose vertices lie in `s`.
  rw [← finsum_subtype_eq_finsum_cond, ← finsum_comp_equiv (G.matchingInduceEquiv s),
    matchingPolynomial_eq_finsum, Nat.card_coe_set_eq]
  exact finsum_congr fun M ↦ by
    rw [matchingInduceEquiv_apply_coe_coe, ncard_edgeSet_subgraphInduceEquiv]

/-- If no edge of `G` joins a subset `t` of `s` to the rest `s \ t`, the graph induced on `s` is
the disjoint union of the graphs induced on `t` and on `s \ t`, and its matching polynomial is the
product of theirs. -/
theorem matchingPolynomial_induce_eq_mul_induce_sdiff [Finite V] (G : SimpleGraph V)
    {s t : Set V} (hts : t ⊆ s) (h : ∀ a ∈ t, ∀ b ∈ s \ t, ¬G.Adj a b) :
    (G.induce s).matchingPolynomial =
      (G.induce t).matchingPolynomial * (G.induce (s \ t)).matchingPolynomial := by
  classical
  rw [← matchingPolynomial_sum]
  refine (matchingPolynomial_congr
    { toEquiv := Equiv.Set.sumDiffSubset hts
      map_rel_iff' := ?_ }).symm
  rintro (a | a) (b | b)
  · simp [Equiv.Set.sumDiffSubset_apply_inl]
  · simpa [Equiv.Set.sumDiffSubset_apply_inl, Equiv.Set.sumDiffSubset_apply_inr] using
      h a a.property b b.property
  · simpa [Equiv.Set.sumDiffSubset_apply_inl, Equiv.Set.sumDiffSubset_apply_inr, adj_comm] using
      h b b.property a a.property
  · simp [Equiv.Set.sumDiffSubset_apply_inr]

/-- Inducing on a set `t` of vertices of the induced graph `G.induce s` gives the graph that `G`
induces on the image of `t` in `V`, so the two have the same matching polynomial. -/
theorem matchingPolynomial_induce_induce (G : SimpleGraph V) (s : Set V) (t : Set s) :
    ((G.induce s).induce t).matchingPolynomial =
      (G.induce (Subtype.val '' t)).matchingPolynomial :=
  matchingPolynomial_congr ((Embedding.induce s).isoInduceImage t)

/-- The derivative of the matching polynomial is the sum of the matching polynomials of the graphs
`G - v` obtained by deleting one vertex: `μ(G)' = Σ_v μ(G - v)`. -/
theorem derivative_matchingPolynomial [Fintype V] (G : SimpleGraph V) :
    derivative G.matchingPolynomial = ∑ v, (G.induce ({v}ᶜ : Set V)).matchingPolynomial := by
  classical
  have := Fintype.ofFinite {M : G.Subgraph // M.IsMatching}
  have hs (v : V) : ({v}ᶜ : Set V).ncard = Nat.card V - 1 := by
    rw [Set.ncard_compl, Set.ncard_singleton]
  simp only [matchingPolynomial_induce, finsum_eq_if, finsum_eq_sum_of_fintype, hs,
    Set.subset_compl_singleton_iff]
  rw [Finset.sum_comm, matchingPolynomial_eq_finsum, finsum_eq_sum_of_fintype, derivative_sum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  -- A matching with `k` edges misses exactly `n - 2k` vertices.
  have hcard : (Finset.univ.filter fun v ↦ v ∉ M.val.verts).card =
      Nat.card V - 2 * M.val.edgeSet.ncard := by
    rw [← M.property.ncard_verts, ← Set.ncard_compl, Set.ncard_eq_toFinset_card']
    congr 1
    ext v
    simp
  rw [derivative_C_mul_X_pow, ← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul, C_mul,
    map_natCast, show Nat.card V - 1 - 2 * M.val.edgeSet.ncard =
      Nat.card V - 2 * M.val.edgeSet.ncard - 1 by omega]
  ring

/-! ### Vertex deletion -/

variable {G : SimpleGraph V} {u v : V}

open Classical in
private theorem sum_matchingPolynomial_summand_of_adj [Finite V]
    [Fintype {M : G.Subgraph // M.IsMatching}] (huv : G.Adj u v) :
    (∑ M : {M : G.Subgraph // M.IsMatching}, if M.val.Adj u v then
      C ((-1 : ℤ) ^ M.val.edgeSet.ncard) * X ^ (Nat.card V - 2 * M.val.edgeSet.ncard) else 0) =
      -(G.induce ({u, v}ᶜ : Set V)).matchingPolynomial := by
  classical
  rw [← finsum_eq_sum_of_fintype]
  simp_rw [← finsum_eq_if]
  rw [← finsum_subtype_eq_finsum_cond,
    ← finsum_comp_equiv (matchingContainingEdgeEquiv huv), matchingPolynomial_induce,
    ← finsum_subtype_eq_finsum_cond, ← finsum_neg_distrib]
  refine finsum_congr fun M ↦ ?_
  have hnot : s(u, v) ∉ M.val.val.edgeSet := by
    intro h
    exact M.property (Subgraph.mem_edgeSet.1 h).fst_mem (by simp)
  have hcard : (M.val.val ⊔ G.subgraphOfAdj huv).edgeSet.ncard =
      M.val.val.edgeSet.ncard + 1 := by
    rw [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj, Set.union_singleton,
      Set.ncard_insert_of_notMem hnot]
  rw [matchingContainingEdgeEquiv_apply_coe_coe, hcard]
  have hexp : Nat.card V - 2 * (M.val.val.edgeSet.ncard + 1) =
      Nat.card V - 2 - 2 * M.val.val.edgeSet.ncard := by omega
  simp [hexp, Set.ncard_compl, Set.ncard_pair huv.ne, pow_succ]

open Classical in
private theorem sum_matchingPolynomial_summand_of_notMem [Finite V] (G : SimpleGraph V) (u : V)
    [Fintype {M : G.Subgraph // M.IsMatching}] :
    (∑ M : {M : G.Subgraph // M.IsMatching}, if u ∉ M.val.verts then
      C ((-1 : ℤ) ^ M.val.edgeSet.ncard) * X ^ (Nat.card V - 2 * M.val.edgeSet.ncard) else 0) =
      X * (G.induce ({u}ᶜ : Set V)).matchingPolynomial := by
  classical
  simp only [matchingPolynomial_induce, finsum_eq_if, finsum_eq_sum_of_fintype,
    Set.subset_compl_singleton_iff, Finset.mul_sum]
  have hs : ({u}ᶜ : Set V).ncard = Nat.card V - 1 := by
    rw [Set.ncard_compl, Set.ncard_singleton]
  rw [hs]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  by_cases hu : u ∉ M.val.verts
  · simp only [hu, not_false_eq_true, ↓reduceIte]
    have hbound : 2 * M.val.edgeSet.ncard < Nat.card V := by
      rw [← M.property.ncard_verts]
      exact Set.ncard_lt_card fun h ↦ hu (h ▸ Set.mem_univ u)
    have hexp : Nat.card V - 2 * M.val.edgeSet.ncard =
        (Nat.card V - 1 - 2 * M.val.edgeSet.ncard) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  · simp [hu]

/-- The vertex-deletion recurrence: matchings either miss `u` or contain its unique incident
matching edge `uw`. The latter contribute the negative matching polynomial with both endpoints
deleted. -/
theorem matchingPolynomial_eq_X_mul_sub_sum [Finite V] (G : SimpleGraph V) (u : V)
    [Fintype (G.neighborSet u)] :
    G.matchingPolynomial = X * (G.induce ({u}ᶜ : Set V)).matchingPolynomial -
      ∑ w : G.neighborSet u, (G.induce ({u, w.val}ᶜ : Set V)).matchingPolynomial := by
  classical
  have := Fintype.ofFinite {M : G.Subgraph // M.IsMatching}
  rw [matchingPolynomial_eq_finsum, finsum_eq_sum_of_fintype]
  rw [Finset.sum_congr rfl fun M _ ↦ M.property.eq_ite_add_sum u _]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  rw [sum_matchingPolynomial_summand_of_notMem G u]
  have hedge (w : G.neighborSet u) := sum_matchingPolynomial_summand_of_adj w.property
  simp_rw [hedge]
  rw [Finset.sum_neg_distrib, sub_eq_add_neg]

/-! ### Edge deletion -/

/-- The edge-deletion recurrence for the matching polynomial: deleting an edge adds the matching
polynomial of the graph with both endpoints removed. -/
theorem matchingPolynomial_eq_deleteEdges_sub [Finite V] (G : SimpleGraph V)
    {u v : V} (huv : G.Adj u v) :
    G.matchingPolynomial = (G.deleteEdges {s(u, v)}).matchingPolynomial -
      (G.induce ({u, v}ᶜ : Set V)).matchingPolynomial := by
  classical
  let := Fintype.ofFinite V
  let D := G.deleteEdges {s(u, v)}
  have hind (s : Set V) (hs : u ∉ s) : D.induce s = G.induce s := by
    ext a b
    simp only [D, induce_adj, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    have ha : (a : V) ≠ u := fun h ↦ hs (h ▸ a.property)
    have hb : (b : V) ≠ u := fun h ↦ hs (h ▸ b.property)
    tauto
  have hrec (H : SimpleGraph V) :
      H.matchingPolynomial = X * (H.induce ({u}ᶜ : Set V)).matchingPolynomial -
        ∑ w : V, if H.Adj u w then (H.induce ({u, w}ᶜ : Set V)).matchingPolynomial else 0 := by
    have h := H.matchingPolynomial_eq_X_mul_sub_sum u
    rw [← finsum_eq_sum_of_fintype] at h
    rw [finsum_set_coe_eq_finsum_mem (f := fun w : V ↦
      (H.induce ({u, w}ᶜ : Set V)).matchingPolynomial) (H.neighborSet u)] at h
    simp only [finsum_eq_if, finsum_eq_sum_of_fintype, mem_neighborSet] at h
    exact h
  have hD := hrec D
  rw [hind _ (by simp)] at hD
  have hindPair (w : V) := hind ({u, w}ᶜ : Set V) (by simp)
  simp_rw [hindPair] at hD
  have hsplit (w : V) :
      (if G.Adj u w then (G.induce ({u, w}ᶜ : Set V)).matchingPolynomial else 0) =
        (if D.Adj u w then (G.induce ({u, w}ᶜ : Set V)).matchingPolynomial else 0) +
          (if w = v then (G.induce ({u, w}ᶜ : Set V)).matchingPolynomial else 0) := by
    by_cases hw : w = v
    · subst w
      simp [D, deleteEdges_adj, huv]
    · simp [D, deleteEdges_adj, hw, huv.ne]
  have hG := hrec G
  simp_rw [hsplit] at hG
  rw [Finset.sum_add_distrib] at hG
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hG
  linear_combination hG - hD

/-! ### Small graphs -/

/-- The matching polynomial of the empty vertex type is `1`. -/
@[simp]
theorem matchingPolynomial_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.matchingPolynomial = 1 :=
  eq_one_of_monic_natDegree_zero G.monic_matchingPolynomial (by simp)

/-- The graph without edges on `n` vertices has matching polynomial `x^n`. -/
@[simp]
theorem matchingPolynomial_bot [Finite V] :
    (⊥ : SimpleGraph V).matchingPolynomial = X ^ Nat.card V := by
  rw [matchingPolynomial_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [matchingCount_bot, hk]
  · simp


/-! ### Finite disjoint unions -/

/-- The matching polynomial is multiplicative on disjoint unions of finitely many graphs: the
disjoint union of graphs `G i` on the fibres of a sigma type, the supremum of their images under
`Function.Embedding.sigmaMk`, has matching polynomial `∏ i, μ(G i)`. -/
theorem matchingPolynomial_iSup_map_sigmaMk {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Finite (W i)] (G : ∀ i, SimpleGraph (W i)) :
    (⨆ i, (G i).map (Function.Embedding.sigmaMk i)).matchingPolynomial =
      ∏ i, (G i).matchingPolynomial := by
  classical
  set H := ⨆ i, (G i).map (Function.Embedding.sigmaMk i)
  -- The fibre over `i`, a copy of `G i`, splits off the graph induced on the fibres over `s`.
  have key (s : Finset ι) :
      (H.induce (Sigma.fst ⁻¹' s)).matchingPolynomial = ∏ i ∈ s, (G i).matchingPolynomial := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      let f : G i ↪g H := ⟨Function.Embedding.sigmaMk i, by
        simp only [H, Function.Embedding.sigmaMk_apply, iSup_map_sigmaMk_adj, implies_true]⟩
      have hf : Set.range f = Sigma.fst ⁻¹' {i} := by
        ext p
        simp only [f, RelEmbedding.coe_mk, ← Set.range_sigmaMk, Set.mem_range,
          Function.Embedding.sigmaMk_apply]
      have hsdiff : Sigma.fst ⁻¹' ↑(insert i s) \ Sigma.fst ⁻¹' {i} =
          (Sigma.fst ⁻¹' ↑s : Set (Σ i, W i)) := by
        ext p
        simp only [Set.mem_sdiff, Set.mem_preimage, Finset.coe_insert, Set.mem_insert_iff,
          Finset.mem_coe, Set.mem_singleton_iff]
        grind
      rw [Finset.prod_insert hi, H.matchingPolynomial_induce_eq_mul_induce_sdiff
        (t := Sigma.fst ⁻¹' {i}) (Set.preimage_mono (by simp))
        (fun p hp q hq ↦ not_adj_iSup_map_sigmaMk_of_fst_ne G (by grind)), hsdiff, ih, ← hf,
        ← matchingPolynomial_congr f.isoInduceRange]
  have h := key Finset.univ
  rwa [Finset.coe_univ, Set.preimage_univ, matchingPolynomial_congr (induceUnivIso H)] at h

end SimpleGraph

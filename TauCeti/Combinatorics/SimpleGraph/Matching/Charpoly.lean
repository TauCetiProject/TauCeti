/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Signed
public import TauCeti.Combinatorics.SimpleGraph.Matching.Polynomial

import Mathlib.GroupTheory.Perm.Cycle.Type
import TauCeti.Combinatorics.SimpleGraph.Matching.Basic

/-!
# The matching polynomial and characteristic polynomials of signings

A signing `s : G.edgeSet → ℤˣ` of a finite simple graph `G` has the signed adjacency matrix
`G.signedAdjMatrix s`. Godsil and Gutman's theorem says that the characteristic polynomials of the
`2^|E|` signed adjacency matrices sum to `2^|E|` times the matching polynomial `μ(G)`: the
expected characteristic polynomial of a uniformly random signing is `μ(G)`. This is the identity
through which Marcus, Spielman and Srivastava compare the eigenvalues of a good signing, and hence
of a 2-lift, with the roots of the matching polynomial.

## Main results

* `SimpleGraph.sum_charpoly_signedAdjMatrix`: `Σ_s det(x I - A_s) = 2^|E| μ(G)`.
* `SimpleGraph.IsAcyclic.charpoly_signedAdjMatrix`: every signing of a forest has the same
  characteristic polynomial as its unsigned adjacency matrix.
* `SimpleGraph.charpoly_adjMatrix_ne_matchingPolynomial`: for a graph with a cycle, the
  characteristic polynomial of the adjacency matrix is not the matching polynomial.

## Implementation notes

Expanding `det(x I - A_s)` over permutations `σ` of the vertices, the term of `σ` is
`sign σ` times the product of `x` over the fixed points of `σ` and of `-A_s(σ i, i)` over the
points `i` it moves. For each `σ` the sum over the signings `s` of the product of the signs
`A_s(σ i, i)` is computed:

* it vanishes if some moved point `i` is not adjacent to `σ i`, since then every product vanishes;
* it vanishes if every moved point is adjacent to its image but some `i` has `σ (σ i) ≠ i`:
  reversing the sign of the edge `{σ i, i}`, which occurs once among the edges `{σ j, j}`, negates
  every product;
* otherwise `σ` swaps the two ends of the edges of a matching, each edge occurs twice, every
  product is `1`, and the sum is `2^|E|`.

The surviving permutations correspond to the matchings of `G`. A permutation swapping the ends of
the `k` edges of a matching has sign `(-1)^k` and contributes `(-1)^k x^(n - 2k)`, the term of the
matching in `SimpleGraph.matchingPolynomial_eq_finsum`.

For the unsigned adjacency matrix `A`, `det(x I - A) - μ(G)` is the sum of the terms
`sign σ (-1)^m x^(n - m)` of the permutations `σ` that move `m` points, each to a neighbour, without
swapping the ends of the edges of a matching. A graph with a cycle has such a permutation, which
rotates the cycle. Among them, one moving the fewest points, `k` say, is a single cycle of length
`k`, since its cycle through a point not swapped with its image is again one of them. A cycle of
length `k` has sign `-(-1)^k`, so the coefficient of `x^(n - k)` in the difference is minus the
number of these cycles, which is not zero. Here `k` is the length of a shortest cycle of `G`, but
the argument minimises over permutations and never needs the girth.

## References

* C. D. Godsil, I. Gutman, *On the matching polynomial of a graph*, in *Algebraic methods in graph
  theory*, Colloq. Math. Soc. János Bolyai 25 (1981), 241–249.
* A. W. Marcus, D. A. Spielman, N. Srivastava, *Interlacing families I: bipartite Ramanujan
  graphs of all degrees*, Ann. of Math. 182 (2015), Theorem 3.6 and Appendix A.
* C. D. Godsil, *Algebraic matching theory*, Electron. J. Combin. 2 (1995), #R8, §1.
* D. A. Spielman, *Spectral and Algebraic Graph Theory*, Lemma 26.3.1 and Theorem 26.3.2.
-/

public section

open Equiv Equiv.Perm Finset Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Permutations along matchings -/

/-- A permutation runs along a matching of `G` when it swaps every point it moves with an adjacent
point. -/
private def IsMatchingPerm (G : SimpleGraph V) (σ : Perm V) : Prop :=
  ∀ i, σ i ≠ i → G.Adj (σ i) i ∧ σ (σ i) = i

private theorem IsMatchingPerm.apply_apply {σ : Perm V} (hσ : IsMatchingPerm G σ) (i : V) :
    σ (σ i) = i := by
  by_cases h : σ i = i
  · rw [h, h]
  · exact (hσ i h).2

/-- The subgraph of `G` whose vertices are the points moved by `σ` and whose edges are the edges
`{i, j}` of `G` with `σ i = j` and `σ j = i`. -/
private def matchingOfPerm (G : SimpleGraph V) (σ : Perm V) : G.Subgraph where
  verts := {i | σ i ≠ i}
  Adj i j := G.Adj i j ∧ σ i = j ∧ σ j = i
  adj_sub h := h.1
  edge_vert {_ _} h := by
    rw [Set.mem_ofPred_eq, h.2.1]
    exact h.1.ne'
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩

private theorem mem_verts_matchingOfPerm {σ : Perm V} {i : V} :
    i ∈ (matchingOfPerm G σ).verts ↔ σ i ≠ i :=
  Iff.rfl

private theorem matchingOfPerm_adj {σ : Perm V} {i j : V} :
    (matchingOfPerm G σ).Adj i j ↔ G.Adj i j ∧ σ i = j ∧ σ j = i :=
  Iff.rfl

private theorem isMatching_matchingOfPerm {σ : Perm V} (hσ : IsMatchingPerm G σ) :
    (matchingOfPerm G σ).IsMatching := fun i hi ↦ by
  rw [mem_verts_matchingOfPerm] at hi
  exact ⟨σ i, matchingOfPerm_adj.2 ⟨(hσ i hi).1.symm, rfl, (hσ i hi).2⟩,
    fun _ hj ↦ (matchingOfPerm_adj.1 hj).2.1.symm⟩

/-- A permutation running along a matching is determined by the matching. -/
private theorem IsMatchingPerm.eq_of_matchingOfPerm_eq {σ τ : Perm V} (hσ : IsMatchingPerm G σ)
    (h : matchingOfPerm G σ = matchingOfPerm G τ) : σ = τ := by
  ext i
  by_cases hi : σ i = i
  · have hτi : i ∉ (matchingOfPerm G τ).verts := by
      rwa [← h, mem_verts_matchingOfPerm, not_not]
    rw [mem_verts_matchingOfPerm, not_not] at hτi
    rw [hi, hτi]
  · have hadj : (matchingOfPerm G σ).Adj i (σ i) :=
      matchingOfPerm_adj.2 ⟨(hσ i hi).1.symm, rfl, (hσ i hi).2⟩
    rw [h, matchingOfPerm_adj] at hadj
    exact hadj.2.1.symm

/-- Every matching comes from the permutation swapping the ends of each of its edges. -/
private theorem exists_matchingOfPerm_eq {M : G.Subgraph} (hM : M.IsMatching) :
    ∃ σ, IsMatchingPerm G σ ∧ matchingOfPerm G σ = M := by
  classical
  let f : V → V := fun v ↦ if h : v ∈ M.verts then (hM h).choose else v
  have hf (v : V) (h : v ∈ M.verts) : M.Adj v (f v) := by
    simp only [f, dite_eq_left h]
    exact (hM h).choose_spec.1
  have hf_eq {v w : V} (h : M.Adj v w) : f v = w :=
    (hM (M.edge_vert h)).unique (hf v (M.edge_vert h)) h
  have hf_of_not {v : V} (h : v ∉ M.verts) : f v = v := by
    simp only [f, dite_eq_right h]
  have hinv : Function.Involutive f := fun v ↦ by
    by_cases h : v ∈ M.verts
    · exact hf_eq (hf v h).symm
    · rw [hf_of_not h, hf_of_not h]
  have hmem {v : V} (h : f v ≠ v) : v ∈ M.verts := by_contra fun h' ↦ h (hf_of_not h')
  refine ⟨hinv.toPerm f, fun i hi ↦ ?_, ?_⟩
  · rw [Function.Involutive.coe_toPerm] at hi ⊢
    exact ⟨(M.adj_sub (hf i (hmem hi))).symm, hinv i⟩
  · refine Subgraph.ext (Set.ext fun i ↦ ?_) (funext₂ fun i j ↦ propext ?_)
    · rw [mem_verts_matchingOfPerm, Function.Involutive.coe_toPerm]
      exact ⟨hmem, fun h h' ↦ (hf i h).ne h'.symm⟩
    · rw [matchingOfPerm_adj, Function.Involutive.coe_toPerm]
      refine ⟨fun ⟨hij, hfi, _⟩ ↦ ?_, fun h ↦ ⟨M.adj_sub h, hf_eq h, hf_eq h.symm⟩⟩
      rw [← hfi]
      exact hf i (hmem (hfi.trans_ne hij.ne'))

variable [Fintype V] [DecidableEq V]

/-- A permutation running along a matching moves twice as many points as the matching has edges. -/
private theorem card_supportFinset_of_isMatchingPerm {σ : Perm V} (hσ : IsMatchingPerm G σ) :
    #σ.supportFinset = 2 * (matchingOfPerm G σ).edgeSet.ncard := by
  rw [← (isMatching_matchingOfPerm hσ).ncard_verts, ← Set.ncard_coe_finset]
  congr 1
  ext i
  simp [mem_verts_matchingOfPerm]

/-- The term of a permutation `σ` in the expansion of a determinant, once every factor at a point
moved by `σ` is `-1`, is `sign σ (-1)^m x^(n - m)`, where `σ` moves `m` points. -/
private theorem sign_smul_prod_ite (σ : Perm V) :
    sign σ • ∏ i, (if σ i = i then (X : ℤ[X]) else -1) =
      C ((sign σ : ℤ) * (-1) ^ #σ.supportFinset) * X ^ (Fintype.card V - #σ.supportFinset) := by
  have hsupp : ({i | ¬σ i = i} : Finset V) = σ.supportFinset := by
    ext i
    simp
  have hfix : #({i | σ i = i} : Finset V) = Fintype.card V - #σ.supportFinset := by
    have := card_filter_add_card_filter_not (s := univ) fun i ↦ σ i = i
    rw [card_univ, hsupp] at this
    omega
  rw [prod_ite, prod_const, prod_const, hfix, hsupp]
  simp [Units.smul_def, smul_eq_C_mul]
  ring

/-- The term of a permutation running along a matching with `k` edges in the expansion of the
determinant is `(-1)^k x^(n - 2k)`. -/
private theorem sign_smul_prod_of_isMatchingPerm {σ : Perm V} (hσ : IsMatchingPerm G σ) :
    sign σ • ∏ i, (if σ i = i then (X : ℤ[X]) else -1) =
      C ((-1) ^ (matchingOfPerm G σ).edgeSet.ncard) *
        X ^ (Fintype.card V - 2 * (matchingOfPerm G σ).edgeSet.ncard) := by
  set k := (matchingOfPerm G σ).edgeSet.ncard
  have hk : #σ.supportFinset = 2 * k := card_supportFinset_of_isMatchingPerm hσ
  have hle : 2 * k ≤ Fintype.card V := hk ▸ σ.supportFinset.card_le_univ
  have hsq : σ ^ 2 = 1 := by
    ext i
    rw [sq, Perm.mul_apply, hσ.apply_apply, Perm.one_apply]
  have hsign : sign σ = (-1) ^ k := by
    rw [sign_of_pow_two_eq_one hsq, Perm.card_fixedPoints, Perm.sum_cycleType, hk]
    congr 1
    omega
  rw [sign_smul_prod_ite, hk, hsign]
  simp [pow_mul]

variable (G) in
/-- The matching polynomial as a sum over the permutations running along matchings. -/
private theorem matchingPolynomial_eq_sum_isMatchingPerm [DecidablePred (IsMatchingPerm G)] :
    G.matchingPolynomial = ∑ σ with IsMatchingPerm G σ,
      sign σ • ∏ i, (if σ i = i then (X : ℤ[X]) else -1) := by
  have := Fintype.ofFinite {M : G.Subgraph // M.IsMatching}
  rw [matchingPolynomial_eq_finsum, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  symm
  refine sum_bij (fun σ hσ ↦ ⟨matchingOfPerm G σ, isMatching_matchingOfPerm (mem_filter.1 hσ).2⟩)
    (fun _ _ ↦ mem_univ _) ?_ ?_ fun σ hσ ↦ sign_smul_prod_of_isMatchingPerm (mem_filter.1 hσ).2
  · intro σ hσ τ _ h
    exact (mem_filter.1 hσ).2.eq_of_matchingOfPerm_eq (congrArg Subtype.val h)
  · rintro ⟨M, hM⟩ -
    obtain ⟨σ, hσ, rfl⟩ := exists_matchingOfPerm_eq hM
    exact ⟨σ, mem_filter.2 ⟨mem_univ _, hσ⟩, rfl⟩

/-! ### Sums of products of signs -/

variable [DecidableRel G.Adj]

/-- The term of `σ` in the expansion of `det(x I - A_s)`, split into the factor that does not
depend on the signing and the product of the signs `A_s(σ i, i)` over the moved points. -/
private theorem prod_charmatrix_signedAdjMatrix (s : G.edgeSet → ℤˣ) (σ : Perm V) :
    ∏ i, charmatrix (G.signedAdjMatrix s) (σ i) i =
      (∏ i, if σ i = i then (X : ℤ[X]) else -1) *
        C (∏ i, if σ i = i then 1 else G.signedAdjMatrix s (σ i) i) := by
  rw [map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rw [h]
    simp
  · simp [charmatrix_apply_ne _ _ _ h]

/-- For a permutation running along a matching, every product of signs is `1`: the edge
`{σ i, i}` occurs for both of its ends. -/
private theorem prod_signedAdjMatrix_of_isMatchingPerm {σ : Perm V} (hσ : IsMatchingPerm G σ)
    (s : G.edgeSet → ℤˣ) :
    ∏ i, (if σ i = i then 1 else G.signedAdjMatrix s (σ i) i) = 1 := by
  refine prod_ninvolution σ (fun i ↦ ?_) (fun i hi h ↦ hi (ite_eq_left h)) (fun _ ↦ mem_univ _)
    hσ.apply_apply
  by_cases h : σ i = i
  · simp [h]
  · have h' : σ (σ i) ≠ σ i := fun h'' ↦ h (σ.injective h'')
    rw [ite_eq_right h, ite_eq_right h', hσ.apply_apply, (isSymm_signedAdjMatrix s).apply,
      signedAdjMatrix_apply_of_adj s (hσ i h).1.symm]
    exact Int.units_coe_mul_self _

/-- If every point moved by `σ` is adjacent to its image but `σ (σ i) ≠ i`, the products of signs
sum to zero over the signings: reversing the sign of the edge `{σ i, i}` negates each of them. -/
private theorem sum_prod_signedAdjMatrix_of_apply_apply_ne {σ : Perm V}
    (hadj : ∀ j, σ j ≠ j → G.Adj (σ j) j) {i : V} (hi : σ i ≠ i) (hσ : σ (σ i) ≠ i) :
    ∑ s : G.edgeSet → ℤˣ, ∏ j, (if σ j = j then 1 else G.signedAdjMatrix s (σ j) j) = 0 := by
  set e : G.edgeSet := ⟨s(σ i, i), G.mem_edgeSet.2 (hadj i hi)⟩
  set t : G.edgeSet → ℤˣ := Pi.mulSingle e (-1)
  -- The signing `t` reverses the sign of `e` only, and `e` is the edge `{σ j, j}` only for `j = i`.
  have ht : ∏ j, (if σ j = j then 1 else G.signedAdjMatrix t (σ j) j) = -1 := by
    rw [prod_eq_single i]
    · simp [ite_eq_right hi, signedAdjMatrix_apply_of_adj t (hadj i hi), t, e]
    · intro j _ hj
      split_ifs with h
      · rfl
      · rw [signedAdjMatrix_apply_of_adj t (hadj j h)]
        simp only [t]
        rw [Pi.mulSingle_eq_of_ne, Units.val_one]
        intro he
        rw [Subtype.mk.injEq, Sym2.eq_iff] at he
        rcases he with ⟨_, rfl⟩ | ⟨h₁, rfl⟩
        · exact hj rfl
        · exact hσ h₁
    · simp
  have hmul (s : G.edgeSet → ℤˣ) :
      ∏ j, (if σ j = j then 1 else G.signedAdjMatrix (t * s) (σ j) j) =
        -∏ j, (if σ j = j then 1 else G.signedAdjMatrix s (σ j) j) := by
    rw [← neg_one_mul, ← ht, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ ↦ ?_
    split_ifs
    · rfl
    · rw [signedAdjMatrix_mul, hadamard_apply]
  have hsum := Equiv.sum_comp (Equiv.mulLeft t) fun s ↦
    ∏ j, (if σ j = j then 1 else G.signedAdjMatrix s (σ j) j)
  simp only [Equiv.coe_mulLeft, hmul, sum_neg_distrib] at hsum
  omega

/-- The products of signs sum to `2^|E|` over the signings for a permutation running along a
matching, and to `0` for every other permutation. -/
private theorem sum_prod_signedAdjMatrix (σ : Perm V) [Decidable (IsMatchingPerm G σ)] :
    ∑ s : G.edgeSet → ℤˣ, ∏ i, (if σ i = i then 1 else G.signedAdjMatrix s (σ i) i) =
      if IsMatchingPerm G σ then 2 ^ Fintype.card G.edgeSet else 0 := by
  split_ifs with hσ
  · simp [prod_signedAdjMatrix_of_isMatchingPerm hσ]
  · by_cases hadj : ∀ j, σ j ≠ j → G.Adj (σ j) j
    · obtain ⟨i, hi, hne⟩ : ∃ i, σ i ≠ i ∧ σ (σ i) ≠ i := by
        by_contra! h
        exact hσ fun j hj ↦ ⟨hadj j hj, h j hj⟩
      exact sum_prod_signedAdjMatrix_of_apply_apply_ne hadj hi hne
    · -- Some moved point is not adjacent to its image, so every product vanishes.
      obtain ⟨i, hi, hni⟩ : ∃ i, σ i ≠ i ∧ ¬G.Adj (σ i) i := by
        by_contra! h
        exact hadj h
      refine sum_eq_zero fun s _ ↦ prod_eq_zero (mem_univ i) ?_
      rw [ite_eq_right hi, signedAdjMatrix_apply_of_not_adj s hni]

/-! ### The Godsil–Gutman theorem -/

/-- Every signing of a finite forest has the same characteristic polynomial as the unsigned
adjacency matrix. -/
theorem IsAcyclic.charpoly_signedAdjMatrix (hG : G.IsAcyclic) (s : G.edgeSet → ℤˣ) :
    (G.signedAdjMatrix s).charpoly = (G.adjMatrix ℤ).charpoly := by
  classical
  rw [← signedAdjMatrix_one (G := G), charpoly, charpoly, det_apply, det_apply]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [prod_charmatrix_signedAdjMatrix, prod_charmatrix_signedAdjMatrix]
  by_cases hadj : ∀ i, σ i ≠ i → G.Adj (σ i) i
  · have hinv := hG.involutive_of_forall_adj σ fun i hi ↦ (hadj i hi).symm
    have hσ : IsMatchingPerm G σ := fun i hi ↦ ⟨hadj i hi, hinv i⟩
    rw [prod_signedAdjMatrix_of_isMatchingPerm hσ,
      prod_signedAdjMatrix_of_isMatchingPerm hσ]
  · push Not at hadj
    obtain ⟨i, hi, hni⟩ := hadj
    have hz (t : G.edgeSet → ℤˣ) :
        ∏ j, (if σ j = j then 1 else G.signedAdjMatrix t (σ j) j) = 0 := by
      refine prod_eq_zero (mem_univ i) ?_
      rw [ite_eq_right hi, signedAdjMatrix_apply_of_not_adj t hni]
    rw [hz, hz]

variable (G) in
/-- **Godsil–Gutman.** The characteristic polynomials of the `2^|E|` signed adjacency matrices of
`G` sum to `2^|E|` times the matching polynomial; that is, the expected characteristic polynomial
of a uniformly random signing is `μ(G)`. -/
theorem sum_charpoly_signedAdjMatrix :
    ∑ s : G.edgeSet → ℤˣ, (G.signedAdjMatrix s).charpoly =
      C ((2 : ℤ) ^ Fintype.card G.edgeSet) * G.matchingPolynomial := by
  classical
  -- Expand each determinant over permutations and sum over the signings first.
  simp_rw [charpoly, det_apply, prod_charmatrix_signedAdjMatrix]
  rw [sum_comm]
  simp_rw [← smul_sum, ← mul_sum, ← map_sum, sum_prod_signedAdjMatrix,
    matchingPolynomial_eq_sum_isMatchingPerm G, mul_sum, sum_filter]
  refine sum_congr rfl fun σ _ ↦ ?_
  split_ifs
  · rw [mul_comm, mul_smul_comm]
  · rw [map_zero, mul_zero, smul_zero]

/-! ### Graphs with a cycle -/

variable (G) in
/-- The characteristic polynomial of the adjacency matrix as a sum over the permutations that
send every moved point to a neighbour. -/
private theorem charpoly_adjMatrix_eq_sum
    [DecidablePred fun σ : Perm V ↦ ∀ i, σ i ≠ i → G.Adj (σ i) i] :
    (G.adjMatrix ℤ).charpoly = ∑ σ with ∀ i, σ i ≠ i → G.Adj (σ i) i,
      sign σ • ∏ i, (if σ i = i then (X : ℤ[X]) else -1) := by
  rw [← signedAdjMatrix_one (G := G), charpoly, det_apply, sum_filter]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [prod_charmatrix_signedAdjMatrix]
  split_ifs with hadj
  · have hprod : ∏ i, (if σ i = i then 1 else G.signedAdjMatrix 1 (σ i) i) = 1 :=
      prod_eq_one fun i _ ↦ by
        split_ifs with h
        · rfl
        · simp [signedAdjMatrix_apply_of_adj 1 (hadj i h)]
    rw [hprod, map_one, mul_one]
  · push Not at hadj
    obtain ⟨i, hi, hni⟩ := hadj
    have hprod : ∏ i, (if σ i = i then 1 else G.signedAdjMatrix 1 (σ i) i) = 0 :=
      prod_eq_zero (mem_univ i) (by rw [ite_eq_right hi, signedAdjMatrix_apply_of_not_adj 1 hni])
    rw [hprod, map_zero, mul_zero, smul_zero]

omit [DecidableRel G.Adj] in
/-- If `σ` sends every moved point to a neighbour without running along a matching, and no such
permutation moves fewer points, then `σ` is a cycle: the cycle of `σ` through a point `i` with
`σ (σ i) ≠ i` is again such a permutation, and it moves no point that `σ` fixes. -/
private theorem isCycle_of_forall_card_supportFinset_le {σ : Perm V}
    (hadj : ∀ i, σ i ≠ i → G.Adj (σ i) i) (hσ : ¬IsMatchingPerm G σ)
    (hmin : ∀ τ : Perm V, (∀ i, τ i ≠ i → G.Adj (τ i) i) → ¬IsMatchingPerm G τ →
      #σ.supportFinset ≤ #τ.supportFinset) : σ.IsCycle := by
  obtain ⟨i, hi, hne⟩ : ∃ i, σ i ≠ i ∧ σ (σ i) ≠ i := by
    by_contra! h
    exact hσ fun j hj ↦ ⟨hadj j hj, h j hj⟩
  -- The cycle of `σ` through `i` agrees with `σ` at every point it moves.
  have hmoved (j : V) (hj : σ.cycleOf i j ≠ j) : σ.cycleOf i j = σ j := by
    by_cases hij : σ.SameCycle i j
    · exact hij.cycleOf_apply
    · exact absurd (cycleOf_apply_of_not_sameCycle hij) hj
  have hc_adj (j : V) (hj : σ.cycleOf i j ≠ j) : G.Adj (σ.cycleOf i j) j := by
    rw [hmoved j hj]
    exact hadj j (hmoved j hj ▸ hj)
  have hc : ¬IsMatchingPerm G (σ.cycleOf i) := fun h ↦ hne <| by
    simpa only [cycleOf_apply_self, cycleOf_apply_apply_self] using h.apply_apply i
  have hsupp : (σ.cycleOf i).supportFinset = σ.supportFinset :=
    eq_of_subset_of_card_le (supportFinset_cycleOf_le σ i) (hmin _ hc_adj hc)
  have hcσ : σ.cycleOf i = σ := by
    ext j
    by_cases hj : σ.cycleOf i j = j
    · -- A point fixed by the cycle is fixed by `σ`, since both move the same points.
      simpa [hj, eq_comm] using congrArg (j ∈ ·) hsupp
    · exact hmoved j hj
  exact hcσ ▸ isCycle_cycleOf σ hi

/-- The characteristic polynomial of the adjacency matrix of a finite graph with a cycle is not its
matching polynomial. -/
theorem charpoly_adjMatrix_ne_matchingPolynomial (hG : ¬G.IsAcyclic) :
    (G.adjMatrix ℤ).charpoly ≠ G.matchingPolynomial := by
  classical
  -- `S` is the set of permutations sending every moved point to a neighbour without running along
  -- a matching; the difference of the two polynomials is the sum of their terms.
  set S : Finset (Perm V) := {σ | (∀ i, σ i ≠ i → G.Adj (σ i) i) ∧ ¬IsMatchingPerm G σ}
  have hdiff : (G.adjMatrix ℤ).charpoly - G.matchingPolynomial =
      ∑ σ ∈ S, sign σ • ∏ i, (if σ i = i then (X : ℤ[X]) else -1) := by
    rw [charpoly_adjMatrix_eq_sum, matchingPolynomial_eq_sum_isMatchingPerm, sub_eq_iff_eq_add',
      ← sum_filter_add_sum_filter_not _ (IsMatchingPerm G), filter_filter, filter_filter]
    congr 2
    exact filter_congr fun σ _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨fun i hi ↦ (h i hi).1, h⟩⟩
  -- A graph with a cycle has a permutation in `S`; let `τ ∈ S` move the fewest points.
  obtain ⟨σ₀, hσ₀⟩ : S.Nonempty := by
    rw [isAcyclic_iff_forall_involutive] at hG
    push Not at hG
    obtain ⟨σ, hadj, hinv⟩ := hG
    exact ⟨σ, mem_filter.2 ⟨mem_univ _, fun i hi ↦ (hadj i hi).symm, fun h ↦ hinv h.apply_apply⟩⟩
  obtain ⟨τ, hτ, hmin⟩ := S.exists_min_image (fun σ ↦ #σ.supportFinset) ⟨σ₀, hσ₀⟩
  -- With `k = #τ.supportFinset`, every permutation in `S` moving `k` points is a cycle, with term
  -- `-x^(n - k)`; the others move more points and contribute nothing to the coefficient of
  -- `x^(n - k)`.
  have hcoeff : (∑ σ ∈ S, sign σ • ∏ i, (if σ i = i then (X : ℤ[X]) else -1)).coeff
      (Fintype.card V - #τ.supportFinset) = -#{σ ∈ S | #σ.supportFinset = #τ.supportFinset} := by
    simp_rw [finsetSum_coeff, sign_smul_prod_ite, coeff_C_mul_X_pow, card_filter, Nat.cast_sum,
      ← sum_neg_distrib]
    refine sum_congr rfl fun σ hσ ↦ ?_
    have hle : #τ.supportFinset ≤ #σ.supportFinset := hmin σ hσ
    have hn : #σ.supportFinset ≤ Fintype.card V := card_le_univ _
    by_cases h : #σ.supportFinset = #τ.supportFinset
    · have hcyc := isCycle_of_forall_card_supportFinset_le (mem_filter.1 hσ).2.1
        (mem_filter.1 hσ).2.2 fun ρ h₁ h₂ ↦ h ▸ hmin ρ (mem_filter.2 ⟨mem_univ _, h₁, h₂⟩)
      rw [ite_eq_left (by omega), ite_eq_left h, hcyc.sign]
      push_cast
      rw [neg_mul, ← mul_pow]
      simp
    · rw [ite_eq_right (by omega), ite_eq_right h]
      simp
  intro heq
  have h0 := congrArg (fun p : ℤ[X] ↦ p.coeff (Fintype.card V - #τ.supportFinset)) hdiff
  simp only [heq, sub_self, coeff_zero, hcoeff, zero_eq_neg, Nat.cast_eq_zero] at h0
  rw [card_eq_zero, filter_eq_empty_iff] at h0
  exact h0 hτ rfl

end SimpleGraph

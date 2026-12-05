/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Combinatorics.SimpleGraph.RootRepresentation

/-!
# The spectrum of a line graph

For a finite simple graph `G` with unsigned vertex-edge incidence matrix `U`, the product `UᵀU`
is `2I + A(L(G))`, where `L(G)` is the line graph: two distinct edges share either one endpoint
or none. As a Gram matrix, `UᵀU` is positive semidefinite, so every adjacency eigenvalue of a line
graph is at least `-2`. For a `k`-regular graph `G` on `n` vertices, `UUᵀ = Q = kI + A`, and the
nonzero eigenvalues of `UᵀU` and `UUᵀ` agree; hence `L(G)` is `(2k - 2)`-regular and, for `k ≥ 2`,
its spectrum consists of the values `θ + k - 2` for the eigenvalues `θ` of `G` together with `-2`
of multiplicity `kn/2 - n`.

## Main results

* `SimpleGraph.transpose_mul_unsignedIncMatrix`: `UᵀU = 2I + A(L(G))` over every
  non-associative semiring.
* `SimpleGraph.neg_two_le_adjEigenvalues_lineGraph`: every adjacency eigenvalue of a line graph
  is at least `-2`.
* `SimpleGraph.IsRegularOfDegree.lineGraph`: the line graph of a `k`-regular graph is
  `(2k - 2)`-regular.
* `SimpleGraph.adjSpectrum_lineGraph_of_isRegular`: the adjacency spectrum of the line graph of
  a `k`-regular graph with `k ≥ 2`.

The proofs are adapted from `ASGT/GraphSpectra/Families.lean` (`transpose_mul_unsignedIncMatrix`,
`neg_two_le_adjEigenvalue_lineGraph`, `IsRegularOfDegree.lineGraph` and
`adjSpectrum_lineGraph_of_isRegular`) of the project `lean-ASGT`
(https://github.com/bjbraams/lean-ASGT).

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.4.5,
  pp. 9–10, and Corollary 1.4.2, p. 10.
* R. B. Bapat, *Graphs and Matrices*, 2nd ed., Springer Universitext (2014), introduction to
  Chapter 7, p. 87.
* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press (1993), Theorem 3.8,
  p. 19.
-/

public section

open Finset Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  [DecidableRel G.lineGraph.Adj]

/-- **`UᵀU = 2I + A(L(G))`.** For the unsigned incidence matrix `U`, the diagonal entries of
`UᵀU` count the two endpoints of an edge, and an off-diagonal entry is `1` exactly when the two
edges share an endpoint, that is, when they are adjacent in the line graph. -/
theorem transpose_mul_unsignedIncMatrix (R : Type*) [NonAssocSemiring R] :
    (G.unsignedIncMatrix R)ᵀ * G.unsignedIncMatrix R =
      (2 : R) • (1 : Matrix G.edgeSet G.edgeSet R) + G.lineGraph.adjMatrix R := by
  ext e f
  by_cases hef : e = f
  · -- The diagonal entries of `UᵀU` are those of `(incMatrix)ᵀ * incMatrix`, which are `2`.
    subst hef
    have h := G.incMatrix_transpose_mul_diag (R := R) (e := (e : Sym2 V))
    simp only [e.prop, ↓reduceIte, Matrix.mul_apply, transpose_apply,
      unsignedIncMatrix_apply_eq_incMatrix] at h ⊢
    simp [h]
  simp only [Matrix.mul_apply, transpose_apply, unsignedIncMatrix_apply, ite_zero_mul_ite_zero,
    mul_one, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, adjMatrix_apply]
  rw [Finset.sum_boole]
  simp only [hef, ↓reduceIte, smul_zero, zero_add, lineGraph_adj_iff_exists, ne_eq,
    not_false_eq_true, true_and]
  split_ifs with h
  · obtain ⟨v, hve, hvf⟩ := h
    -- Two distinct edges through `v` share no other vertex.
    have h1 : (univ.filter fun w ↦ w ∈ (e : Sym2 V) ∧ w ∈ (f : Sym2 V)) = {v} := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ ⟨hve, hvf⟩⟩
      by_contra hwv
      exact hef (Subtype.ext (((Sym2.mem_and_mem_iff hwv).1 ⟨hw.1, hve⟩).trans
        ((Sym2.mem_and_mem_iff hwv).1 ⟨hw.2, hvf⟩).symm))
    rw [h1, card_singleton, Nat.cast_one]
  · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun w _ hw ↦ h ⟨w, hw⟩), Nat.cast_zero]

omit [Fintype V] [DecidableRel G.Adj] in
/-- The matrix `A(L(G)) + 2I` of a line graph, on any vertex type, is positive semidefinite.
Each finite principal submatrix is that of the line graph of a finite induced subgraph, where
`A(L) + 2I` is the Gram matrix `UᵀU` of the columns of the unsigned incidence matrix. -/
theorem posSemidef_adjMatrix_lineGraph_add_two : (G.lineGraph.adjMatrix ℝ + 2).PosSemidef := by
  classical
  refine (posSemidef_iff_submatrix_of_forall_finset
    (fun W : Finset V ↦ (Copy.induce G W).toLineGraphEmbedding) fun s ↦ ?_).2 fun W ↦ ?_
  · -- Every finite set of edges comes from the subgraph induced on their endpoints.
    refine ⟨s.biUnion fun e ↦ (e : Sym2 V).toFinset, ?_⟩
    rintro ⟨e, he⟩ hs
    induction e using Sym2.ind with | h a b => ?_
    have hW : ∀ v ∈ s(a, b), v ∈ s.biUnion fun e ↦ (e : Sym2 V).toFinset :=
      fun v hv ↦ mem_biUnion.2 ⟨_, hs, Sym2.mem_toFinset.2 hv⟩
    -- The induced copy sends a vertex `⟨v, hv⟩` of the subgraph to `v` by definition.
    exact ⟨⟨s(⟨a, hW a (Sym2.mem_mk_left a b)⟩, ⟨b, hW b (Sym2.mem_mk_right a b)⟩), by
      simpa using he⟩, Subtype.ext (by simpa [Copy.toLineGraphEmbedding] using Or.inl ⟨rfl, rfl⟩)⟩
  · set f := (Copy.induce G (W : Set V)).toLineGraphEmbedding
    -- The submatrix along the injective `f` is `A(L(H)) + 2I` for the induced subgraph `H`.
    have h : (G.lineGraph.adjMatrix ℝ + 2).submatrix f f =
        (G.induce (W : Set V)).lineGraph.adjMatrix ℝ + 2 := by
      rw [← f.submatrix_adjMatrix ℝ]
      ext e e'
      simp [f.injective.eq_iff, Matrix.ofNat_apply]
    rw [h, add_comm, ← one_add_one_eq_two, ← two_smul ℝ, ← transpose_mul_unsignedIncMatrix,
      ← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self _

/-- **Line graph eigenvalues are at least `-2`.** Every adjacency eigenvalue of the line graph of
a finite simple graph is at least `-2`. -/
theorem neg_two_le_adjEigenvalues_lineGraph (i : Fin (Fintype.card G.edgeSet)) :
    -2 ≤ adjEigenvalues G.lineGraph i :=
  G.lineGraph.forall_neg_two_le_adjEigenvalues_iff_posSemidef.mpr
    G.posSemidef_adjMatrix_lineGraph_add_two i

omit [DecidableEq V] in
/-- The line graph of a `k`-regular graph is `(2k - 2)`-regular: an edge `xy` is adjacent to the
`k - 1` other edges at `x` and the `k - 1` other edges at `y`. -/
theorem IsRegularOfDegree.lineGraph {k : ℕ} (hG : G.IsRegularOfDegree k) :
    G.lineGraph.IsRegularOfDegree (2 * k - 2) := by
  classical
  -- Every edge has two endpoints, so the column sums of `U` are `2`.
  have hUT : (G.unsignedIncMatrix ℝ)ᵀ *ᵥ (fun _ ↦ 1) = fun _ ↦ (2 : ℝ) := by
    ext e
    simpa only [mulVec, dotProduct, transpose_apply, mul_one,
      unsignedIncMatrix_apply_eq_incMatrix] using
      G.sum_incMatrix_apply_of_mem_edgeSet (R := ℝ) e.prop
  -- `U Uᵀ = Q` has row sums `2k`, so `U` has row sums `k`.
  have hU : G.unsignedIncMatrix ℝ *ᵥ (fun _ ↦ 1) = fun _ ↦ (k : ℝ) := by
    have hQ := G.signlessLapMatrix_mulVec_one (R := ℝ)
    rw [← unsignedIncMatrix_mul_transpose, ← mulVec_mulVec, hUT] at hQ
    ext v
    have hv := congrFun hQ v
    simp only [hG.degree_eq, mulVec, dotProduct, mul_one] at hv ⊢
    simp only [mul_two, sum_add_distrib] at hv
    linarith
  have hL := congrArg (· *ᵥ (fun _ ↦ (1 : ℝ))) (G.transpose_mul_unsignedIncMatrix ℝ)
  simp only [← mulVec_mulVec] at hL
  rw [hU] at hL
  intro e
  have h1 : ((G.unsignedIncMatrix ℝ)ᵀ *ᵥ fun _ ↦ (k : ℝ)) e = 2 * k := by
    have h := congrFun hUT e
    simp only [mulVec, dotProduct, mul_one] at h ⊢
    rw [← sum_mul, h]
  have h2 : (((2 : ℝ) • (1 : Matrix G.edgeSet G.edgeSet ℝ) + G.lineGraph.adjMatrix ℝ) *ᵥ
      fun _ ↦ 1) e = 2 + G.lineGraph.degree e := by
    rw [add_mulVec, Pi.add_apply, adjMatrix_mulVec_apply, smul_mulVec, one_mulVec]
    simp
  have he : ((G.lineGraph.degree e + 2 : ℕ) : ℝ) = (2 * k : ℕ) := by
    push_cast
    linarith [congrFun hL e]
  have := Nat.cast_injective he
  omega

/-- **The spectrum of the line graph of a regular graph.** If `G` is `k`-regular on `n`
vertices with `k ≥ 2`, the adjacency spectrum of the line graph consists of the values
`θ + k - 2` for the adjacency eigenvalues `θ` of `G`, together with `-2` of multiplicity
`kn/2 - n`. -/
theorem adjSpectrum_lineGraph_of_isRegular {k : ℕ} (hG : G.IsRegularOfDegree k) (hk : 2 ≤ k) :
    G.lineGraph.adjSpectrum = G.adjSpectrum.map (fun θ : ℝ ↦ θ + k - 2) +
      Multiset.replicate (k * Fintype.card V / 2 - Fintype.card V) (-2 : ℝ) := by
  have hcount : Fintype.card V * k = 2 * Fintype.card G.edgeSet := by
    simpa only [hG.degree_eq, sum_const, card_univ, smul_eq_mul, ← G.card_edgeSet]
      using G.sum_degrees_eq_twice_card_edges
  have hle : Fintype.card V ≤ Fintype.card G.edgeSet := by
    have h := Nat.mul_le_mul_left (Fintype.card V) hk
    omega
  have hcard : Fintype.card G.edgeSet = k * Fintype.card V / 2 := by
    rw [Nat.mul_comm k, hcount]
    omega
  -- `χ_{UᵀU} = X^{m - n} χ_{UUᵀ}`, with `UᵀU = 2I + A(L(G))` and `UUᵀ = Q`.
  have hchar := charpoly_mul_comm_of_le (G.unsignedIncMatrix ℝ)ᵀ (G.unsignedIncMatrix ℝ) hle
  rw [transpose_mul_unsignedIncMatrix, unsignedIncMatrix_mul_transpose, hcard, add_comm] at hchar
  have hroots := congrArg roots hchar
  rw [roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic _).ne_zero), roots_X_pow,
    ← signlessLapSpectrum_eq_roots_charpoly, Multiset.nsmul_singleton] at hroots
  -- The roots of `χ(A(L(G)) + 2I)` are the eigenvalues of `L(G)` shifted by `2`.
  have hA := G.lineGraph.isHermitian_adjMatrix ℝ
  have hA2 : (G.lineGraph.adjMatrix ℝ + (2 : ℝ) • 1).IsHermitian := by
    rw [two_smul, one_add_one_eq_two]
    exact G.posSemidef_adjMatrix_lineGraph_add_two.isHermitian
  have hL : (G.lineGraph.adjMatrix ℝ + (2 : ℝ) • 1).charpoly.roots =
      G.lineGraph.adjSpectrum.map (· + 2) := by
    rw [hA2.roots_charpoly_eq_eigenvalues₀, hA.eigenvalues₀_add_smul_one 2 hA2, adjSpectrum_def,
      adjEigenvalues_def, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ ↦ by simp [Pi.add_apply]
  -- For a `k`-regular graph, the signless Laplacian eigenvalues are `k + θ`.
  have hQ : G.signlessLapSpectrum = G.adjSpectrum.map (fun θ ↦ (k : ℝ) + θ) := by
    rw [signlessLapSpectrum_eq_map_signlessLapEigenvalues, adjSpectrum_def, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ ↦ (hG.lapEigenvalues_eq G i).2
  rw [hL, hQ] at hroots
  have h := congrArg (Multiset.map fun x : ℝ ↦ x - 2) hroots
  simp only [Multiset.map_map, Multiset.map_add, Multiset.map_replicate, Function.comp_def,
    add_sub_cancel_right, Multiset.map_id', zero_sub] at h
  rw [h, add_comm]
  congr 1
  exact Multiset.map_congr rfl fun θ _ ↦ by ring

end SimpleGraph

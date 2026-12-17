/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
public import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.NeighborDegree
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.PerronFrobenius
import TauCeti.Combinatorics.SimpleGraph.Degree
import TauCeti.Combinatorics.SimpleGraph.Spectrum.CompleteMultipartite
import TauCeti.Combinatorics.SimpleGraph.Star

/-!
# Hong's bound on the largest adjacency eigenvalue

Let `G` be a finite simple graph with `n` vertices, `m` edges and largest adjacency eigenvalue
`θ₁ = SimpleGraph.largestEigenvalue G`. If `G` has no isolated vertex, then `θ₁² ≤ 2m - n + 1`.
If `G` is connected, this is Hong's bound `θ₁ ≤ √(2m - n + 1)`, and equality holds exactly when
`G` is a star `K_{1,n-1}` or the complete graph `Kₙ`.

## Main statements

* `SimpleGraph.largestEigenvalue_sq_le_two_mul_card_edgeFinset_sub_card_add_one`: a graph
  without isolated vertices has `θ₁² ≤ 2m - n + 1`.
* `SimpleGraph.Connected.largestEigenvalue_sq_le_two_mul_card_edgeFinset_sub_card_add_one`: a
  connected graph has `θ₁² ≤ 2m - n + 1`.
* `SimpleGraph.Connected.largestEigenvalue_sq_eq_two_mul_card_edgeFinset_sub_card_add_one_iff`:
  a connected graph has `θ₁² = 2m - n + 1` if and only if it is `starGraph c` for some vertex
  `c` or the complete graph.
* `SimpleGraph.Connected.largestEigenvalue_le_hong`: a connected graph has
  `θ₁ ≤ √(2m - n + 1)`, with equality if and only if it is isomorphic to `K_{1,n-1}` or is the
  complete graph.

## Implementation notes

Take an eigenvector `x` for `θ₁`. Cauchy-Schwarz over the neighbourhood of each vertex gives
`θ₁² ∑ x_v² = ‖A x‖² ≤ ∑_v x_v² ∑_{u ∼ v} d(u)`
(`SimpleGraph.adjMatrix_mulVec_dotProduct_adjMatrix_mulVec_le_sum_sq_mul_sum_degree`). The
degrees of the neighbours of `v` add up to `2m - d(v) - ∑_{u ∉ N[v]} d(u)`, where `N[v]` is
the closed neighbourhood of `v`, which has `n - 1 - d(v)` vertices outside it. Hence
`θ₁² ∑ x_v² + ∑_v x_v² ∑_{u ∉ N[v]} (d(u) - 1) ≤ (2m - n + 1) ∑ x_v²`, and the second term is
nonnegative when no vertex is isolated.

For a connected graph, `x` can be taken positive. In the case of equality the second term
vanishes, so each vertex that is not adjacent to all other vertices has degree `1`. A connected
graph with this property is complete or a star. Conversely, the complete graph is regular of
degree `n - 1`, and the spectrum of `K_{1,n-1}` is `√(n-1)`, `-√(n-1)` and `0`
(`SimpleGraph.adjSpectrum_completeBipartiteGraph`).

## Provenance

The inequality for graphs without isolated vertices is the case `r = 1` of the
Hong-Shu-Fang / Nikiforov bound, which is formalized in Lean in the `formal-papers` library of
Google DeepMind (`PaperLib/Combinatorics/SpectralGraph/SpectralOperations.lean`,
`SimpleGraph.adjSpectralRadius_sq_sub_le_of_forall_le_degree`). The development here was written
independently of it, for `SimpleGraph.largestEigenvalue`, and adds the case of equality.

## References

* [CRS] D. Cvetković, P. Rowlinson, S. Simić, *An Introduction to the Theory of Graph Spectra*,
  LMS Student Texts 75, Cambridge University Press (2010), Theorem 8.1.26, p. 241.
* [St] Z. Stanić, *Inequalities for Graph Eigenvalues*, LMS Lecture Note Series 423, Cambridge
  University Press (2015), Corollary 2.22, p. 45.
* Y. Hong, *A bound on the spectral radius of graphs*, Linear Algebra Appl. 108 (1988),
  135-139.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The degrees of the neighbours of `v` add up to `2m - n + 1` minus the sum of `d(u) - 1`
over the vertices `u` outside the closed neighbourhood of `v`. -/
private theorem sum_neighborFinset_degree_add_sum_compl (v : V) :
    ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) +
        ∑ u ∈ (insert v (G.neighborFinset v))ᶜ, ((G.degree u : ℝ) - 1) =
      2 * #G.edgeFinset - Fintype.card V + 1 := by
  have hsum : ∑ u, (G.degree u : ℝ) = 2 * #G.edgeFinset := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hcard : (#(insert v (G.neighborFinset v))ᶜ : ℝ) = Fintype.card V - (G.degree v + 1) := by
    rw [card_compl, Nat.cast_sub (card_le_univ _),
      card_insert_of_notMem (G.notMem_neighborFinset_self v), card_neighborFinset_eq_degree,
      Nat.cast_succ]
  rw [← sum_add_sum_compl (insert v (G.neighborFinset v)),
    sum_insert (G.notMem_neighborFinset_self v)] at hsum
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hcard]
  linarith

/-- Hong's inequality with its error term: if `A x = μ x`, then
`μ² ∑ x_v² + ∑_v x_v² ∑_{u ∉ N[v]} (d(u) - 1) ≤ (2m - n + 1) ∑ x_v²`, where `N[v]` is the closed
neighbourhood of `v`. -/
private theorem sq_mul_sum_sq_add_le {μ : ℝ} {x : V → ℝ} (hx : G.adjMatrix ℝ *ᵥ x = μ • x) :
    μ ^ 2 * ∑ v, x v ^ 2 +
        ∑ v, x v ^ 2 * ∑ u ∈ (insert v (G.neighborFinset v))ᶜ, ((G.degree u : ℝ) - 1) ≤
      (2 * #G.edgeFinset - Fintype.card V + 1) * ∑ v, x v ^ 2 := by
  -- `μ² ‖x‖² = ‖A x‖² ≤ ∑_v x_v² ∑_{u ∼ v} d(u)`
  have hsum : μ ^ 2 * ∑ v, x v ^ 2 ≤
      ∑ v, x v ^ 2 * ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) := by
    have h := G.adjMatrix_mulVec_dotProduct_adjMatrix_mulVec_le_sum_sq_mul_sum_degree x
    simpa only [hx, dotProduct, Pi.smul_apply, smul_eq_mul, ← sq, mul_pow, mul_sum] using h
  have hdeg : ∑ v, x v ^ 2 * (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) +
        ∑ u ∈ (insert v (G.neighborFinset v))ᶜ, ((G.degree u : ℝ) - 1)) =
      (2 * #G.edgeFinset - Fintype.card V + 1) * ∑ v, x v ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun v _ ↦ by rw [sum_neighborFinset_degree_add_sum_compl, mul_comm]
  simp only [mul_add, sum_add_distrib] at hdeg
  linarith

/-- A graph without isolated vertices, with `n` vertices and `m` edges, has largest adjacency
eigenvalue `θ₁` with `θ₁² ≤ 2m - n + 1`. -/
theorem largestEigenvalue_sq_le_two_mul_card_edgeFinset_sub_card_add_one [Nonempty V]
    (h : ∀ v, 0 < G.degree v) :
    G.largestEigenvalue ^ 2 ≤ 2 * #G.edgeFinset - Fintype.card V + 1 := by
  obtain ⟨x, -, hx0, hx⟩ := G.exists_nonneg_mulVec_eq_largestEigenvalue_smul
  have hkey := sq_mul_sum_sq_add_le hx
  have herr : 0 ≤ ∑ v, x v ^ 2 *
      ∑ u ∈ (insert v (G.neighborFinset v))ᶜ, ((G.degree u : ℝ) - 1) :=
    sum_nonneg fun v _ ↦ mul_nonneg (sq_nonneg _)
      (sum_nonneg fun u _ ↦ sub_nonneg.2 (Nat.one_le_cast.2 (h u)))
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx0
  have hS : 0 < ∑ v, x v ^ 2 := sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨j, mem_univ j, (sq_nonneg _).lt_of_ne (pow_ne_zero 2 hj).symm⟩
  exact le_of_mul_le_mul_right (by linarith) hS

/-- A connected graph with `n` vertices and `m` edges has largest adjacency eigenvalue `θ₁` with
`θ₁² ≤ 2m - n + 1`. -/
theorem Connected.largestEigenvalue_sq_le_two_mul_card_edgeFinset_sub_card_add_one [Nonempty V]
    (hG : G.Connected) :
    G.largestEigenvalue ^ 2 ≤ 2 * #G.edgeFinset - Fintype.card V + 1 := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · -- On one vertex, `θ₁² ≤ ∑ θᵢ² = 2m` and `n = 1`.
    have hle : G.largestEigenvalue ^ 2 ≤ ∑ i, G.adjEigenvalues i ^ 2 := by
      rw [largestEigenvalue_def]
      exact single_le_sum (fun i _ ↦ sq_nonneg (G.adjEigenvalues i)) (mem_univ _)
    have h1 : Fintype.card V = 1 :=
      le_antisymm (Fintype.card_le_one_iff_subsingleton.2 hV) Fintype.card_pos
    rw [G.sum_adjEigenvalues_sq] at hle
    rw [h1, Nat.cast_one]
    linarith
  · exact G.largestEigenvalue_sq_le_two_mul_card_edgeFinset_sub_card_add_one
      fun v ↦ hG.preconnected.degree_pos_of_nontrivial v

/-- If a connected graph has `θ₁² = 2m - n + 1`, each vertex `u` that is not adjacent to some
other vertex `v` has degree `1`. -/
private theorem Connected.degree_eq_one_of_largestEigenvalue_sq_eq [Nonempty V]
    (hG : G.Connected)
    (h : G.largestEigenvalue ^ 2 = 2 * #G.edgeFinset - Fintype.card V + 1) {u v : V}
    (huv : u ≠ v) (hadj : ¬G.Adj u v) : G.degree u = 1 := by
  obtain ⟨-, x, hx, hAx⟩ := hG.perronFrobenius
  have hkey := sq_mul_sum_sq_add_le hAx
  rw [h] at hkey
  have : Nontrivial V := ⟨u, v, huv⟩
  have hdeg (w : V) : (0 : ℝ) ≤ G.degree w - 1 :=
    sub_nonneg.2 (Nat.one_le_cast.2 (hG.preconnected.degree_pos_of_nontrivial w))
  have hterm (w : V) :
      0 ≤ x w ^ 2 * ∑ y ∈ (insert w (G.neighborFinset w))ᶜ, ((G.degree y : ℝ) - 1) :=
    mul_nonneg (sq_nonneg _) (sum_nonneg fun y _ ↦ hdeg y)
  -- The error term is a sum of nonnegative terms and is at most `0`, so its term at `v` is `0`.
  have hv := (sum_eq_zero_iff_of_nonneg fun w _ ↦ hterm w).1
    (le_antisymm (by linarith) (sum_nonneg fun w _ ↦ hterm w)) v (mem_univ v)
  have hu := (sum_eq_zero_iff_of_nonneg fun y _ ↦ hdeg y).1
    ((mul_eq_zero.1 hv).resolve_left (pow_ne_zero 2 (hx v).ne')) u
    (by simp [huv, G.adj_comm v u, hadj])
  exact_mod_cast sub_eq_zero.1 hu

omit [DecidableEq V] in
/-- A connected graph in which each vertex that is not adjacent to some other vertex has degree
`1` is a star or a complete graph. -/
private theorem Connected.exists_eq_starGraph_or_eq_top (hG : G.Connected)
    (h : ∀ u v, u ≠ v → ¬G.Adj u v → G.degree u = 1) : (∃ c, G = starGraph c) ∨ G = ⊤ := by
  refine or_iff_not_imp_right.2 fun htop ↦ ?_
  obtain ⟨u, w, huw, hadj⟩ := ne_top_iff_exists_not_adj.1 htop
  -- The vertex `u` has degree `1`; let `c` be its neighbour.
  obtain ⟨c, huc, hc⟩ := degree_eq_one_iff_existsUnique_adj.1 (h u w huw hadj)
  -- `c` is adjacent to every other vertex: otherwise `c` has degree `1`, so `{u, c}` is closed
  -- under adjacency, and `w` is not in it.
  have hcuniv : G.IsUniversal c := by
    intro y hcy
    by_contra hcy'
    obtain ⟨c', -, hc'⟩ := degree_eq_one_iff_existsUnique_adj.1 (h c y hcy hcy')
    have hcu (z : V) (hz : G.Adj c z) : z = u := (hc' z hz).trans (hc' u huc.symm).symm
    have hclosed : ∀ {a z : V}, G.Walk a z → a = u ∨ a = c → z = u ∨ z = c := by
      intro a z p
      induction p with
      | nil => exact id
      | cons hab _ ih =>
        rintro (rfl | rfl)
        · exact ih (Or.inr (hc _ hab))
        · exact ih (Or.inl (hcu _ hab))
    obtain ⟨p⟩ := hG.preconnected u w
    rcases hclosed p (Or.inl rfl) with rfl | rfl
    · exact huw rfl
    · exact hadj huc
  -- Each vertex `a ≠ c` has degree `1`, and its neighbour is `c`.
  have hleaf (a : V) (hac : a ≠ c) (b : V) (hab : G.Adj a b) : b = c := by
    by_cases hau : a = u
    · exact hc b (hau ▸ hab)
    · obtain ⟨d, -, hd⟩ := degree_eq_one_iff_existsUnique_adj.1
        (h a u hau fun hau' ↦ hac (hc a hau'.symm))
      exact (hd b hab).trans (hd c (hcuniv (Ne.symm hac)).symm).symm
  refine ⟨c, SimpleGraph.ext (funext₂ fun a b ↦ propext ?_)⟩
  rw [starGraph_adj]
  refine ⟨fun hab ↦ ⟨hab.ne, ?_⟩, ?_⟩
  · by_contra hne
    rw [not_or] at hne
    exact hne.2 (hleaf a hne.1 b hab)
  · rintro ⟨hne, rfl | rfl⟩
    · exact hcuniv hne
    · exact (hcuniv hne.symm).symm

/-- The complete graph on `n ≥ 1` vertices with `m` edges has `θ₁² = 2m - n + 1`. -/
private theorem largestEigenvalue_sq_eq_of_eq_top [Nonempty V] (h : G = ⊤) :
    G.largestEigenvalue ^ 2 = 2 * #G.edgeFinset - Fintype.card V + 1 := by
  have hreg : G.IsRegularOfDegree (Fintype.card V - 1) := by
    subst h
    exact fun v ↦ by simp
  have hm : 2 * (#G.edgeFinset : ℝ) = Fintype.card V * (Fintype.card V - 1 : ℕ) := by
    exact_mod_cast hreg.two_mul_card_edgeFinset
  rw [hreg.largestEigenvalue_eq, hm, Nat.cast_pred Fintype.card_pos]
  ring

/-- A graph on `n ≥ 2` vertices with `m` edges that is isomorphic to `K_{1,n-1}` has
`θ₁² = 2m - n + 1`. -/
private theorem largestEigenvalue_sq_eq_of_iso [Nontrivial V]
    (φ : G ≃g completeBipartiteGraph Unit (Fin (Fintype.card V - 1))) :
    G.largestEigenvalue ^ 2 = 2 * #G.edgeFinset - Fintype.card V + 1 := by
  have hn : 1 < Fintype.card V := Fintype.one_lt_card
  have : Nonempty (Fin (Fintype.card V - 1)) := ⟨⟨0, by omega⟩⟩
  have hspec := φ.adjSpectrum_eq.trans adjSpectrum_completeBipartiteGraph
  generalize hs : √((Fintype.card Unit : ℝ) * Fintype.card (Fin (Fintype.card V - 1))) = s
    at hspec
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hs2 : s ^ 2 = Fintype.card V - 1 := by
    rw [← hs, Real.sq_sqrt (by positivity), Fintype.card_unit, Fintype.card_fin,
      Nat.cast_pred Fintype.card_pos, Nat.cast_one, one_mul]
  have hθ : G.largestEigenvalue = s := by
    have hmem := G.largestEigenvalue_mem_adjSpectrum
    have hle := G.le_largestEigenvalue_of_mem_adjSpectrum (θ := s)
      (hspec ▸ Multiset.mem_cons_self _ _)
    rw [hspec] at hmem
    simp only [Multiset.mem_cons, Multiset.mem_replicate] at hmem
    rcases hmem with h | h | ⟨-, h⟩ <;> linarith
  have hm := G.sum_map_sq_adjSpectrum
  rw [hspec] at hm
  -- `2m = s² + (-s)²`
  simp only [Fintype.card_unique, Fintype.card_fin, Multiset.map_cons, even_two, Even.neg_pow,
    Multiset.map_replicate, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Multiset.sum_cons, Multiset.sum_replicate, nsmul_zero, add_zero] at hm
  rw [hθ]
  linarith

/-- A connected graph with `n` vertices and `m` edges has `θ₁² = 2m - n + 1` if and only if it is
the star `starGraph c` centred at some vertex `c`, or the complete graph. -/
theorem Connected.largestEigenvalue_sq_eq_two_mul_card_edgeFinset_sub_card_add_one_iff
    [Nonempty V] (hG : G.Connected) :
    G.largestEigenvalue ^ 2 = 2 * #G.edgeFinset - Fintype.card V + 1 ↔
      (∃ c, G = starGraph c) ∨ G = ⊤ := by
  refine ⟨fun h ↦ hG.exists_eq_starGraph_or_eq_top fun u v huv hadj ↦
    hG.degree_eq_one_of_largestEigenvalue_sq_eq h huv hadj, ?_⟩
  rintro (hstar | htop)
  · rcases subsingleton_or_nontrivial V with hV | hV
    · exact largestEigenvalue_sq_eq_of_eq_top (Subsingleton.elim _ _)
    · obtain ⟨φ⟩ := (nonempty_iso_completeBipartiteGraph_unit_iff_exists_eq_starGraph
        (W := Fin (Fintype.card V - 1))
        (by rw [Fintype.card_fin, Nat.sub_add_cancel Fintype.card_pos])).2 hstar
      exact largestEigenvalue_sq_eq_of_iso φ
  · exact largestEigenvalue_sq_eq_of_eq_top htop

/-- **Hong's bound.** A connected graph with `n` vertices and `m` edges has largest adjacency
eigenvalue `θ₁ ≤ √(2m - n + 1)`. Equality holds if and only if the graph is isomorphic to the
star `K_{1,n-1}` or is the complete graph. -/
theorem Connected.largestEigenvalue_le_hong [Nonempty V] (hG : G.Connected) :
    largestEigenvalue G ≤
        √(2 * G.edgeFinset.card - Fintype.card V + 1) ∧
      (largestEigenvalue G = √(2 * G.edgeFinset.card - Fintype.card V + 1) ↔
        Nonempty (G ≃g completeBipartiteGraph Unit (Fin (Fintype.card V - 1))) ∨ G = ⊤) := by
  have hb := hG.largestEigenvalue_sq_le_two_mul_card_edgeFinset_sub_card_add_one
  have h0 := G.largestEigenvalue_nonneg
  have hR : (0 : ℝ) ≤ 2 * #G.edgeFinset - Fintype.card V + 1 := (sq_nonneg _).trans hb
  rw [nonempty_iso_completeBipartiteGraph_unit_iff_exists_eq_starGraph
      (by rw [Fintype.card_fin, Nat.sub_add_cancel Fintype.card_pos]),
    ← hG.largestEigenvalue_sq_eq_two_mul_card_edgeFinset_sub_card_add_one_iff, eq_comm,
    Real.sqrt_eq_iff_eq_sq hR h0, eq_comm]
  exact ⟨(Real.le_sqrt h0 hR).2 hb, Iff.rfl⟩

end SimpleGraph

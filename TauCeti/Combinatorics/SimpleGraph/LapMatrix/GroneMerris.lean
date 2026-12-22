/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Combinatorics.SimpleGraph.Degree
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Analysis.Matrix.Eigenvalues.Inertia
import TauCeti.Analysis.Matrix.Eigenvalues.Variational
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.AddEdges
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Complement

/-!
# Bai's reduction of the Grone–Merris inequality to split graphs

Let `G` be a finite simple graph on `n` vertices with Laplacian eigenvalues `ν₁ ≥ ⋯ ≥ νₙ` and
conjugate degrees `d*ⱼ = #{x | j ≤ d(x)}`. The *Grone–Merris inequality*, conjectured by Grone and
Merris and proved by Bai, states that for every `t`

`ν₁ + ⋯ + νₜ ≤ d*₁ + ⋯ + d*ₜ`.

In Lean the left side is `TauCeti.prefixSum t G.lapEigenvalues` and the right side is
`∑ i ∈ range t, G.conjDegree (i + 1)`, which is `∑ₓ min(t, d(x))`
(`SimpleGraph.sum_conjDegree_eq_sum_min`). This file proves the steps of Bai's proof that reduce
the inequality to *split graphs*, graphs whose vertex set is a clique `K` together with an
independent set `Kᶜ`, as in Brouwer and Haemers. Its main result
(`SimpleGraph.exists_isClique_isIndepSet_compl_lt_prefixSum_lapEigenvalues`) says that if the
inequality fails for some graph on `V`, then it fails at `t = c = #K` for a split graph on `V` with
clique `K`, `0 < c < n`, whose eigenvalue `ν_c` exceeds `c`, or equals `c` while every vertex
outside `K` has degree below `c`. These are the hypotheses of the lemma of Bai on split graphs
(Brouwer–Haemers, Lemma 3.11.3), whose conclusion is the `c`-th inequality.

The steps are the following.

* *Ky Fan's inequality* (`SimpleGraph.prefixSum_lapEigenvalues_sup_le`):
  `∑_{i ≤ k} νᵢ(G ⊔ H) ≤ ∑_{i ≤ k} νᵢ(G) + ∑_{i ≤ k} νᵢ(H)`, and the prefix sums of a graph are
  at most `2 #E`.
* *Step 1* (`SimpleGraph.sum_conjDegree_sub_prefixSum_lapEigenvalues_sdiff_le`): deleting edges
  whose ends have degree at most `t` lowers the right side by twice the number of deleted edges
  and the left side by at most as much, so the slack (right side minus left side) does not
  increase.
* *Step 2* (`SimpleGraph.sum_conjDegree_sub_prefixSum_lapEigenvalues_le_of_le`): adding edges
  between vertices of degree at least `t` keeps the right side and does not lower the left side,
  so the slack does not increase.
* *Step 3* (`SimpleGraph.IsIndepSet.lapEigenvalues_le`,
  `SimpleGraph.IsClique.card_le_lapEigenvalues`): an independent set `S` whose degrees are at most
  `δ` forces `ν_{n - #S + 1} ≤ δ`, by Courant–Fischer on the vectors supported on `S`; a clique `K`
  forces `#K ≤ ν_{#K - 1}`, which is the same bound for the complement.
* *Step 4* (`SimpleGraph.prefixSum_lapEigenvalues_compl_sub_sum_conjDegree`): the `m`-th
  inequality for `G` is the `(n - 1 - m)`-th inequality for `Gᶜ`; both have the same slack.

A minimal counterexample, first in `t` and then in the number of edges, has no edge between
vertices of degree at most `t` by Step 1; Step 2 then makes the vertices of degree at least `t`
into a clique, giving a split counterexample with clique size `c = d*ₜ`. Minimality in `t` gives
`ν_t > c`, Step 3 gives `t ≤ c`, and the conjugate degrees are `c` between `t` and `c - 1`. Either
`ν_c ≥ c` and the split graph itself is the required counterexample, or `ν_c < c` and, by Step 4,
its complement, a split graph with clique `Kᶜ`, is.

## Main results

* `SimpleGraph.prefixSum_lapEigenvalues_sup_le`: Ky Fan's inequality for graph Laplacians.
* `SimpleGraph.sum_conjDegree_sub_prefixSum_lapEigenvalues_sdiff_le`,
  `SimpleGraph.sum_conjDegree_sub_prefixSum_lapEigenvalues_le_of_le`: the Grone–Merris slack
  under deleting edges between vertices of small degree and adding edges between vertices of
  large degree.
* `SimpleGraph.IsIndepSet.lapEigenvalues_le`, `SimpleGraph.IsClique.card_le_lapEigenvalues`: the
  eigenvalue bounds forced by an independent set and by a clique.
* `SimpleGraph.prefixSum_lapEigenvalues_compl_sub_sum_conjDegree`: the Grone–Merris slack of the
  complement.
* `SimpleGraph.exists_isClique_isIndepSet_compl_lt_prefixSum_lapEigenvalues`: Bai's reduction to
  split graphs.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §3.11.2,
  the proof of Theorem 3.11.2 from Lemma 3.11.3 (Steps 1–4), pp. 60–61.
* H. Bai, *The Grone–Merris conjecture*, Trans. Amer. Math. Soc. 363 (2011), 4463–4474.
* R. Grone and R. Merris, *The Laplacian spectrum of a graph II*, SIAM J. Discrete Math. 7 (1994),
  221–229.
-/

public section

open Finset Matrix TauCeti

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

section KyFan

variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Adding edges does not decrease the sum of the `k` largest Laplacian eigenvalues. -/
theorem prefixSum_lapEigenvalues_le_of_le (h : G ≤ H) (k : ℕ) :
    prefixSum k G.lapEigenvalues ≤ prefixSum k H.lapEigenvalues :=
  prefixSum_mono k (lapEigenvalues_le_of_le h)

/-- **Ky Fan's inequality for graph Laplacians**: the sum of the `k` largest Laplacian
eigenvalues of `G ⊔ H` is at most the sum of those of `G` and of `H`. -/
theorem prefixSum_lapEigenvalues_sup_le [DecidableRel (G ⊔ H).Adj] (k : ℕ) :
    prefixSum k (G ⊔ H).lapEigenvalues ≤
      prefixSum k G.lapEigenvalues + prefixSum k H.lapEigenvalues := by
  classical
  -- `G ⊔ H` is the edge-disjoint union of `G` and `H \ G`, whose Laplacians add up.
  have hdisj : prefixSum k (G ⊔ H \ G).lapEigenvalues ≤
      prefixSum k G.lapEigenvalues + prefixSum k (H \ G).lapEigenvalues := by
    simp only [lapEigenvalues_def]
    rw [IsHermitian.eigenvalues₀_congr (lapMatrix_sup_of_disjoint ℝ disjoint_sdiff_self_right) _
      ((G.isHermitian_lapMatrix ℝ).add ((H \ G).isHermitian_lapMatrix ℝ))]
    exact IsHermitian.prefixSum_eigenvalues₀_add_le _ _ k
  have heq : prefixSum k (G ⊔ H).lapEigenvalues = prefixSum k (G ⊔ H \ G).lapEigenvalues := by
    congr! 2
    exact (sup_sdiff_self _ _).symm
  linarith [prefixSum_lapEigenvalues_le_of_le (G := H \ G) (H := H) sdiff_le k]

omit [DecidableEq V] [DecidableRel H.Adj] in
/-- The degree of a vertex in `G` is its degree in `G ⊓ H` plus its degree in `G \ H`. -/
private theorem degree_eq_degree_inf_add_degree_sdiff [DecidableRel (G ⊓ H).Adj]
    [DecidableRel (G \ H).Adj] (v : V) : G.degree v = (G ⊓ H).degree v + (G \ H).degree v := by
  have := degree_sup_of_disjoint (G₁ := G ⊓ H) (G₂ := G \ H) v disjoint_inf_sdiff
  convert this using 2
  exact (sup_inf_sdiff G H).symm

end KyFan

section Bounds

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The sum of any number of the largest Laplacian eigenvalues is at most the sum of all of them,
twice the number of edges. -/
theorem prefixSum_lapEigenvalues_le_two_mul_card_edgeFinset (k : ℕ) :
    prefixSum k G.lapEigenvalues ≤ 2 * #G.edgeFinset := by
  rw [← sum_lapEigenvalues, prefixSum_def]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ ↦ G.lapEigenvalues_nonneg i

/-- The sum of the `t` largest Laplacian eigenvalues is twice the number of edges once
`n ≤ t + 1`, since the smallest eigenvalue is `0`. -/
theorem prefixSum_lapEigenvalues_of_card_le_add_one {t : ℕ} (ht : Fintype.card V ≤ t + 1) :
    prefixSum t G.lapEigenvalues = 2 * #G.edgeFinset := by
  rw [← sum_lapEigenvalues]
  by_cases hn : t < Fintype.card V
  · have h := prefixSum_succ hn G.lapEigenvalues
    rwa [prefixSum_of_le ht, G.lapEigenvalues_eq_zero_of_add_one_eq (i := ⟨t, hn⟩) (by simp; omega),
      add_zero, eq_comm] at h
  · exact prefixSum_of_le (by omega) _

end Bounds

section Steps

variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]

omit [DecidableRel H.Adj] in
/-- **Deleting edges between vertices of small degree** (Brouwer–Haemers, proof of Theorem 3.11.2,
Step 1). If every edge of `G` that lies in `H` has ends of degree at most `t` in `G`, then the
slack `d*₁ + ⋯ + d*ₜ - (ν₁ + ⋯ + νₜ)` of the `t`-th Grone–Merris inequality does not increase
from `G` to `G \ H`: the deleted edges lower the conjugate degree sum by twice their number, and
the eigenvalue sum by at most as much. -/
theorem sum_conjDegree_sub_prefixSum_lapEigenvalues_sdiff_le [DecidableRel (G \ H).Adj] {t : ℕ}
    (hdeg : ∀ v w, G.Adj v w → H.Adj v w → G.degree v ≤ t) :
    ∑ i ∈ range t, ((G \ H).conjDegree (i + 1) : ℝ) - prefixSum t (G \ H).lapEigenvalues ≤
      ∑ i ∈ range t, (G.conjDegree (i + 1) : ℝ) - prefixSum t G.lapEigenvalues := by
  classical
  have hky : prefixSum t G.lapEigenvalues ≤
      prefixSum t (G ⊓ H).lapEigenvalues + prefixSum t (G \ H).lapEigenvalues := by
    convert prefixSum_lapEigenvalues_sup_le (G := G ⊓ H) (H := G \ H) t using 3
    exact (sup_inf_sdiff G H).symm
  -- A vertex of `G ⊓ H` has degree at most `t` in `G`, so its whole `G ⊓ H`-degree is cut from
  -- the conjugate degree sum.
  have hmin (v : V) : min t (G.degree v) = min t ((G \ H).degree v) + (G ⊓ H).degree v := by
    rw [degree_eq_degree_inf_add_degree_sdiff (H := H) v]
    rcases ((G ⊓ H).degree v).eq_zero_or_pos with h0 | hpos
    · rw [h0, zero_add, add_zero]
    · obtain ⟨w, hw⟩ := (G ⊓ H).degree_pos_iff_exists_adj v |>.mp hpos
      have := hdeg v w hw.1 hw.2
      rw [degree_eq_degree_inf_add_degree_sdiff (H := H) v] at this
      omega
  have hsum : ∑ i ∈ range t, G.conjDegree (i + 1) =
      ∑ i ∈ range t, (G \ H).conjDegree (i + 1) + ∑ v, (G ⊓ H).degree v := by
    rw [sum_conjDegree_eq_sum_min, sum_conjDegree_eq_sum_min, ← sum_add_distrib]
    exact sum_congr rfl fun v _ ↦ hmin v
  have hsum' := congrArg (Nat.cast : ℕ → ℝ) hsum
  have hdeg' := congrArg (Nat.cast : ℕ → ℝ) (G ⊓ H).sum_degrees_eq_twice_card_edges
  push_cast at hsum' hdeg'
  linarith [(G ⊓ H).prefixSum_lapEigenvalues_le_two_mul_card_edgeFinset t]

/-- **Adding edges between vertices of large degree** (Brouwer–Haemers, proof of Theorem 3.11.2,
Step 2). Let `G ≤ H`, where every edge of `H` not in `G` joins vertices of degree at least `t` in
`G`. Then the slack `d*₁ + ⋯ + d*ₜ - (ν₁ + ⋯ + νₜ)` of the `t`-th Grone–Merris inequality does not
increase from `G` to `H`: the conjugate degree sums agree, and the eigenvalues do not decrease. -/
theorem sum_conjDegree_sub_prefixSum_lapEigenvalues_le_of_le {t : ℕ} (hGH : G ≤ H)
    (hdeg : ∀ v w, H.Adj v w → ¬G.Adj v w → t ≤ G.degree v) :
    ∑ i ∈ range t, (H.conjDegree (i + 1) : ℝ) - prefixSum t H.lapEigenvalues ≤
      ∑ i ∈ range t, (G.conjDegree (i + 1) : ℝ) - prefixSum t G.lapEigenvalues := by
  classical
  -- A vertex with a new edge already has degree at least `t`, so `min t d(v)` does not change.
  have hmin (v : V) : min t (H.degree v) = min t (G.degree v) := by
    have hinf : (H ⊓ G).degree v = G.degree v :=
      (degree_le_of_le inf_le_right).antisymm (degree_le_of_le (le_inf hGH le_rfl))
    rw [degree_eq_degree_inf_add_degree_sdiff (H := G) v, hinf]
    rcases ((H \ G).degree v).eq_zero_or_pos with h0 | hpos
    · rw [h0, add_zero]
    · obtain ⟨w, hw⟩ := (H \ G).degree_pos_iff_exists_adj v |>.mp hpos
      have := hdeg v w hw.1 hw.2
      omega
  have hsum : ∑ i ∈ range t, H.conjDegree (i + 1) = ∑ i ∈ range t, G.conjDegree (i + 1) := by
    rw [sum_conjDegree_eq_sum_min, sum_conjDegree_eq_sum_min]
    exact sum_congr rfl fun v _ ↦ hmin v
  have hsum' := congrArg (Nat.cast : ℕ → ℝ) hsum
  push_cast at hsum'
  linarith [prefixSum_lapEigenvalues_le_of_le hGH t]

end Steps

section Cliques

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **An independent set bounds an eigenvalue from above.** If `S` is an independent set of `G`
whose vertices have degree at most `δ`, then the Laplacian eigenvalue at every index `i` with
`n ≤ i + #S` is at most `δ`: on the `#S`-dimensional space of vectors supported on `S` the
Laplacian form is `∑_{v ∈ S} d(v) x_v² ≤ δ ‖x‖²` (Courant–Fischer). -/
theorem IsIndepSet.lapEigenvalues_le {S : Finset V} (hS : G.IsIndepSet (S : Set V)) {δ : ℝ}
    (hδ : ∀ v ∈ S, (G.degree v : ℝ) ≤ δ) {i : Fin (Fintype.card V)}
    (hi : Fintype.card V ≤ i + #S) : G.lapEigenvalues i ≤ δ := by
  -- On a vector supported on `S`, every neighbour of a vertex of `S` carries `0`.
  have hform (x : V → ℝ) (hx : ∀ v ∉ S, x v = 0) :
      x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) ≤ δ * (x ⬝ᵥ x) := by
    simp only [dotProduct, mul_sum]
    refine sum_le_sum fun v _ ↦ ?_
    by_cases hv : v ∈ S
    · rw [lapMatrix_mulVec_apply, sum_eq_zero fun w hw ↦ hx w fun hwS ↦
        hS (mem_coe.2 hv) (mem_coe.2 hwS) (G.ne_of_adj ((G.mem_neighborFinset v w).1 hw))
          ((G.mem_neighborFinset v w).1 hw), sub_zero]
      nlinarith [hδ v hv, mul_self_nonneg (x v)]
    · simp [hx v hv]
  let F := Function.ExtendByZero.linearMap ℝ ℝ (Subtype.val : S → V)
  have hF (a : S → ℝ) (v : V) (hv : v ∉ S) : F a v = 0 := by
    simp only [F, Function.ExtendByZero.linearMap_apply]
    exact Function.extend_apply' _ _ _ fun ⟨w, hw⟩ ↦ hv (hw ▸ w.property)
  have hFinj : Function.Injective F := (injective_iff_map_eq_zero F).2 fun a ha ↦ funext fun w ↦ by
    have := congrFun ha w
    simpa [F, Subtype.val_injective.extend_apply] using this
  have hcount := (G.isHermitian_lapMatrix ℝ).finrank_le_card_eigenvalues₀_le
    (W := LinearMap.range F) (θ := δ) (by
      rintro _ ⟨a, rfl⟩
      simpa only [star_trivial, RCLike.re_to_real] using hform _ (hF a))
  rw [LinearMap.finrank_range_of_inj hFinj, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe, ← lapEigenvalues_def] at hcount
  by_contra hlt
  have hgt := (Tuple.lt_card_gt_iff_apply_gt_of_antitone G.lapEigenvalues_antitone).2
    (not_le.1 hlt)
  have hsplit := card_filter_add_card_filter_not (s := univ)
    fun j : Fin (Fintype.card V) ↦ δ < G.lapEigenvalues j
  simp only [not_lt, card_univ, Fintype.card_fin] at hsplit
  omega

/-- **A clique bounds an eigenvalue from below.** If `K` is a clique of `G`, then the Laplacian
eigenvalue at every index `i` with `i + 2 ≤ #K` is at least `#K`; in the numbering from `1`,
`#K ≤ ν_{#K - 1}`. In the complement `K` is an independent set whose degrees are at most
`n - #K`, so this is `SimpleGraph.IsIndepSet.lapEigenvalues_le` for `Gᶜ`. -/
theorem IsClique.card_le_lapEigenvalues {K : Finset V} (hK : G.IsClique (K : Set V))
    {i : Fin (Fintype.card V)} (hi : (i : ℕ) + 2 ≤ #K) : (#K : ℝ) ≤ G.lapEigenvalues i := by
  have hKn : #K ≤ Fintype.card V := card_le_univ K
  -- A vertex of `K` is adjacent to the other vertices of `K`.
  have hdeg (v : V) (hv : v ∈ K) : Gᶜ.degree v + #K ≤ Fintype.card V := by
    have := hK.card_sub_one_le_degree hv
    have := G.degree_lt_card_verts v
    rw [degree_compl]
    omega
  have hcompl := ((isIndepSet_compl G).2 hK).lapEigenvalues_le
    (δ := Fintype.card V - #K) (fun v hv ↦ by
      have := (Nat.cast_le (α := ℝ)).2 (hdeg v hv)
      push_cast at this
      linarith) (i := ⟨Fintype.card V - #K, by omega⟩) (by simp only; omega)
  rw [G.lapEigenvalues_compl (j := ⟨#K - 2, by omega⟩) (by simp only; omega)] at hcompl
  have := G.lapEigenvalues_antitone (show i ≤ ⟨#K - 2, by omega⟩ from Fin.le_def.2 (by
    simp only; omega))
  linarith

end Cliques

section Complement

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **The Grone–Merris inequality for the complement** (Brouwer–Haemers, proof of
Theorem 3.11.2, Step 4). If `m + j + 1 = n`, the slack of the `j`-th Grone–Merris inequality for
`Gᶜ` equals that of the `m`-th one for `G`; so the two inequalities are equivalent. -/
theorem prefixSum_lapEigenvalues_compl_sub_sum_conjDegree {m j : ℕ}
    (h : m + j + 1 = Fintype.card V) :
    prefixSum j Gᶜ.lapEigenvalues - ∑ i ∈ range j, (Gᶜ.conjDegree (i + 1) : ℝ) =
      prefixSum m G.lapEigenvalues - ∑ i ∈ range m, (G.conjDegree (i + 1) : ℝ) := by
  induction j generalizing m with
  | zero =>
    have hsum := congrArg (Nat.cast : ℕ → ℝ) (G.sum_conjDegree_of_card_le_add_one (t := m)
      (by omega))
    push_cast at hsum
    rw [G.prefixSum_lapEigenvalues_of_card_le_add_one (by omega), hsum]
    simp
  | succ j ih =>
    -- Going from `j` to `j + 1` for `Gᶜ` and from `m + 1` to `m` for `G` changes both slacks by
    -- `νₘ - d*ₘ₊₁`, by the complement formulas for eigenvalues and conjugate degrees.
    have hconj := congrArg (Nat.cast : ℕ → ℝ) (G.conjDegree_compl_add (i := j + 1) (j := m + 1)
      (by omega))
    push_cast at hconj
    have ih' := ih (m := m + 1) (by omega)
    rw [prefixSum_succ (by omega), sum_range_succ] at ih'
    rw [prefixSum_succ (by omega), sum_range_succ,
      G.lapEigenvalues_compl (j := ⟨m, by omega⟩) (by simp only; omega)]
    linarith

end Complement

section Reduction

/-- In a graph with a clique `K` whose other vertices have degree at most `s`, a violation of the
`(s + 1)`-th Grone–Merris inequality persists up to the `(#K - 1)`-th: in that range each further
conjugate degree is `#K`, and each further eigenvalue is at least `#K`. -/
private theorem lt_prefixSum_lapEigenvalues_of_isClique (H : SimpleGraph V) [DecidableRel H.Adj]
    {K : Finset V} (hK : H.IsClique (K : Set V)) {s : ℕ} (hout : ∀ v ∉ K, H.degree v ≤ s)
    (hviol : ∑ i ∈ range (s + 1), (H.conjDegree (i + 1) : ℝ) <
      prefixSum (s + 1) H.lapEigenvalues) {r : ℕ} (hr1 : s + 1 ≤ r) (hr2 : r + 1 ≤ #K) :
    ∑ i ∈ range r, (H.conjDegree (i + 1) : ℝ) < prefixSum r H.lapEigenvalues := by
  have hKn : #K ≤ Fintype.card V := card_le_univ K
  -- Between `s + 1` and `#K - 1` the conjugate degree is `#K`: the clique vertices have degree
  -- at least `#K - 1`, the others at most `s`.
  have hconj (q : ℕ) (hq1 : s + 1 ≤ q) (hq2 : q + 1 ≤ #K) : H.conjDegree q = #K := by
    rw [conjDegree_def]
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun hv ↦ by_contra fun hvK ↦ by have := hout v hvK; omega, fun hv ↦ ?_⟩
    have := hK.card_sub_one_le_degree hv
    omega
  induction r, hr1 using Nat.le_induction with
  | base => exact hviol
  | succ r hr ih =>
    rw [sum_range_succ, prefixSum_succ (by omega), hconj (r + 1) (by omega) hr2]
    have := hK.card_le_lapEigenvalues (i := ⟨r, by omega⟩) (by simp only; omega)
    linarith [ih (by omega)]

/-- The case `t < c` of the split step of Bai's reduction. Let `H` be a split graph with clique `K`
of size `c < n` whose other vertices have degree at most `s`, violating the `t`-th Grone–Merris
inequality for `t = s + 1 < c`. Then `H` violates the `c`-th inequality if `ν_c ≥ c`, and otherwise
its complement, a split graph with clique `Kᶜ`, violates the `(n - c)`-th one with
`ν_{n - c}(Hᶜ) > n - c`. -/
private theorem exists_split_of_lt_lapEigenvalues (H : SimpleGraph V) [DecidableRel H.Adj]
    {K : Finset V} (hK : H.IsClique (K : Set V)) (hKc : H.IsIndepSet (K : Set V)ᶜ) {s : ℕ}
    (hout : ∀ v ∉ K, H.degree v ≤ s) (hsc : s + 1 < #K) (hcn : #K < Fintype.card V)
    (hviol : ∑ i ∈ range (s + 1), (H.conjDegree (i + 1) : ℝ) <
      prefixSum (s + 1) H.lapEigenvalues) :
    ∃ (H' : SimpleGraph V) (_ : DecidableRel H'.Adj) (K' : Finset V) (i : Fin (Fintype.card V)),
      H'.IsClique (K' : Set V) ∧ H'.IsIndepSet (K' : Set V)ᶜ ∧ (i : ℕ) + 1 = #K' ∧
      #K' < Fintype.card V ∧
      ((#K' : ℝ) < H'.lapEigenvalues i ∨
        (H'.lapEigenvalues i = #K' ∧ ∀ v ∉ K', H'.degree v < #K')) ∧
      ∑ j ∈ range #K', (H'.conjDegree (j + 1) : ℝ) < prefixSum #K' H'.lapEigenvalues := by
  set c := #K with hc
  set n := Fintype.card V
  have hslack {r : ℕ} (hr1 : s + 1 ≤ r) (hr2 : r + 1 ≤ c) :
      ∑ i ∈ range r, (H.conjDegree (i + 1) : ℝ) < prefixSum r H.lapEigenvalues :=
    lt_prefixSum_lapEigenvalues_of_isClique H hK hout hviol hr1 hr2
  obtain ⟨c', hc'⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  set i : Fin n := ⟨c', by omega⟩
  have hi : (i : ℕ) + 1 = c := hc'.symm
  by_cases hνc : (c : ℝ) ≤ H.lapEigenvalues i
  · -- The split graph itself is a counterexample for `c`, since `d*_c ≤ c`.
    have hconjc : H.conjDegree c ≤ c := by
      rw [conjDegree_def]
      exact card_le_card fun v hv ↦ by_contra fun hvK ↦ by
        have := hout v hvK
        simp only [mem_filter, mem_univ, true_and] at hv
        omega
    refine ⟨H, inferInstance, K, i, hK, hKc, hi, hcn, ?_, ?_⟩
    · exact hνc.lt_or_eq.imp id fun h ↦ ⟨h.symm, fun v hv ↦ by have := hout v hv; omega⟩
    · have := hslack (r := c') (by omega) (by omega)
      have hνc' : (c' : ℝ) + 1 ≤ H.lapEigenvalues ⟨c', by omega⟩ := by
        rw [hc'] at hνc
        push_cast at hνc
        exact hνc
      have hcast := (Nat.cast_le (α := ℝ)).2 hconjc
      rw [← hc, hc', sum_range_succ, prefixSum_succ (by omega)]
      rw [hc'] at hcast
      push_cast at hcast ⊢
      linarith
  · -- The complement is a split graph with clique `Kᶜ`, a counterexample for `n - c`.
    have hcard : #Kᶜ = n - c := by rw [card_compl]
    refine ⟨Hᶜ, inferInstance, Kᶜ, ⟨n - c - 1, by omega⟩, ?_, ?_, by simp only; omega,
      by omega, Or.inl ?_, ?_⟩
    · rw [coe_compl, isClique_compl]
      exact hKc
    · rw [coe_compl, compl_compl, isIndepSet_compl]
      exact hK
    · rw [H.lapEigenvalues_compl (j := i) (by simp only [i]; omega), hcard]
      push_cast [Nat.cast_sub hcn.le]
      linarith
    · have := H.prefixSum_lapEigenvalues_compl_sub_sum_conjDegree (m := c') (j := n - c)
        (by omega)
      rw [hcard]
      linarith [hslack (r := c') (by omega) (by omega)]

/-- The split step of Bai's reduction: a split graph `H` with clique `K` whose other vertices have
degree at most `s`, violating the `(s + 1)`-th Grone–Merris inequality but not the `s`-th, yields a
split counterexample satisfying the hypotheses of Bai's lemma on split graphs. -/
private theorem exists_split_of_isClique (H : SimpleGraph V) [DecidableRel H.Adj]
    {K : Finset V} (hK : H.IsClique (K : Set V)) (hKc : H.IsIndepSet (K : Set V)ᶜ) {s : ℕ}
    (hout : ∀ v ∉ K, H.degree v ≤ s) (hin : ∀ v ∈ K, s + 1 ≤ H.degree v)
    (hprev : prefixSum s H.lapEigenvalues ≤ ∑ i ∈ range s, (H.conjDegree (i + 1) : ℝ))
    (hviol : ∑ i ∈ range (s + 1), (H.conjDegree (i + 1) : ℝ) <
      prefixSum (s + 1) H.lapEigenvalues) :
    ∃ (H' : SimpleGraph V) (_ : DecidableRel H'.Adj) (K' : Finset V) (i : Fin (Fintype.card V)),
      H'.IsClique (K' : Set V) ∧ H'.IsIndepSet (K' : Set V)ᶜ ∧ (i : ℕ) + 1 = #K' ∧
      #K' < Fintype.card V ∧
      ((#K' : ℝ) < H'.lapEigenvalues i ∨
        (H'.lapEigenvalues i = #K' ∧ ∀ v ∉ K', H'.degree v < #K')) ∧
      ∑ j ∈ range #K', (H'.conjDegree (j + 1) : ℝ) < prefixSum #K' H'.lapEigenvalues := by
  set c := #K with hc
  set n := Fintype.card V
  -- The inequality holds with equality from `t = n - 1` on, so `s + 1 < n - 1`.
  have hsn : s + 2 < n := by
    by_contra hsn
    have h1 := H.prefixSum_lapEigenvalues_of_card_le_add_one (t := s + 1) (by omega)
    have h2 := congrArg (Nat.cast : ℕ → ℝ) (H.sum_conjDegree_of_card_le_add_one (t := s + 1)
      (by omega))
    push_cast at h2
    linarith
  -- The vertices of degree at least `s + 1` are those of `K`, so `νₛ₊₁ > d*ₛ₊₁ = c`.
  have hconj : H.conjDegree (s + 1) = c := by
    rw [conjDegree_def]
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hv ↦ by_contra fun hvK ↦ by have := hout v hvK; omega, hin v⟩
  have hνs : (c : ℝ) < H.lapEigenvalues ⟨s, by omega⟩ := by
    rw [sum_range_succ, prefixSum_succ (by omega), hconj] at hviol
    linarith
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hcn : c < n := by
    by_contra hcn
    have := H.largestLapEigenvalue_le_card
    have := H.lapEigenvalues_le_largestLapEigenvalue ⟨s, by omega⟩
    have := (Nat.cast_le (α := ℝ)).2 (show n ≤ c by omega)
    linarith
  -- The independent set `Kᶜ` has degrees at most `c`, so `ν_{c+1} ≤ c` and hence `s + 1 ≤ c`.
  have hνc : H.lapEigenvalues ⟨c, hcn⟩ ≤ c := by
    refine IsIndepSet.lapEigenvalues_le (S := Kᶜ) (by rwa [coe_compl]) (fun v hv ↦ ?_)
      (by simp only [card_compl]; omega)
    have hsub : H.neighborFinset v ⊆ K := fun w hw ↦ by_contra fun hwK ↦
      hKc (by simpa using hv) (by simpa using hwK) (H.ne_of_adj ((H.mem_neighborFinset v w).1 hw))
        ((H.mem_neighborFinset v w).1 hw)
    exact_mod_cast (card_neighborFinset_eq_degree H v ▸ card_le_card hsub)
  have hsc : s + 1 ≤ c := by
    by_contra hsc
    have := H.lapEigenvalues_antitone (show (⟨c, hcn⟩ : Fin n) ≤ ⟨s, by omega⟩ from
      Fin.le_def.2 (by simp only; omega))
    linarith
  rcases hsc.lt_or_eq with hsc | hsc
  · exact exists_split_of_lt_lapEigenvalues H hK hKc hout hsc hcn hviol
  · refine ⟨H, inferInstance, K, ⟨s, by omega⟩, hK, hKc, by simp only; omega, hcn, Or.inl ?_, ?_⟩
    · exact hνs
    · rw [← hc, ← hsc]
      exact hviol

/-- Step 2 of Bai's reduction: a graph `G` violating the `t`-th Grone–Merris inequality, for
`t = s + 1`, with no edge between two vertices of degree at most `t`, becomes a split
counterexample when the vertices of degree at least `t` are joined into a clique `K`. If the
`s`-th inequality holds for every graph on `V`, the split step applies. -/
private theorem exists_split_of_adj_lt_degree (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ}
    (hlow : ∀ v w, G.Adj v w → G.degree v ≤ s + 1 → s + 1 < G.degree w)
    (hprev : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      prefixSum s H.lapEigenvalues ≤ ∑ i ∈ range s, (H.conjDegree (i + 1) : ℝ))
    (hviol : ∑ i ∈ range (s + 1), (G.conjDegree (i + 1) : ℝ) <
      prefixSum (s + 1) G.lapEigenvalues) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj) (K : Finset V) (i : Fin (Fintype.card V)),
      H.IsClique (K : Set V) ∧ H.IsIndepSet (K : Set V)ᶜ ∧ (i : ℕ) + 1 = #K ∧
      #K < Fintype.card V ∧
      ((#K : ℝ) < H.lapEigenvalues i ∨ (H.lapEigenvalues i = #K ∧ ∀ v ∉ K, H.degree v < #K)) ∧
      ∑ j ∈ range #K, (H.conjDegree (j + 1) : ℝ) < prefixSum #K H.lapEigenvalues := by
  classical
  set K : Finset V := {v | s + 1 ≤ G.degree v}
  let H := G ⊔ fromRel fun a b ↦ a ∈ K ∧ b ∈ K
  have hGH : G ≤ H := le_sup_left
  have hH :
      ∑ i ∈ range (s + 1), (H.conjDegree (i + 1) : ℝ) < prefixSum (s + 1) H.lapEigenvalues := by
    have := sum_conjDegree_sub_prefixSum_lapEigenvalues_le_of_le hGH (t := s + 1)
      fun v w hvw hG ↦ by
        simp only [H, sup_adj, fromRel_adj, hG, false_or] at hvw
        simpa [K] using hvw.2.elim And.left And.right
    linarith
  have hK : H.IsClique (K : Set V) := fun v hv w hw hvw ↦
    Or.inr ((fromRel_adj _ _ _).2 ⟨hvw, Or.inl ⟨hv, hw⟩⟩)
  -- Outside `K` the graph `H` has the edges of `G`, which avoid the vertices of degree `≤ t`.
  have hadj (v w : V) (hv : v ∉ K) : H.Adj v w ↔ G.Adj v w := by
    simp only [H, sup_adj, fromRel_adj]
    exact ⟨fun h ↦ h.elim id fun h ↦ (hv (h.2.elim And.left And.right)).elim, Or.inl⟩
  have hKc : H.IsIndepSet (K : Set V)ᶜ := fun v hv w hw _ hvw ↦ by
    have hv' : v ∉ K := hv
    have hw' : w ∉ K := hw
    simp only [K, mem_filter, mem_univ, true_and, not_le] at hv' hw'
    have := hlow v w ((hadj v w hv).1 hvw) hv'.le
    omega
  have hout (v : V) (hv : v ∉ K) : H.degree v ≤ s := by
    have : H.degree v = G.degree v := by
      simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, hadj v _ hv]
    simp only [K, mem_filter, mem_univ, true_and, not_le] at hv
    omega
  have hin (v : V) (hv : v ∈ K) : s + 1 ≤ H.degree v := by
    simp only [K, mem_filter, mem_univ, true_and] at hv
    exact hv.trans (degree_le_of_le hGH)
  exact exists_split_of_isClique H hK hKc hout hin (hprev H) hH

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Bai's reduction of the Grone–Merris inequality to split graphs** (Brouwer–Haemers, proof of
Theorem 3.11.2 from Lemma 3.11.3). If the `t`-th Grone–Merris inequality
`ν₁ + ⋯ + νₜ ≤ d*₁ + ⋯ + d*ₜ` fails for a graph `G` on `V`, then there is a split graph `H` on `V`,
with a clique `K` whose complement is independent and `0 < c = #K < n`, that violates the `c`-th
inequality and whose eigenvalue `ν_c` (at index `i`, `i + 1 = c`) exceeds `c`, or equals `c` while
every vertex outside `K` has degree less than `c`. -/
theorem exists_isClique_isIndepSet_compl_lt_prefixSum_lapEigenvalues {t : ℕ}
    (ht : ∑ i ∈ range t, (G.conjDegree (i + 1) : ℝ) < prefixSum t G.lapEigenvalues) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj) (K : Finset V) (i : Fin (Fintype.card V)),
      H.IsClique (K : Set V) ∧ H.IsIndepSet (K : Set V)ᶜ ∧ (i : ℕ) + 1 = #K ∧
      #K < Fintype.card V ∧
      ((#K : ℝ) < H.lapEigenvalues i ∨ (H.lapEigenvalues i = #K ∧ ∀ v ∉ K, H.degree v < #K)) ∧
      ∑ j ∈ range #K, (H.conjDegree (j + 1) : ℝ) < prefixSum #K H.lapEigenvalues := by
  classical
  by_contra hne
  -- Otherwise every graph on `V` satisfies every inequality: induction on `t`, then on the number
  -- of edges.
  suffices key : ∀ (t m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj], #G.edgeFinset = m →
      prefixSum t G.lapEigenvalues ≤ ∑ i ∈ range t, (G.conjDegree (i + 1) : ℝ) from
    (key t _ G rfl).not_gt ht
  intro t
  induction t using Nat.strong_induction_on with | _ t iht => ?_
  intro m
  induction m using Nat.strong_induction_on with | _ m ihm => ?_
  intro G _ hm
  by_contra hviol
  rw [not_le] at hviol
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := Nat.exists_eq_succ_of_ne_zero fun h ↦ by
    subst h
    simp at hviol
  -- Step 1: by minimality in the number of edges, no edge joins vertices of degree at most `t`.
  have hlow (v w : V) (hvw : G.Adj v w) (hv : G.degree v ≤ s + 1) : s + 1 < G.degree w := by
    by_contra hw
    let E := fromEdgeSet {s(v, w)}
    have hE : E ≤ G := fun a b hab ↦ by
      rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hab
      rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hvw, hvw.symm]
    have hslack := sum_conjDegree_sub_prefixSum_lapEigenvalues_sdiff_le (G := G) (H := E)
      (t := s + 1)
      fun a b _ hab ↦ by
        rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hab
        rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    -- `G \ E` has fewer edges, so it satisfies the inequality, and the slack of `G` is larger.
    refine hviol.not_ge (sub_nonneg.1 ((sub_nonneg.2 (ihm _ ?_ (G \ E) rfl)).trans hslack))
    · have hEvw : E.Adj v w := (fromEdgeSet_adj _).2 ⟨Set.mem_singleton _, hvw.ne⟩
      have hlt : G \ E < G := sdiff_lt hE fun h ↦ by rw [h] at hEvw; exact hEvw
      rw [← hm]
      -- The instance on the edge set of `G \ E` differs from the one of the ordering lemma.
      convert card_lt_card (edgeFinset_ssubset_edgeFinset.2 hlt) using 3
  -- Step 2: joining the vertices of degree at least `t` gives a split counterexample.
  exact hne (exists_split_of_adj_lt_degree G hlow (fun H _ ↦ iht s (by omega) _ H rfl) hviol)

end Reduction

end SimpleGraph

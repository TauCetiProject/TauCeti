/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Combinatorics.SimpleGraph.Degree
public import TauCeti.Analysis.InnerProductSpace.PointSpectrum
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Analysis.InnerProductSpace.Spectral.Trace
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.AddEdges
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Complement
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.IndepSet

/-!
# Bai's reduction of the Grone–Merris inequality to split graphs, and his lemma on them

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

* *Ky Fan's inequality* (`SimpleGraph.prefixSum_lapEigenvalues_sup_le`, proved with the other
  facts on adding edges): `∑_{i ≤ k} νᵢ(G ⊔ H) ≤ ∑_{i ≤ k} νᵢ(G) + ∑_{i ≤ k} νᵢ(H)`, and the prefix
  sums of a graph are at most `2 #E`
  (`SimpleGraph.prefixSum_lapEigenvalues_le_two_mul_card_edgeFinset`).
* *Step 1* (`SimpleGraph.sum_conjDegree_sub_prefixSum_lapEigenvalues_sdiff_le`): deleting edges
  whose ends have degree at most `t` lowers the right side by twice the number of deleted edges
  and the left side by at most as much, so the slack (right side minus left side) does not
  increase.
* *Step 2* (`SimpleGraph.sum_conjDegree_sub_prefixSum_lapEigenvalues_le_of_le`): adding edges
  between vertices of degree at least `t` keeps the right side and does not lower the left side,
  so the slack does not increase.
* *Step 3* (`SimpleGraph.IsIndepSet.lapEigenvalues_le`,
  `SimpleGraph.IsClique.card_le_lapEigenvalues`, proved in
  `TauCeti.Combinatorics.SimpleGraph.LapMatrix.IndepSet`): an independent set `S` whose degrees
  are at most `δ` forces `ν_{n - #S + 1} ≤ δ`, by Courant–Fischer on the vectors supported on
  `S`; a clique `K` forces `#K ≤ ν_{#K - 1}`, which is the same bound for the complement.
* *Step 4* (`SimpleGraph.prefixSum_lapEigenvalues_compl_sub_sum_conjDegree`): the `m`-th
  inequality for `G` is the `(n - 1 - m)`-th inequality for `Gᶜ`; both have the same slack.

A minimal counterexample, first in `t` and then in the number of edges, has no edge between
vertices of degree at most `t` by Step 1; Step 2 then makes the vertices of degree at least `t`
into a clique, giving a split counterexample with clique size `c = d*ₜ`. Minimality in `t` gives
`ν_t > c`, Step 3 gives `t ≤ c`, and the conjugate degrees are `c` between `t` and `c - 1`. Either
`ν_c ≥ c` and the split graph itself is the required counterexample, or `ν_c < c` and, by Step 4,
its complement, a split graph with clique `Kᶜ`, is.

*Bai's lemma on split graphs* (Brouwer–Haemers, Lemma 3.11.3) then concludes. Let `K` have `c`
vertices, an independent complement whose degrees are at most `δ < ν_c`, and let `W` be the span
of the Laplacian eigenvectors with eigenvalue above `δ`. The Laplacian form is at most `δ ‖x‖²`
on the vectors supported on `Kᶜ`, so the eigenvalues above `δ` are `ν₁, …, ν_c` and restriction to
`K` is an isomorphism from `W` onto `ℝ^K`: each `k ∈ K` has a vector `wₖ ∈ W` that is the indicator
of `k` on `K`. Then `ν₁ + ⋯ + ν_c`, the trace of `L` on `W`
(`LinearMap.IsSymmetric.trace_comp_eq_sum_eigenvalues`), is `∑_{k ∈ K} (L wₖ)_k`. As `W` is
orthogonal to the constant vector, the entries of `wₖ` outside `K` sum to `-1`; if they are all
nonpositive, then `(L wₖ)_k` is at most `min(c, d(k))` plus the number of neighbours of `k`
outside `K`, and summing gives the `c`-th inequality
(`SimpleGraph.prefixSum_lapEigenvalues_le_sum_conjDegree_of_isIndepSet_compl`). The sign
condition is Lemma 3.11.4 of Brouwer and Haemers, a continuity argument along the segment from
`H` to the complete split graph. Combined with the reduction, the Grone–Merris inequality is
thereby reduced to it: a counterexample yields a split graph whose space `W` contains a vector
that is nonnegative on `K` and positive somewhere outside `K`
(`SimpleGraph.exists_isClique_isIndepSet_compl_mem_pointSpectralSubspace_pos`).

## Main results

* `SimpleGraph.sum_conjDegree_sub_prefixSum_lapEigenvalues_sdiff_le`,
  `SimpleGraph.sum_conjDegree_sub_prefixSum_lapEigenvalues_le_of_le`: the Grone–Merris slack
  under deleting edges between vertices of small degree and adding edges between vertices of
  large degree.
* `SimpleGraph.prefixSum_lapEigenvalues_compl_sub_sum_conjDegree`: the Grone–Merris slack of the
  complement.
* `SimpleGraph.exists_isClique_isIndepSet_compl_lt_prefixSum_lapEigenvalues`: Bai's reduction to
  split graphs.
* `SimpleGraph.prefixSum_lapEigenvalues_le_sum_conjDegree_of_isIndepSet_compl`: Bai's lemma on
  split graphs, the `c`-th inequality from the sign condition on the top `c` eigenvectors.
* `SimpleGraph.exists_isClique_isIndepSet_compl_mem_pointSpectralSubspace_pos`: a counterexample
  to the Grone–Merris inequality yields a split graph violating the sign condition.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §3.11.2,
  the proof of Theorem 3.11.2 from Lemma 3.11.3 (Steps 1–4), pp. 60–61, and Lemma 3.11.3 with
  its proof from Lemma 3.11.4 (Steps 5 and 6), pp. 60–63.
* H. Bai, *The Grone–Merris conjecture*, Trans. Amer. Math. Soc. 363 (2011), 4463–4474.
* R. Grone and R. Merris, *The Laplacian spectrum of a graph II*, SIAM J. Discrete Math. 7 (1994),
  221–229.
-/

public section

open Finset Matrix TauCeti

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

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
  have hconj (q : ℕ) (hq1 : s + 1 ≤ q) (hq2 : q + 1 ≤ #K) : H.conjDegree q = #K :=
    H.conjDegree_eq_card (fun v hv ↦ by have := hK.card_sub_one_le_degree hv; omega)
      fun v hv ↦ by have := hout v hv; omega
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
  have hconj : H.conjDegree (s + 1) = c :=
    H.conjDegree_eq_card hin fun v hv ↦ Nat.lt_succ_of_le (hout v hv)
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
    have hKc' : H.IsIndepSet ((Kᶜ : Finset V) : Set V) := by rwa [coe_compl]
    exact_mod_cast compl_compl K ▸ hKc'.degree_le_card_compl hv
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
    let E := edge v w
    have hE : E ≤ G := (edge_le_iff G).2 (Or.inr hvw)
    have hslack := sum_conjDegree_sub_prefixSum_lapEigenvalues_sdiff_le (G := G) (H := E)
      (t := s + 1)
      fun a b _ hab ↦ by
        rcases (edge_adj ..).1 hab |>.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    -- `G \ E` has fewer edges, so it satisfies the inequality, and the slack of `G` is larger.
    refine hviol.not_ge (sub_nonneg.1 ((sub_nonneg.2 (ihm _ ?_ (G \ E) rfl)).trans hslack))
    · have hEvw : E.Adj v w := (edge_adj ..).2 ⟨Or.inl ⟨rfl, rfl⟩, hvw.ne⟩
      have hlt : G \ E < G := sdiff_lt hE fun h ↦ by rw [h] at hEvw; exact hEvw
      rw [← hm]
      -- The instance on the edge set of `G \ E` differs from the one of the ordering lemma.
      convert card_lt_card (edgeFinset_ssubset_edgeFinset.2 hlt) using 3
  -- Step 2: joining the vertices of degree at least `t` gives a split counterexample.
  exact hne (exists_split_of_adj_lt_degree G hlow (fun H _ ↦ iht s (by omega) _ H rfl) hviol)

end Reduction

section SplitGraph

variable {H : SimpleGraph V} [DecidableRel H.Adj]

/-- Edges between `K` and an independent complement, counted from both sides. -/
private theorem sum_card_filter_notMem_eq_sum_degree {K : Finset V}
    (hKc : H.IsIndepSet (K : Set V)ᶜ) :
    ∑ k ∈ K, #{v ∈ H.neighborFinset k | v ∉ K} = ∑ v ∈ Kᶜ, H.degree v := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := K) (t := Kᶜ) H.Adj
  simp only [bipartiteAbove, bipartiteBelow] at h
  convert h using 2 with k _ v hv
  · congr 1
    ext v
    simp [and_comm]
  · -- A vertex outside `K` has all its neighbours in `K`.
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext k
    simp only [mem_neighborFinset, mem_filter]
    refine ⟨fun h ↦ ⟨by_contra fun hk ↦ hKc (by simpa using hv) (by simpa using hk)
      (H.ne_of_adj h) h, h.symm⟩, fun h ↦ h.2.symm⟩

/-- The diagonal entry of the Laplacian on a vector that is the indicator of `k` on `K` and
nonpositive off `K`. -/
private theorem lapMatrix_mulVec_apply_le {K : Finset V} {k : V} (hk : k ∈ K) {x : V → ℝ}
    (hxK : ∀ j ∈ K, x j = if j = k then 1 else 0) (hxout : ∀ v ∉ K, x v ≤ 0)
    (hsum : (∃ v ∉ K, H.Adj k v) → ∑ v, x v = 0) :
    (H.lapMatrix ℝ *ᵥ x) k ≤
      ((min #K (H.degree k) + #{v ∈ H.neighborFinset k | v ∉ K} : ℕ) : ℝ) := by
  set Nout := {v ∈ H.neighborFinset k | v ∉ K}
  have hxk : x k = 1 := by simp [hxK k hk]
  -- The neighbours of `k` inside `K` carry `0`.
  have hsplit : ∑ v ∈ H.neighborFinset k, x v = ∑ v ∈ Nout, x v := by
    rw [← sum_filter_add_sum_filter_not (H.neighborFinset k) (· ∉ K), add_eq_left]
    refine sum_eq_zero fun v hv ↦ ?_
    simp only [mem_filter, mem_neighborFinset, not_not] at hv
    simp [hxK v hv.2, (H.ne_of_adj hv.1).symm]
  rw [lapMatrix_mulVec_apply, hxk, mul_one, hsplit]
  -- A neighbour of `k` lies in `K \ {k}` or in `Nout`.
  have hdeg : H.degree k ≤ (#K - 1) + #Nout := by
    rw [← card_neighborFinset_eq_degree, ← card_erase_of_mem hk]
    refine (card_le_card fun v hv ↦ ?_).trans (card_union_le _ _)
    by_cases hvK : v ∈ K
    · exact mem_union_left _ (mem_erase.2 ⟨(H.ne_of_adj ((H.mem_neighborFinset k v).1 hv)).symm,
        hvK⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hv, hvK⟩)
  have hK : 0 < #K := card_pos.2 ⟨k, hk⟩
  rcases Nout.eq_empty_or_nonempty with h0 | ⟨u, hu⟩
  · have hN : #Nout = 0 := by rw [h0, card_empty]
    have : H.degree k ≤ #K := by omega
    simp [h0, min_eq_right this]
  · simp only [Nout, mem_filter, mem_neighborFinset] at hu
    have hs := hsum ⟨u, hu.2, hu.1⟩
    rw [← sum_add_sum_compl K x, sum_eq_single_of_mem k hk fun j hj hjk ↦ by
      simp [hxK j hj, hjk], hxk] at hs
    have hle : ∑ v ∈ Kᶜ, x v ≤ ∑ v ∈ Nout, x v := by
      have := sum_le_sum_of_subset_of_nonneg (f := fun v ↦ -x v)
        (show Nout ⊆ Kᶜ from fun v hv ↦ mem_compl.2 (mem_filter.1 hv).2)
        fun v hv _ ↦ neg_nonneg.2 (hxout v (mem_compl.1 hv))
      simpa only [sum_neg_distrib, neg_le_neg_iff] using this
    have hnat : H.degree k + 1 ≤ min #K (H.degree k) + #Nout := by
      have := card_pos.2 (⟨u, mem_filter.2 ⟨(H.mem_neighborFinset k u).2 hu.1, hu.2⟩⟩ :
        Nout.Nonempty)
      omega
    have := (Nat.cast_le (α := ℝ)).2 hnat
    push_cast at this ⊢
    linarith

/-- If the complement of `K` is independent with degrees at most `δ`, a vector of the span `W` of
the Laplacian eigenvectors with eigenvalue above `δ` that vanishes on `K` is zero: the Laplacian
form exceeds `δ ‖x‖²` on `W ∖ {0}` and is at most `δ ‖x‖²` on the vectors supported on `Kᶜ`. -/
private theorem eq_zero_of_mem_pointSpectralSubspace {K : Finset V}
    (hKc : H.IsIndepSet (K : Set V)ᶜ) {δ : ℝ} (hout : ∀ v ∉ K, (H.degree v : ℝ) ≤ δ)
    {x : EuclideanSpace ℝ V}
    (hx : x ∈ Module.End.pointSpectralSubspace (toEuclideanLin (H.lapMatrix ℝ)) (Set.Ioi δ))
    (hxK : ∀ k ∈ K, x k = 0) : x = 0 := by
  set T := toEuclideanLin (H.lapMatrix ℝ)
  have hT : T.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr (H.isHermitian_lapMatrix ℝ)
  have hKc' : H.IsIndepSet ((Kᶜ : Finset V) : Set V) := by rwa [coe_compl]
  by_contra hx0
  -- The shift is written with `RCLike.ofReal`, the form of `pointSpectralSubspace_sub_smul_id`.
  set Tδ := T - (RCLike.ofReal δ : ℝ) • LinearMap.id
  have hTδ : Tδ.IsSymmetric := hT.sub (LinearMap.IsSymmetric.id.smul (by simp))
  have hx' : x ∈ Module.End.pointSpectralSubspace Tδ (Set.Ioi 0) := by
    rw [Module.End.pointSpectralSubspace_sub_smul_id]
    convert hx using 2
    ext μ
    simp
  have hpos := hTδ.re_inner_apply_self_pos_of_mem_pointSpectralSubspace le_rfl hx' hx0
  have hform := hKc'.dotProduct_mulVec_lapMatrix_le (fun v hv ↦ hout v (mem_compl.1 hv))
    (x := x.ofLp) fun v hv ↦ hxK v (by simpa using hv)
  have hTx := re_inner_toEuclideanLin_self_eq_re_star_dotProduct_mulVec (H.lapMatrix ℝ) x
  simp only [Tδ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
    inner_smul_left, RCLike.re_to_real, star_trivial, conj_trivial] at hpos hTx
  rw [EuclideanSpace.inner_eq_star_dotProduct x x, star_trivial, RCLike.ofReal_real_eq_id,
    id_eq] at hpos
  linarith

/-- If the complement of `K` is independent with degrees at most `δ < ν_{#K}`, the span `W` of the
Laplacian eigenvectors with eigenvalue above `δ` has, for each `k ∈ K`, a vector `w k` that is the
indicator of `k` on `K`, and the sum of the `#K` largest eigenvalues is
`∑_{k ∈ K} (L (w k))_k`: both are the trace of `L P`, for the projection `P` onto `W` along the
vectors supported on `Kᶜ`. -/
private theorem exists_sum_lapMatrix_mulVec_apply_eq_prefixSum {K : Finset V}
    (hKc : H.IsIndepSet (K : Set V)ᶜ) {δ : ℝ} (hout : ∀ v ∉ K, (H.degree v : ℝ) ≤ δ)
    {i : Fin (Fintype.card V)} (hi : (i : ℕ) + 1 = #K) (hδ : δ < H.lapEigenvalues i) :
    ∃ w : V → EuclideanSpace ℝ V,
      (∀ k, w k ∈ Module.End.pointSpectralSubspace (toEuclideanLin (H.lapMatrix ℝ)) (Set.Ioi δ)) ∧
      (∀ k ∈ K, ∀ j ∈ K, w k j = if j = k then 1 else 0) ∧
      ∑ k ∈ K, (H.lapMatrix ℝ *ᵥ (w k).ofLp) k = prefixSum #K H.lapEigenvalues := by
  classical
  set T := toEuclideanLin (H.lapMatrix ℝ)
  have hT : T.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr (H.isHermitian_lapMatrix ℝ)
  set W := Module.End.pointSpectralSubspace T (Set.Ioi δ)
  have hKc' : H.IsIndepSet ((Kᶜ : Finset V) : Set V) := by rwa [coe_compl]
  -- The eigenvalues above `δ` are the first `#K` ones.
  have hcut (j : Fin (Fintype.card V)) : δ < H.lapEigenvalues j ↔ (j : ℕ) < #K := by
    refine ⟨fun h ↦ ?_, fun h ↦ hδ.trans_le (H.lapEigenvalues_antitone (Fin.le_def.2 (by omega)))⟩
    by_contra hj
    have := hKc'.lapEigenvalues_le (fun v hv ↦ hout v (mem_compl.1 hv)) (i := j)
      (by rw [card_compl]; omega)
    linarith
  have hμ : hT.eigenvalues finrank_euclideanSpace = H.lapEigenvalues := by
    rw [lapEigenvalues_def, (H.isHermitian_lapMatrix ℝ).eigenvalues₀_eq_eigenvalues]
  -- Restriction to `K` is injective on `W`, and `dim W = #K`, so it is an isomorphism onto
  -- `K → ℝ`.
  let ρ : EuclideanSpace ℝ V →ₗ[ℝ] (K → ℝ) :=
    LinearMap.pi fun k : K ↦ (EuclideanSpace.proj (k : V) : EuclideanSpace ℝ V →L[ℝ] ℝ)
  have hρ (x : EuclideanSpace ℝ V) (k : K) : ρ x k = x k := rfl
  have hRinj : Function.Injective (ρ ∘ₗ W.subtype) :=
    (injective_iff_map_eq_zero _).2 fun x hx ↦ Subtype.ext <|
      eq_zero_of_mem_pointSpectralSubspace hKc hout x.property fun k hk ↦ congrFun hx ⟨k, hk⟩
  have hdim : Module.finrank ℝ W = Module.finrank ℝ (K → ℝ) := by
    rw [hT.finrank_pointSpectralSubspace finrank_euclideanSpace, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, hμ]
    simp only [Set.mem_Ioi, hcut]
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Fin.card_filter_val_lt,
      min_eq_right (card_le_univ K)]
  let e := (ρ ∘ₗ W.subtype).linearEquivOfInjective hRinj hdim
  -- The projection onto `W` along the vectors supported on `Kᶜ`.
  let P : Module.End ℝ (EuclideanSpace ℝ V) := W.subtype ∘ₗ e.symm.toLinearMap ∘ₗ ρ
  have hPmem (x : EuclideanSpace ℝ V) : P x ∈ W := (e.symm (ρ x)).property
  have hρP (x : EuclideanSpace ℝ V) : ρ (P x) = ρ x := e.apply_symm_apply (ρ x)
  have hP (x : EuclideanSpace ℝ V) (hx : x ∈ W) : P x = x := by
    have : e.symm (ρ x) = ⟨x, hx⟩ := e.symm_apply_eq.2 rfl
    simp [P, this]
  set b := EuclideanSpace.basisFun V ℝ
  refine ⟨fun k ↦ P (b k), fun k ↦ hPmem _, fun k _ j hj ↦ ?_, ?_⟩
  · rw [← hρ _ ⟨j, hj⟩, hρP, hρ, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  -- In the eigenbasis, `tr (T ∘ P)` is the sum of the eigenvalues above `δ`; in the standard
  -- basis, it is the sum of the diagonal entries of `T ∘ P` at `k ∈ K`, since `P` kills the
  -- basis vectors outside `K`.
  have htrace := hT.trace_comp_eq_sum_eigenvalues finrank_euclideanSpace hPmem hP
  simp only [hμ, RCLike.ofReal_real_eq_id, id_eq] at htrace
  have hpre : LinearMap.trace ℝ _ (T ∘ₗ P) = prefixSum #K H.lapEigenvalues := by
    rw [htrace, prefixSum_def]
    exact sum_congr (filter_congr fun j _ ↦ by rw [Set.mem_Ioi, hcut]) fun _ _ ↦ rfl
  rw [← hpre, LinearMap.trace_eq_sum_inner _ b, ← sum_add_sum_compl K, add_eq_left.2]
  · exact sum_congr rfl fun k _ ↦ by rw [EuclideanSpace.basisFun_inner]; rfl
  refine sum_eq_zero fun v hv ↦ ?_
  have hz : ρ (b v) = 0 := funext fun k ↦ by
    have hkv : (k : V) ≠ v := fun h ↦ mem_compl.1 hv (h ▸ k.property)
    simp [hρ, b, hkv]
  simp [P, hz]

/-- **Bai's lemma on split graphs, from the sign of the top eigenvectors** (Brouwer–Haemers,
Lemma 3.11.3 from Lemma 3.11.4). Let `K` be a set of `c` vertices of `H` whose complement is
independent, with every vertex outside `K` of degree at most `δ < ν_c` (at index `i`,
`i + 1 = c`). Suppose that the span `W` of the Laplacian eigenvectors with eigenvalue above `δ`
sends sign patterns across: every vector of `W` that is nonnegative on `K` is nonpositive outside
`K`. Then the `c`-th Grone–Merris inequality `ν₁ + ⋯ + ν_c ≤ d*₁ + ⋯ + d*_c` holds.

The eigenvalues above `δ` are exactly `ν₁, …, ν_c`, and `W` is the graph of a matrix `X` over the
coordinates in `K`. The trace of `L` on `W`, computed in the basis `wₖ = eₖ + X eₖ`, is
`∑_{k ∈ K} (L wₖ)_k`; since `W` is orthogonal to the constant vector and `X ≤ 0`, each term is at
most `min(c, d(k))` plus the number of neighbours of `k` outside `K`. -/
theorem prefixSum_lapEigenvalues_le_sum_conjDegree_of_isIndepSet_compl {K : Finset V}
    (hKc : H.IsIndepSet (K : Set V)ᶜ) {δ : ℝ} (hout : ∀ v ∉ K, (H.degree v : ℝ) ≤ δ)
    {i : Fin (Fintype.card V)} (hi : (i : ℕ) + 1 = #K) (hδ : δ < H.lapEigenvalues i)
    (hsign : ∀ w ∈ Module.End.pointSpectralSubspace (toEuclideanLin (H.lapMatrix ℝ)) (Set.Ioi δ),
      (∀ k ∈ K, 0 ≤ w k) → ∀ v ∉ K, w v ≤ 0) :
    prefixSum #K H.lapEigenvalues ≤ ∑ j ∈ range #K, (H.conjDegree (j + 1) : ℝ) := by
  set T := toEuclideanLin (H.lapMatrix ℝ)
  have hT : T.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr (H.isHermitian_lapMatrix ℝ)
  have hKc' : H.IsIndepSet ((Kᶜ : Finset V) : Set V) := by rwa [coe_compl]
  obtain ⟨w, hwW, hwK, hsum⟩ := exists_sum_lapMatrix_mulVec_apply_eq_prefixSum hKc hout hi hδ
  -- Each `w k` is the indicator of `k` on `K` and, by the sign condition, nonpositive off `K`.
  have hw (k : V) (hk : k ∈ K) :
      (H.lapMatrix ℝ *ᵥ (w k).ofLp) k ≤
        ((min #K (H.degree k) + #{v ∈ H.neighborFinset k | v ∉ K} : ℕ) : ℝ) := by
    refine lapMatrix_mulVec_apply_le hk (hwK k hk) (hsign _ (hwW k) fun j hj ↦ ?_)
      fun ⟨u, hu, _⟩ ↦ ?_
    · rw [hwK k hk j hj]
      split_ifs <;> norm_num
    -- Here `δ ≥ 0`, so `W` is orthogonal to the kernel of `L`, which contains the constant vector.
    have hδ0 : 0 ≤ δ := (Nat.cast_nonneg _).trans (hout u hu)
    have hone : WithLp.toLp 2 (1 : V → ℝ) ∈ Module.End.pointSpectralSubspace T {0} := by
      rw [Module.End.pointSpectralSubspace_singleton, Module.End.mem_eigenspace_iff]
      simpa [T, Matrix.toLpLin_apply] using H.lapMatrix_mulVec_one_eq_zero (R := ℝ)
    have := (hT.isOrtho_pointSpectralSubspace (Set.disjoint_singleton_left.2
      (Set.notMem_Ioi.2 hδ0))).inner_eq hone (hwW k)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    simpa [dotProduct] using this
  -- Summing, the bounds add up to `∑ₓ min(#K, d(x))`, as the vertices outside `K` have degree at
  -- most `#K`.
  have hconj : ∑ j ∈ range #K, H.conjDegree (j + 1) =
      ∑ k ∈ K, (min #K (H.degree k) + #{v ∈ H.neighborFinset k | v ∉ K}) := by
    rw [sum_conjDegree_eq_sum_min, ← sum_add_sum_compl K, sum_add_distrib,
      sum_card_filter_notMem_eq_sum_degree hKc]
    exact congrArg _ (sum_congr rfl fun v hv ↦
      min_eq_right (compl_compl K ▸ hKc'.degree_le_card_compl hv))
  rw [← hsum]
  calc _ ≤ ∑ k ∈ K, ((min #K (H.degree k) + #{v ∈ H.neighborFinset k | v ∉ K} : ℕ) : ℝ) :=
        sum_le_sum hw
    _ = ∑ j ∈ range #K, (H.conjDegree (j + 1) : ℝ) := by exact_mod_cast hconj.symm

end SplitGraph

/-- **Bai's proof of the Grone–Merris inequality, up to the sign of the top eigenvectors of split
graphs.** If the `t`-th Grone–Merris inequality `ν₁ + ⋯ + νₜ ≤ d*₁ + ⋯ + d*ₜ` fails for a graph `G`
on `V`, then there are a split graph `H` on `V`, with a clique `K` whose complement is
independent, an index `i` with `i + 1 = #K = c`, and `δ` with every vertex outside `K` of degree at
most `δ < ν_c`, such that the span `W` of the eigenvectors of the Laplacian of `H` with eigenvalue
above `δ` contains a vector that is nonnegative on `K` and positive at some vertex outside `K`.
Brouwer and Haemers (Lemma 3.11.4) show that no such vector exists, which proves the inequality. -/
theorem exists_isClique_isIndepSet_compl_mem_pointSpectralSubspace_pos (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ}
    (ht : ∑ i ∈ range t, (G.conjDegree (i + 1) : ℝ) < prefixSum t G.lapEigenvalues) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj) (K : Finset V) (i : Fin (Fintype.card V))
      (δ : ℝ), H.IsClique (K : Set V) ∧ H.IsIndepSet (K : Set V)ᶜ ∧ (i : ℕ) + 1 = #K ∧
      (∀ v ∉ K, (H.degree v : ℝ) ≤ δ) ∧ δ < H.lapEigenvalues i ∧
      ∃ w ∈ Module.End.pointSpectralSubspace (toEuclideanLin (H.lapMatrix ℝ)) (Set.Ioi δ),
        (∀ k ∈ K, 0 ≤ w k) ∧ ∃ v ∉ K, 0 < w v := by
  obtain ⟨H, _, K, i, hK, hKc, hi, -, hν, hviol⟩ :=
    G.exists_isClique_isIndepSet_compl_lt_prefixSum_lapEigenvalues ht
  have hKc' : H.IsIndepSet ((Kᶜ : Finset V) : Set V) := by rwa [coe_compl]
  -- Take `δ = c` if `ν_c > c`, and `δ = c - 1` if `ν_c = c` and the degrees outside `K` are
  -- below `c`.
  obtain ⟨δ, hout, hδ⟩ : ∃ δ : ℝ, (∀ v ∉ K, (H.degree v : ℝ) ≤ δ) ∧ δ < H.lapEigenvalues i := by
    rcases hν with hν | ⟨hν, hdeg⟩
    · exact ⟨#K, fun v hv ↦ by
        exact_mod_cast compl_compl K ▸ hKc'.degree_le_card_compl (mem_compl.2 hv), hν⟩
    · refine ⟨#K - 1, fun v hv ↦ ?_, by linarith⟩
      have : (H.degree v : ℝ) + 1 ≤ #K := by exact_mod_cast hdeg v hv
      linarith
  refine ⟨H, inferInstance, K, i, δ, hK, hKc, hi, hout, hδ, ?_⟩
  by_contra hne
  simp only [not_exists, not_and, not_lt] at hne
  exact hviol.not_ge (prefixSum_lapEigenvalues_le_sum_conjDegree_of_isIndepSet_compl hKc hout hi
    hδ hne)

end SimpleGraph

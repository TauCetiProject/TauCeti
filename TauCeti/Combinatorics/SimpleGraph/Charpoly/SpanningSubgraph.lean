/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Copy
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Charpoly

/-!
# Characteristic polynomials of a graph and a spanning subgraph beyond the index

Write `χ_G(x) = det(x I - A)` for the real characteristic polynomial of the adjacency matrix of a
finite simple graph `G`, and `θ₁(G)` for its index, the largest adjacency eigenvalue. Since
`χ_G = ∏_θ (X - θ)` over the adjacency spectrum, `χ_G` vanishes at `θ₁(G)` and is nonnegative,
indeed positive, beyond it.

If `H ≤ G` is a spanning subgraph on the same vertex type, then `χ_H(x) ≥ χ_G(x)` for every
`x ≥ θ₁(G)`, and the difference `χ_H - χ_G` is nondecreasing on `[θ₁(G), ∞)`. If moreover `G` is
connected and `H < G`, the inequality is strict. These comparisons are what the grafting of
pendant paths rests on: there the difference of two characteristic polynomials reduces, through
the pendant-vertex recursion, to `χ_H - χ_G` for a proper spanning subgraph `H` of a connected
graph `G`.

## Main results

* `SimpleGraph.eval_charpoly_adjMatrix_largestEigenvalue`: `χ_G(θ₁(G)) = 0`.
* `SimpleGraph.eval_charpoly_adjMatrix_nonneg`, `SimpleGraph.eval_charpoly_adjMatrix_pos`:
  `χ_G(x) ≥ 0` for `x ≥ θ₁(G)`, and `χ_G(x) > 0` for `x > θ₁(G)`.
* `SimpleGraph.monotoneOn_eval_charpoly_adjMatrix_sub`: for `H ≤ G`, `x ↦ χ_H(x) - χ_G(x)` is
  monotone on `[θ₁(G), ∞)`.
* `SimpleGraph.eval_charpoly_adjMatrix_le`: for `H ≤ G` and `x ≥ θ₁(G)`, `χ_G(x) ≤ χ_H(x)`.
* `SimpleGraph.Connected.eval_charpoly_adjMatrix_lt`: for connected `G`, `H < G` and
  `x ≥ θ₁(G)`, `χ_G(x) < χ_H(x)`.

## Implementation notes

The weak inequality is proved by strong induction on the number of vertices, for all graphs at
once. By `SimpleGraph.derivative_charpoly_adjMatrix`, the derivative of `χ_H - χ_G` is
`∑_v (χ_{H - v} - χ_{G - v})`, where `G - v` is the graph induced on `{v}ᶜ`. Every adjacency
eigenvalue of `G - v` is at most `θ₁(G)` by interlacing, and `H - v ≤ G - v`, so by induction each
summand is nonnegative on `[θ₁(G), ∞)` and the difference is monotone there. At `θ₁(G)` it equals
`χ_H(θ₁(G)) ≥ 0`, since `θ₁(H) ≤ θ₁(G)`. The induction runs under the hypothesis that `x` bounds
every adjacency eigenvalue of `G`, which also covers the empty vertex type of `G - v` for a single
vertex `v`. In the strict case, `θ₁(H) < θ₁(G)` by strict monotonicity of the index
(`SimpleGraph.Copy.largestEigenvalue_le`), so `χ_H(θ₁(G)) > 0`.

## References

* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  LMS Student Texts 75, Cambridge University Press (2010), Lemma 8.1.19, pp. 237–238.
-/

public section

open Finset Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

section Sign

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The characteristic polynomial of the adjacency matrix vanishes at the index. -/
@[simp]
theorem eval_charpoly_adjMatrix_largestEigenvalue [Nonempty V] :
    (G.adjMatrix ℝ).charpoly.eval G.largestEigenvalue = 0 := by
  have h := G.largestEigenvalue_mem_adjSpectrum
  rw [adjSpectrum_eq_roots_charpoly] at h
  exact isRoot_of_mem_roots h

/-- The characteristic polynomial of the adjacency matrix is nonnegative on `[θ₁(G), ∞)`. -/
theorem eval_charpoly_adjMatrix_nonneg [Nonempty V] {x : ℝ} (hx : G.largestEigenvalue ≤ x) :
    0 ≤ (G.adjMatrix ℝ).charpoly.eval x := by
  rw [charpoly_adjMatrix_eq_prod, eval_multiset_prod, Multiset.map_map]
  refine Multiset.prod_nonneg fun y hy ↦ ?_
  obtain ⟨θ, hθ, rfl⟩ := Multiset.mem_map.1 hy
  simpa using (G.le_largestEigenvalue_of_mem_adjSpectrum hθ).trans hx

/-- The characteristic polynomial of the adjacency matrix is positive on `(θ₁(G), ∞)`. -/
theorem eval_charpoly_adjMatrix_pos [Nonempty V] {x : ℝ} (hx : G.largestEigenvalue < x) :
    0 < (G.adjMatrix ℝ).charpoly.eval x := by
  rw [charpoly_adjMatrix_eq_prod, eval_multiset_prod, Multiset.map_map]
  refine Multiset.prod_pos fun y hy ↦ ?_
  obtain ⟨θ, hθ, rfl⟩ := Multiset.mem_map.1 hy
  simpa using (G.le_largestEigenvalue_of_mem_adjSpectrum hθ).trans_lt hx

end Sign

variable {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Every adjacency eigenvalue of a vertex-deleted graph `G - v` is at most `θ₁(G)`. -/
private theorem le_largestEigenvalue_of_mem_adjSpectrum_induce [Nonempty V] (v : V) {θ : ℝ}
    (hθ : θ ∈ (G.induce ({v}ᶜ : Set V)).adjSpectrum) : θ ≤ G.largestEigenvalue := by
  rw [adjSpectrum_def] at hθ
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hθ
  exact ((Embedding.induce _).adjEigenvalues_le i).trans (G.adjEigenvalues_le_largestEigenvalue _)

/-- If every vertex-deleted pair `H - v ≤ G - v` satisfies the spanning-subgraph inequality on
`[θ₁(G), ∞)`, then `χ_H - χ_G` is monotone there: its derivative is the sum of the differences
for the vertex-deleted graphs. -/
private theorem monotoneOn_eval_charpoly_adjMatrix_sub_of_induce [Nonempty V]
    (h : ∀ v t, G.largestEigenvalue ≤ t →
      ((G.induce ({v}ᶜ : Set V)).adjMatrix ℝ).charpoly.eval t ≤
        ((H.induce ({v}ᶜ : Set V)).adjMatrix ℝ).charpoly.eval t) :
    MonotoneOn (fun t ↦ (H.adjMatrix ℝ).charpoly.eval t - (G.adjMatrix ℝ).charpoly.eval t)
      (Set.Ici G.largestEigenvalue) := by
  set p : ℝ[X] := (H.adjMatrix ℝ).charpoly - (G.adjMatrix ℝ).charpoly
  have hp : (fun t ↦ (H.adjMatrix ℝ).charpoly.eval t - (G.adjMatrix ℝ).charpoly.eval t) =
      fun t ↦ p.eval t :=
    funext fun t ↦ (eval_sub _ _ t).symm
  rw [hp]
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) (Polynomial.differentiableOn p).continuousOn
    (Polynomial.differentiableOn p) fun t ht ↦ ?_
  rw [interior_Ici] at ht
  rw [Polynomial.deriv, derivative_sub, derivative_charpoly_adjMatrix,
    derivative_charpoly_adjMatrix, ← sum_sub_distrib, eval_finsetSum]
  exact sum_nonneg fun v _ ↦ by simpa [sub_nonneg] using h v t (le_of_lt ht)

/-- The spanning-subgraph inequality at every point bounding the adjacency spectrum of `G`,
including on the empty vertex type, by strong induction on the number of vertices. -/
private theorem eval_charpoly_adjMatrix_le_of_forall_le (hHG : H ≤ G) {x : ℝ}
    (hx : ∀ θ ∈ G.adjSpectrum, θ ≤ x) :
    (G.adjMatrix ℝ).charpoly.eval x ≤ (H.adjMatrix ℝ).charpoly.eval x := by
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V G H x with
  | _ n ih =>
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [charpoly_isEmpty]
  have ha : G.largestEigenvalue ≤ x := hx _ G.largestEigenvalue_mem_adjSpectrum
  -- The vertex-deleted graphs satisfy the inequality on `[θ₁(G), ∞)` by induction.
  have hmono := monotoneOn_eval_charpoly_adjMatrix_sub_of_induce (H := H) fun v t ht ↦ by
    refine ih _ ?_ (show H.induce ({v}ᶜ : Set V) ≤ G.induce ({v}ᶜ : Set V) from
      fun _ _ hab ↦ hHG hab) ?_ rfl
    · rw [← hn, Fintype.card_compl_set, Set.card_singleton]
      exact Nat.sub_one_lt Fintype.card_ne_zero
    · exact fun θ hθ ↦ (le_largestEigenvalue_of_mem_adjSpectrum_induce v hθ).trans ht
  have h := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ha) ha
  have hH := H.eval_charpoly_adjMatrix_nonneg (largestEigenvalue_mono hHG)
  simp only [eval_charpoly_adjMatrix_largestEigenvalue, sub_zero] at h
  linarith

/-- **Spanning subgraphs, weak form.** If `H ≤ G` on a nonempty vertex type, then
`χ_G(x) ≤ χ_H(x)` for every real `x ≥ θ₁(G)` (Cvetković–Rowlinson–Simić, Lemma 8.1.19). -/
theorem eval_charpoly_adjMatrix_le [Nonempty V] (hHG : H ≤ G) {x : ℝ}
    (hx : G.largestEigenvalue ≤ x) :
    (G.adjMatrix ℝ).charpoly.eval x ≤ (H.adjMatrix ℝ).charpoly.eval x :=
  eval_charpoly_adjMatrix_le_of_forall_le hHG fun _ hθ ↦
    (G.le_largestEigenvalue_of_mem_adjSpectrum hθ).trans hx

/-- For a spanning subgraph `H ≤ G` on a nonempty vertex type, the difference
`x ↦ χ_H(x) - χ_G(x)` of characteristic polynomials is monotone on `[θ₁(G), ∞)`. -/
theorem monotoneOn_eval_charpoly_adjMatrix_sub [Nonempty V] (hHG : H ≤ G) :
    MonotoneOn (fun t ↦ (H.adjMatrix ℝ).charpoly.eval t - (G.adjMatrix ℝ).charpoly.eval t)
      (Set.Ici G.largestEigenvalue) :=
  monotoneOn_eval_charpoly_adjMatrix_sub_of_induce fun _ _ ht ↦
    eval_charpoly_adjMatrix_le_of_forall_le (G := G.induce _) (H := H.induce _)
      (fun _ _ hab ↦ hHG hab) fun _ hθ ↦
      (le_largestEigenvalue_of_mem_adjSpectrum_induce _ hθ).trans ht

/-- **Spanning subgraphs, strict form.** If `G` is connected and `H < G` is a proper spanning
subgraph, then `χ_G(x) < χ_H(x)` for every real `x ≥ θ₁(G)` (Cvetković–Rowlinson–Simić,
Lemma 8.1.19). -/
theorem Connected.eval_charpoly_adjMatrix_lt [Nonempty V] (hG : G.Connected) (hHG : H < G)
    {x : ℝ} (hx : G.largestEigenvalue ≤ x) :
    (G.adjMatrix ℝ).charpoly.eval x < (H.adjMatrix ℝ).charpoly.eval x := by
  have hlt : H.largestEigenvalue < G.largestEigenvalue :=
    (Copy.ofLE H G hHG.le).largestEigenvalue_le.2 hG
      (Or.inr (card_lt_card (edgeFinset_ssubset_edgeFinset.2 hHG)))
  have h := monotoneOn_eval_charpoly_adjMatrix_sub hHG.le (Set.mem_Ici.2 le_rfl)
    (Set.mem_Ici.2 hx) hx
  have hH := H.eval_charpoly_adjMatrix_pos hlt
  simp only [eval_charpoly_adjMatrix_largestEigenvalue, sub_zero] at h
  linarith

end SimpleGraph

/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.PerronFrobenius
public import TauCeti.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Data.Matrix.DotProduct

/-!
# Monotonicity of the index under copies

If `H` is a subgraph of `G` up to an injective homomorphism (a `SimpleGraph.Copy H G`, possibly
on a smaller vertex type), then `θ₁(H) ≤ θ₁(G)`. If moreover `G` is connected and the copy misses
a vertex or an edge, the inequality is strict. On a single vertex type the weak inequality is
`SimpleGraph.largestEigenvalue_mono`.

## Main statements

* `SimpleGraph.Copy.largestEigenvalue_le`: `θ₁(H) ≤ θ₁(G)` for a copy of `H` in `G`, strictly
  when `G` is connected and has more vertices or more edges than `H`.
* `SimpleGraph.largestEigenvalue_cycleGraph`: a cycle of length `n ≥ 3` has index `2`.
* `SimpleGraph.isAcyclic_of_largestEigenvalue_lt_two`: a graph with index below `2` is acyclic,
  since a cycle in it would be a copy of a cycle graph.

## Implementation notes

A nonnegative eigenvector `x` of `θ₁(H)`
(`SimpleGraph.exists_nonneg_mulVec_eq_largestEigenvalue_smul`) extended by zero along the copy
is a test vector `y` for the Rayleigh bound of `G`; since `x ≥ 0` and every edge of `H` maps to
an edge of `G`, `θ₁(H) ‖x‖² ≤ ⟪y, A_G y⟫ ≤ θ₁(G) ‖x‖²`. If the two indices agree, `y` attains the
Rayleigh bound, so it is an eigenvector of `θ₁(G)`; for connected `G` it is then strictly
positive (`SimpleGraph.Connected.eigenvalue_eq_of_nonneg`). Positivity forces the copy to be
surjective, and comparing the two eigenvector equations row by row
(`SimpleGraph.Copy.adjMatrix_mulVec_lt_extend`) forces it to reflect adjacency, hence it is an
isomorphism, which has the same numbers of vertices and edges.

## References

* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  LMS Student Texts 75, Cambridge University Press (2010), Propositions 1.3.9–1.3.10, p. 17.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012),
  Proposition 3.1.1, p. 33.
-/

public section

open Matrix Function Finset

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- **Monotonicity of the index.** A copy of `H` in `G` has index at most that of `G`; if `G` is
connected and the copy misses a vertex or an edge, the inequality is strict (Cvetković–Rowlinson–
Simić, Propositions 1.3.9–1.3.10; Brouwer–Haemers, Proposition 3.1.1). -/
theorem Copy.largestEigenvalue_le [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] [Nonempty V] [Nonempty W] (f : Copy H G) :
    H.largestEigenvalue ≤ G.largestEigenvalue ∧
      (G.Connected → (Fintype.card W < Fintype.card V ∨
          #H.edgeFinset < #G.edgeFinset) →
        H.largestEigenvalue < G.largestEigenvalue) := by
  obtain ⟨x, hx0, hxne, hAx⟩ := H.exists_nonneg_mulVec_eq_largestEigenvalue_smul
  have hf : Injective (f : W → V) := f.injective
  have hyx (a : W) : extend f x 0 (f a) = x a := hf.extend_apply _ _ a
  have hy0 : 0 ≤ extend f x 0 := extend_nonneg hx0 le_rfl
  have hyy : extend f x 0 ⬝ᵥ extend f x 0 = x ⬝ᵥ x := by
    rw [extend_zero_dotProduct hf, extend_comp hf]
  -- The quadratic form of `G` at the extension only sees the rows of the image.
  have hle : x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x) ≤ extend f x 0 ⬝ᵥ (G.adjMatrix ℝ *ᵥ extend f x 0) := by
    rw [extend_zero_dotProduct hf]
    exact dotProduct_le_dotProduct_of_nonneg_left (f.adjMatrix_mulVec_le_extend hx0) hx0
  have hxx : 0 < x ⬝ᵥ x :=
    (dotProduct_self_nonneg x).lt_of_ne' (dotProduct_self_eq_zero.not.mpr hxne)
  have hH : x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x) = H.largestEigenvalue * (x ⬝ᵥ x) := by
    rw [hAx, dotProduct_smul, smul_eq_mul]
  have hG := G.dotProduct_mulVec_adjMatrix_le (extend f x 0)
  rw [hyy] at hG
  have hweak : H.largestEigenvalue ≤ G.largestEigenvalue :=
    le_of_mul_le_mul_right (by linarith) hxx
  refine ⟨hweak, fun hconn hcard => lt_of_le_of_ne hweak fun hθ => ?_⟩
  have hAy : G.adjMatrix ℝ *ᵥ extend f x 0 = G.largestEigenvalue • extend f x 0 :=
    (G.dotProduct_mulVec_adjMatrix_eq_largestEigenvalue_mul_iff _).mp
      (by rw [hyy]; rw [hθ] at hH; linarith)
  have hyne : extend f x 0 ≠ 0 := fun h =>
    hxne (extend_injective hf (0 : V → ℝ) (h.trans (extend_const f (0 : ℝ)).symm))
  have hpos := (hconn.eigenvalue_eq_of_nonneg hy0 hyne hAy).2
  have hs : Surjective f := fun v => by
    by_contra hv
    have := hpos v
    rw [extend_apply' _ _ _ hv] at this
    exact lt_irrefl _ this
  -- The two eigenvector equations give equal rows at `a` and `f a`, so no edge is missed.
  have hadj (a b : W) (h : G.Adj (f a) (f b)) : H.Adj a b := by
    by_contra hH'
    have hrow := f.adjMatrix_mulVec_lt_extend hx0 h hH' (hyx b ▸ hpos (f b))
    rw [congrFun hAx a, congrFun hAy (f a), Pi.smul_apply, Pi.smul_apply, hyx, hθ] at hrow
    exact lt_irrefl _ hrow
  let e : H ≃g G := RelIso.ofBijective f ⟨hf, hs⟩ fun a b => ⟨hadj a b, f.toHom.map_adj⟩
  rcases hcard with hc | hc
  · exact hc.ne e.card_eq
  · exact hc.ne e.card_edgeFinset_eq

/-- **A cycle has index `2`.** The cycle graph on `n ≥ 3` vertices is `2`-regular, so its largest
adjacency eigenvalue is `2`. -/
theorem largestEigenvalue_cycleGraph {n : ℕ} (hn : 3 ≤ n) [Nonempty (Fin n)] :
    (cycleGraph n).largestEigenvalue = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hreg : (cycleGraph (m + 3)).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
  exact hreg.largestEigenvalue_eq

/-- **A graph with index below `2` is acyclic**: a cycle of length `n ≥ 3` in `G` is a copy of the
cycle graph on `n` vertices, whose index `2` is at most that of `G`. -/
theorem isAcyclic_of_largestEigenvalue_lt_two [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Nonempty V] (h : G.largestEigenvalue < 2) : G.IsAcyclic := by
  rw [isAcyclic_iff_free_cycleGraph]
  rintro n hn ⟨f⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact h.not_ge (largestEigenvalue_cycleGraph hn ▸ f.largestEigenvalue_le.1)

end SimpleGraph

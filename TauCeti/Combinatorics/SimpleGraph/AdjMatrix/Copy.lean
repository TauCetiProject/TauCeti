/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.PerronFrobenius
public import TauCeti.Combinatorics.SimpleGraph.Copy

/-!
# Monotonicity of the index under copies

If `H` is a subgraph of `G` up to an injective homomorphism (a `SimpleGraph.Copy H G`, possibly
on a smaller vertex type), then `θ₁(H) ≤ θ₁(G)`. If moreover `G` is connected and the copy misses
a vertex or an edge, the inequality is strict. On a single vertex type the weak inequality is
`SimpleGraph.largestEigenvalue_mono`.

## Main statements

* `SimpleGraph.Copy.largestEigenvalue_le`: `θ₁(H) ≤ θ₁(G)` for a copy of `H` in `G`, strictly
  when `G` is connected and has more vertices or more edges than `H`.
* `SimpleGraph.Copy.adjMatrix_mulVec_le_extend`, `SimpleGraph.Copy.adjMatrix_mulVec_lt_extend`:
  along a copy, a row of `A_H` at a nonnegative vector is at most the row of `A_G` at its
  extension by zero, strictly at `a` when the copy misses an edge `a b` with positive weight at `b`.

## Implementation notes

A nonnegative eigenvector `x` of `θ₁(H)`
(`SimpleGraph.exists_nonneg_mulVec_eq_largestEigenvalue_smul`) extended by zero along the copy
is a test vector `y` for the Rayleigh bound of `G`; since `x ≥ 0` and every edge of `H` maps to
an edge of `G`, `θ₁(H) ‖x‖² ≤ ⟪y, A_G y⟫ ≤ θ₁(G) ‖x‖²`. If the two indices agree, `y` attains the
Rayleigh bound, so it is an eigenvector of `θ₁(G)`; for connected `G` it is then strictly
positive (`SimpleGraph.Connected.eigenvalue_eq_of_nonneg`). Positivity forces the copy to be
surjective and to reflect adjacency, hence an isomorphism, which has the same numbers of vertices
and edges.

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

namespace Copy

/-- Along a copy, each row of `A_H` at a nonnegative vector is at most the corresponding row of
`A_G` at its extension by zero. -/
theorem adjMatrix_mulVec_le_extend [Fintype V] [Fintype W] [DecidableRel G.Adj]
    [DecidableRel H.Adj] (f : Copy H G) {x : W → ℝ} (hx : 0 ≤ x) (a : W) :
    (H.adjMatrix ℝ *ᵥ x) a ≤ (G.adjMatrix ℝ *ᵥ extend f x 0) (f a) := by
  have hf : Injective (f : W → V) := f.injective
  rw [adjMatrix_mulVec_apply, adjMatrix_mulVec_apply]
  calc ∑ b ∈ H.neighborFinset a, x b = ∑ b ∈ H.neighborFinset a, extend f x 0 (f b) :=
        sum_congr rfl fun b _ => (hf.extend_apply _ _ b).symm
    _ ≤ _ := f.sum_neighborFinset_comp_le fun w _ _ => extend_nonneg hx le_rfl w

/-- Along a copy, if `f a` and `f b` are adjacent in `G` but `a` and `b` are not adjacent in `H`,
and the vector is nonnegative and positive at `b`, the inequality of rows at `a` is strict. -/
theorem adjMatrix_mulVec_lt_extend [Fintype V] [Fintype W] [DecidableRel G.Adj]
    [DecidableRel H.Adj] (f : Copy H G) {x : W → ℝ} (hx : 0 ≤ x) {a b : W}
    (hG : G.Adj (f a) (f b)) (hH : ¬H.Adj a b) (hb : 0 < x b) :
    (H.adjMatrix ℝ *ᵥ x) a < (G.adjMatrix ℝ *ᵥ extend f x 0) (f a) := by
  have hf : Injective (f : W → V) := f.injective
  have hnot : f b ∉ (H.neighborFinset a).map f.toEmbedding := fun hm => by
    obtain ⟨c, hc, hcb⟩ := mem_map.1 hm
    exact hH (hf hcb ▸ (mem_neighborFinset _ _ _).1 hc)
  have hsum : (H.adjMatrix ℝ *ᵥ x) a =
      ∑ w ∈ (H.neighborFinset a).map f.toEmbedding, extend f x 0 w := by
    rw [adjMatrix_mulVec_apply, sum_map]
    exact sum_congr rfl fun c _ => (hf.extend_apply _ _ c).symm
  rw [hsum, adjMatrix_mulVec_apply]
  exact sum_lt_sum_of_subset (f.map_neighborFinset_subset a) ((mem_neighborFinset _ _ _).2 hG)
    hnot (by rwa [hf.extend_apply]) fun w _ _ => extend_nonneg hx le_rfl w

end Copy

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
    rw [extend_zero_dotProduct hf]
    exact congrArg _ (funext hyx)
  -- The quadratic form of `G` at the extension only sees the rows of the image.
  have hGy : extend f x 0 ⬝ᵥ (G.adjMatrix ℝ *ᵥ extend f x 0) =
      x ⬝ᵥ ((G.adjMatrix ℝ *ᵥ extend f x 0) ∘ f) := extend_zero_dotProduct hf _ _
  have hrow := f.adjMatrix_mulVec_le_extend hx0
  have hle : x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x) ≤ extend f x 0 ⬝ᵥ (G.adjMatrix ℝ *ᵥ extend f x 0) := by
    rw [hGy]
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hrow a) (hx0 a)
  have hxx : 0 < x ⬝ᵥ x := lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg (x i))
    (by rwa [ne_comm, Ne, dotProduct_self_eq_zero])
  have hH : x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x) = H.largestEigenvalue * (x ⬝ᵥ x) := by
    rw [hAx, dotProduct_smul, smul_eq_mul]
  have hG := G.dotProduct_mulVec_adjMatrix_le (extend f x 0)
  rw [hyy] at hG
  have hweak : H.largestEigenvalue ≤ G.largestEigenvalue :=
    le_of_mul_le_mul_right (by linarith) hxx
  refine ⟨hweak, fun hconn hcard => lt_of_le_of_ne hweak fun hθ => ?_⟩
  rw [hθ] at hH
  have hAy : G.adjMatrix ℝ *ᵥ extend f x 0 = G.largestEigenvalue • extend f x 0 :=
    (G.dotProduct_mulVec_adjMatrix_eq_largestEigenvalue_mul_iff _).mp (by rw [hyy]; linarith)
  have hyne : extend f x 0 ≠ 0 := fun h => hxne (funext fun a => by rw [← hyx, h]; rfl)
  have hpos := (hconn.eigenvalue_eq_of_nonneg hy0 hyne hAy).2
  have hs : Surjective f := fun v => by
    by_contra hv
    have := hpos v
    rw [extend_apply' _ _ _ hv] at this
    exact lt_irrefl _ this
  -- A missing edge would make one row, hence the pairing, strictly smaller.
  have hadj (a b : W) (h : G.Adj (f a) (f b)) : H.Adj a b := by
    by_contra hH'
    have hrow' := f.adjMatrix_mulVec_lt_extend hx0 h hH' (hyx b ▸ hpos (f b))
    have hlt : x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x) < extend f x 0 ⬝ᵥ (G.adjMatrix ℝ *ᵥ extend f x 0) := by
      rw [hGy]
      exact sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (hrow c) (hx0 c))
        ⟨a, mem_univ a, mul_lt_mul_of_pos_left hrow' (hyx a ▸ hpos (f a))⟩
    linarith
  let e : H ≃g G := RelIso.ofBijective f ⟨hf, hs⟩ fun a b => ⟨hadj a b, f.toHom.map_adj⟩
  rcases hcard with hc | hc
  · exact hc.ne e.card_eq
  · exact hc.ne e.card_edgeFinset_eq

end SimpleGraph

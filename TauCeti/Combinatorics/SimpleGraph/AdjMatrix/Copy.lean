/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.PerronFrobenius
public import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# Monotonicity of the index under copies

If `H` is a subgraph of `G` up to an injective homomorphism (a `SimpleGraph.Copy H G`, possibly
on a smaller vertex type), then `θ₁(H) ≤ θ₁(G)`. If moreover `G` is connected and the copy misses
a vertex or an edge, the inequality is strict. On a single vertex type the weak inequality is
`SimpleGraph.largestEigenvalue_mono`.

## Main statements

* `SimpleGraph.Copy.largestEigenvalue_le`: `θ₁(H) ≤ θ₁(G)` for a copy of `H` in `G`, strictly
  when `G` is connected and has more vertices or more edges than `H`.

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

/-- Summing against a vector extended by zero along a copy only sees the image. -/
private lemma sum_extend_mul [Fintype V] [Fintype W] (f : Copy H G) (x : W → ℝ) (F : V → ℝ) :
    ∑ v, extend f x 0 v * F v = ∑ b, x b * F (f b) :=
  have hf : Injective (f : W → V) := f.injective
  (Fintype.sum_of_injective f hf _ _
    (fun v hv => by rw [extend_apply' _ _ _ hv, Pi.zero_apply, zero_mul])
    (fun b => by rw [hf.extend_apply])).symm

/-- The adjacency quadratic form of `G` at a vector extended by zero along a copy. -/
private lemma dotProduct_mulVec_extend [Fintype V] [Fintype W] [DecidableRel G.Adj]
    (f : Copy H G) (x : W → ℝ) :
    extend f x 0 ⬝ᵥ (G.adjMatrix ℝ *ᵥ extend f x 0) =
      ∑ a, x a * ∑ b, G.adjMatrix ℝ (f a) (f b) * x b := by
  simp only [dotProduct, mulVec, sum_extend_mul]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [mul_comm (G.adjMatrix ℝ (f a) _), sum_extend_mul]

/-- Each adjacency entry of `H` is at most the corresponding entry of `G` along a copy. -/
private lemma adjMatrix_le [DecidableRel G.Adj] [DecidableRel H.Adj] (f : Copy H G) (a b : W) :
    H.adjMatrix ℝ a b ≤ G.adjMatrix ℝ (f a) (f b) := by
  rw [adjMatrix_apply, adjMatrix_apply]
  by_cases h : H.Adj a b
  · have hG : G.Adj (f a) (f b) := f.toHom.map_adj h
    simp [h, hG]
  · simp only [h, ↓reduceIte]
    split_ifs <;> norm_num

/-- Along a copy, the adjacency quadratic form of `H` at a nonnegative vector is at most that of
`G` at its extension by zero. -/
private lemma dotProduct_mulVec_le [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : Copy H G) {x : W → ℝ} (hx : 0 ≤ x) :
    x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x) ≤ extend f x 0 ⬝ᵥ (G.adjMatrix ℝ *ᵥ extend f x 0) := by
  rw [dotProduct_mulVec_extend]
  simp only [dotProduct, mulVec]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (f.adjMatrix_le a b) (hx b)) (hx a)

/-- A copy that is surjective and reflects adjacency is an isomorphism. -/
private noncomputable def isoOfSurjective (f : Copy H G) (hs : Surjective f)
    (hadj : ∀ a b, G.Adj (f a) (f b) → H.Adj a b) : H ≃g G where
  toEquiv := Equiv.ofBijective f ⟨f.injective, hs⟩
  map_rel_iff' := ⟨hadj _ _, f.toHom.map_adj⟩

/-- If a strictly positive vector gives equal quadratic forms along a copy, the copy reflects
adjacency. -/
private lemma adj_of_forall_pos [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : Copy H G) {x : W → ℝ} (hx : ∀ a, 0 < x a)
    (heq : x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x) =
      extend f x 0 ⬝ᵥ (G.adjMatrix ℝ *ᵥ extend f x 0)) (a b : W)
    (h : G.Adj (f a) (f b)) : H.Adj a b := by
  rw [dotProduct_mulVec_extend] at heq
  have hterm (a b : W) : 0 ≤ (G.adjMatrix ℝ (f a) (f b) - H.adjMatrix ℝ a b) * x b :=
    mul_nonneg (sub_nonneg.mpr (f.adjMatrix_le a b)) (hx b).le
  have hsum : ∑ a, x a * ∑ b, (G.adjMatrix ℝ (f a) (f b) - H.adjMatrix ℝ a b) * x b = 0 := by
    simp only [sub_mul, sum_sub_distrib, mul_sub]
    simp only [dotProduct, mulVec] at heq
    linarith
  have hrow := (sum_eq_zero_iff_of_nonneg fun a _ => mul_nonneg (hx a).le
    (sum_nonneg fun b _ => hterm a b)).mp hsum a (mem_univ a)
  have hent := (sum_eq_zero_iff_of_nonneg fun b _ => hterm a b).mp
    ((mul_eq_zero.mp hrow).resolve_left (hx a).ne') b (mem_univ b)
  have hAB := sub_eq_zero.mp ((mul_eq_zero.mp hent).resolve_right (hx b).ne')
  by_contra hH
  simp [adjMatrix_apply, h, hH] at hAB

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
  have hyx (a : W) : extend f x 0 (f a) = x a := f.injective.extend_apply _ _ a
  have hyy : extend f x 0 ⬝ᵥ extend f x 0 = x ⬝ᵥ x := by
    simp only [dotProduct, f.sum_extend_mul, hyx]
  have hxx : 0 < x ⬝ᵥ x := lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg (x i))
    (by rwa [ne_comm, Ne, dotProduct_self_eq_zero])
  have hH : x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x) = H.largestEigenvalue * (x ⬝ᵥ x) := by
    rw [hAx, dotProduct_smul, smul_eq_mul]
  have hle := f.dotProduct_mulVec_le hx0
  have hG := G.dotProduct_mulVec_adjMatrix_le (extend f x 0)
  rw [hyy] at hG
  have hweak : H.largestEigenvalue ≤ G.largestEigenvalue :=
    le_of_mul_le_mul_right (by linarith) hxx
  refine ⟨hweak, fun hconn hcard => lt_of_le_of_ne hweak fun hθ => ?_⟩
  rw [hθ] at hH
  have hAy : G.adjMatrix ℝ *ᵥ extend f x 0 = G.largestEigenvalue • extend f x 0 :=
    (G.dotProduct_mulVec_adjMatrix_eq_largestEigenvalue_mul_iff _).mp (by rw [hyy]; linarith)
  have hy0 : 0 ≤ extend f x 0 := fun v => by
    by_cases hv : ∃ a, f a = v
    · obtain ⟨a, rfl⟩ := hv
      rw [hyx]
      exact hx0 a
    · rw [extend_apply' _ _ _ hv]
  have hyne : extend f x 0 ≠ 0 := fun h => hxne (funext fun a => by rw [← hyx, h]; rfl)
  have hpos := (hconn.eigenvalue_eq_of_nonneg hy0 hyne hAy).2
  have hs : Surjective f := fun v => by
    by_contra hv
    have := hpos v
    rw [extend_apply' _ _ _ hv] at this
    exact lt_irrefl _ this
  let e := f.isoOfSurjective hs
    (f.adj_of_forall_pos (fun a => hyx a ▸ hpos (f a)) (by linarith))
  rcases hcard with hc | hc
  · exact hc.ne (Fintype.card_congr e.toEquiv)
  · exact hc.ne e.card_edgeFinset_eq

end SimpleGraph

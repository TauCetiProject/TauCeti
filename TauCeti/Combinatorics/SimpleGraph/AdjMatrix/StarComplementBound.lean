/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank.Block
import TauCeti.LinearAlgebra.Matrix.Rank.Hadamard

/-!
# The star complement bound

Let `G` be a finite simple graph on `n` vertices with adjacency matrix `A`, let `θ` be a real
number with `θ ≠ 0` and `θ ≠ -1`, and let `t` be the rank of `M = θ I - A`. Then
`2 n ≤ t (t + 1)`, unless `θ = 1` and `G` is `K₂` or `K₂ ⊕ K₂`. Since `t` is the size of the
complement of a star set for `θ`, this is the bound of Bell and Rowlinson on star complements.

The proof is a strong induction on `n`. If the linear map `α ↦ M diag(α) M` is injective, a
rank bound for entrywise squares gives `2 n ≤ t (t + 1)`. Otherwise a nonzero kernel vector `α`
satisfies two local equations at every vertex, and these force `θ = 1` and an isolated edge in
`G`; removing it lowers `n` by `2` and `t` by `1`.

## Main statements

* `SimpleGraph.two_mul_card_le_rank_mul_or`: the bound `2 n ≤ t (t + 1)` with its two exceptions.

## References

* F. K. Bell, P. Rowlinson, *On the multiplicities of graph eigenvalues*, Bull. London Math.
  Soc. 35 (2003).
-/

public section

open Finset Matrix

/-- If `α ↦ A diag(α) Aᵀ` is injective, then `2 |n| ≤ rk A (rk A + 1)`. -/
theorem Matrix.two_mul_card_le_rank_mul_of_mul_diagonal_mul_transpose {m n K : Type*}
    [Finite m] [Fintype n] [DecidableEq n] [Field K] (A : Matrix m n K) (h2 : (2 : K) ≠ 0)
    (h : ∀ α : n → K, A * diagonal α * Aᵀ = 0 → α = 0) :
    2 * Fintype.card n ≤ A.rank * (A.rank + 1) := by
  classical
  have := Fintype.ofFinite m
  let B : Matrix (m × m) n K := of fun p u ↦ A p.1 u + A p.2 u
  have hBA : B.rank ≤ A.rank := by
    have : B = (of fun (p : m × m) k ↦
        (if k = p.1 then (1 : K) else 0) + if k = p.2 then 1 else 0) * A := by
      ext p u
      simp [B, Matrix.mul_apply, add_mul, sum_add_distrib]
    rw [this]
    exact rank_mul_le_right _ _
  have hN : ∀ (α : n → K) i j, (A * diagonal α * Aᵀ) i j = ∑ u, A i u * α u * A j u := by
    intro α i j
    simp only [Matrix.mul_apply (M := A * diagonal α), mul_diagonal, transpose_apply]
  have hBB : ∀ (α : n → K) i j, ((B ⊙ B) *ᵥ α) (i, j) = (A * diagonal α * Aᵀ) i i +
      2 * (A * diagonal α * Aᵀ) i j + (A * diagonal α * Aᵀ) j j := by
    intro α i j
    simp only [hN, mulVec, dotProduct, hadamard_apply, B, of_apply, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun u _ ↦ by ring
  have hinj : Function.Injective (B ⊙ B).mulVec := by
    intro x y hxy
    rw [← sub_eq_zero]
    apply h
    have h0 : ∀ i j, ((B ⊙ B) *ᵥ (x - y)) (i, j) = 0 := by
      intro i j
      rw [mulVec_sub, hxy, sub_self]
      rfl
    have hd : ∀ i, (A * diagonal (x - y) * Aᵀ) i i = 0 := by
      intro i
      have := h0 i i
      rw [hBB] at this
      have h4 : (4 : K) ≠ 0 := by
        rw [show (4 : K) = 2 * 2 by norm_num]
        exact mul_ne_zero h2 h2
      refine (mul_eq_zero.1 ?_).resolve_left h4
      rw [← this]
      ring
    ext i j
    have := h0 i j
    rw [hBB, hd, hd] at this
    refine (mul_eq_zero.1 ?_).resolve_left h2
    rw [← this]
    ring
  have hrank := (rank_eq_card_iff_mulVec_injective (B ⊙ B)).2 hinj
  calc 2 * Fintype.card n = 2 * (B ⊙ B).rank := by rw [hrank]
    _ ≤ B.rank * (B.rank + 1) := two_mul_rank_hadamard_self_le B
    _ ≤ A.rank * (A.rank + 1) := Nat.mul_le_mul hBA (by omega)

namespace SimpleGraph

/-- Double counting: summing `f` over every neighbourhood counts `f v` once per neighbour
of `v`. -/
theorem sum_sum_neighborFinset {V R : Type*} [Fintype V] [AddCommMonoid R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → R) :
    ∑ u, ∑ v ∈ G.neighborFinset u, f v = ∑ v, G.degree v • f v := by
  simp_rw [neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, ← sum_const, sum_filter]
  simp_rw [G.adj_comm v]

/-- The two local equations force `θ = 1`, and degree `1` at every vertex where `α ≠ 0`. -/
theorem eq_one_and_degree_eq_one_of_sum_neighborFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ} {α : V → ℝ} (hα : α ≠ 0) (hθ : θ ≠ 0)
    (h1 : ∀ u, ∑ v ∈ G.neighborFinset u, α v = -θ ^ 2 * α u)
    (h2 : ∀ u, ∑ v ∈ G.neighborFinset u, α v ^ 2 = θ * α u ^ 2) :
    θ = 1 ∧ ∀ u, α u ≠ 0 → G.degree u = 1 := by
  obtain ⟨j, hj⟩ : ∃ j, α j ≠ 0 := by
    by_contra h
    push Not at h
    exact hα (funext h)
  have hS : 0 < ∑ u, α u ^ 2 := lt_of_lt_of_le (by positivity)
    (single_le_sum (fun i _ => sq_nonneg (α i)) (mem_univ j))
  have hdeg : ∀ u, α u ≠ 0 → (1 : ℝ) ≤ G.degree u := by
    intro u hu
    by_contra h
    have h0 : G.neighborFinset u = ∅ := by
      rw [← card_eq_zero, card_neighborFinset_eq_degree]
      exact Nat.lt_one_iff.1 (by exact_mod_cast not_le.1 h)
    have := h2 u
    rw [h0, sum_empty] at this
    exact mul_ne_zero hθ (pow_ne_zero 2 hu) this.symm
  have hθpos : 0 < θ := by
    have := h2 j
    have : 0 ≤ ∑ v ∈ G.neighborFinset j, α v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have : 0 < α j ^ 2 := by positivity
    rcases lt_or_gt_of_ne hθ with h | h
    · nlinarith
    · exact h
  have hdc : ∑ u, (G.degree u : ℝ) * α u ^ 2 = θ * ∑ u, α u ^ 2 := by
    simp_rw [← nsmul_eq_mul, ← sum_sum_neighborFinset, h2, mul_sum]
  have hloc : ∀ u, 0 ≤ ((G.degree u : ℝ) - θ ^ 3) * α u ^ 2 := by
    intro u
    have e : ∑ v ∈ G.neighborFinset u, (θ * α v + α u) ^ 2 =
        ((G.degree u : ℝ) - θ ^ 3) * α u ^ 2 := by
      have : ∀ v, (θ * α v + α u) ^ 2 = θ ^ 2 * α v ^ 2 + 2 * θ * α u * α v + α u ^ 2 :=
        fun v => by ring
      simp only [this, sum_add_distrib, ← mul_sum, sum_const, card_neighborFinset_eq_degree,
        nsmul_eq_mul, h1 u, h2 u]
      ring
    rw [← e]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have hθle : θ ≤ 1 := by
    have h3 := sum_nonneg fun u (_ : u ∈ univ) => hloc u
    simp only [sub_mul, sum_sub_distrib, hdc, ← mul_sum] at h3
    by_contra h
    have : 0 < θ * (∑ u, α u ^ 2) * (θ ^ 2 - 1) := mul_pos (mul_pos hθpos hS) (by nlinarith)
    nlinarith
  have hterm : ∀ u ∈ univ, ((G.degree u : ℝ) - θ) * α u ^ 2 = 0 := by
    refine (sum_eq_zero_iff_of_nonneg fun u _ => ?_).1 ?_
    · by_cases hu : α u = 0
      · simp [hu]
      · exact mul_nonneg (by linarith [hdeg u hu]) (sq_nonneg _)
    · simp only [sub_mul, sum_sub_distrib, hdc, ← mul_sum, sub_self]
  have hd : ∀ u, α u ≠ 0 → (G.degree u : ℝ) = θ := fun u hu => by
    rcases mul_eq_zero.1 (hterm u (mem_univ u)) with h | h
    · linarith
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) hu
  have hθ1 : θ = 1 := by linarith [hd j hj, hdeg j hj]
  exact ⟨hθ1, fun u hu => by exact_mod_cast (hd u hu).trans hθ1⟩

/-- Two local equations for a nonzero vertex weighting force `θ = 1` and an isolated edge. -/
theorem eq_one_and_exists_isolated_edge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {θ : ℝ} {α : V → ℝ} (hα : α ≠ 0) (hθ : θ ≠ 0)
    (h1 : ∀ u, ∑ v ∈ G.neighborFinset u, α v = -θ ^ 2 * α u)
    (h2 : ∀ u, ∑ v ∈ G.neighborFinset u, α v ^ 2 = θ * α u ^ 2) :
    θ = 1 ∧ ∃ a b, G.Adj a b ∧ (∀ x, G.Adj a x → x = b) ∧ (∀ x, G.Adj b x → x = a) := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, α j ≠ 0 := by
    by_contra h
    push Not at h
    exact hα (funext h)
  obtain ⟨hθ1, hdeg⟩ := eq_one_and_degree_eq_one_of_sum_neighborFinset G hα hθ h1 h2
  obtain ⟨b, hb⟩ := card_eq_one.1 ((G.card_neighborFinset_eq_degree j).trans (hdeg j hj))
  have hjb : G.Adj j b := by
    rw [← mem_neighborFinset, hb]
    exact mem_singleton_self b
  have hαb : α b = -α j := by
    have := h1 j
    rw [hb, sum_singleton, hθ1] at this
    linarith
  obtain ⟨c, hc⟩ := card_eq_one.1 ((G.card_neighborFinset_eq_degree b).trans
    (hdeg b (by rw [hαb]; exact neg_ne_zero.2 hj)))
  have hcj : j = c := by
    have : j ∈ G.neighborFinset b := (G.mem_neighborFinset _ _).2 hjb.symm
    rw [hc] at this
    exact mem_singleton.1 this
  refine ⟨hθ1, j, b, hjb, fun x hx => ?_, fun x hx => ?_⟩
  · have : x ∈ G.neighborFinset j := (G.mem_neighborFinset _ _).2 hx
    rw [hb] at this
    exact mem_singleton.1 this
  · have : x ∈ G.neighborFinset b := (G.mem_neighborFinset _ _).2 hx
    rw [hc] at this
    exact (mem_singleton.1 this).trans hcj.symm

/-- The diagonal entries of `M diag(α) M` give the first local equation. -/
theorem sum_neighborFinset_eq_of_mul_diagonal_mul_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ} {α : V → ℝ}
    (hN : (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) * diagonal α *
      (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) = 0) (u : V) :
    ∑ v ∈ G.neighborFinset u, α v = -θ ^ 2 * α u := by
  have h := congrFun (congrFun hN u) u
  have e : ∀ v, (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) u v * α v *
      (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) v u =
        (if u = v then θ ^ 2 * α u else 0) + (if G.Adj u v then α v else 0) := by
    intro v
    by_cases huv : u = v
    · subst huv
      simp
      ring
    · rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
        one_apply_ne huv, one_apply_ne (Ne.symm huv), adjMatrix_apply, adjMatrix_apply]
      simp only [huv, ↓reduceIte, G.adj_comm v u]
      split_ifs <;> simp
  rw [Matrix.mul_apply] at h
  simp_rw [mul_diagonal, e, sum_add_distrib, sum_ite_eq, ← sum_filter,
    ← neighborFinset_eq_filter] at h
  simp only [Matrix.zero_apply, mem_univ, ↓reduceIte] at h
  linarith

/-- A kernel vector of `α ↦ M diag(α) M` satisfies the second local equation. -/
theorem sum_neighborFinset_sq_eq_of_mul_diagonal_mul_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ} {α : V → ℝ}
    (hθ0 : θ ≠ 0) (hθ : θ ≠ -1)
    (hN : (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) * diagonal α *
      (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) = 0) (u : V) :
    ∑ v ∈ G.neighborFinset u, α v ^ 2 = θ * α u ^ 2 := by
  have hM : ∀ (x : V → ℝ) w, (x ᵥ* (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)) w =
      θ * x w - ∑ v ∈ G.neighborFinset w, x v := fun x w => by
    rw [vecMul_sub, vecMul_smul, vecMul_one, Pi.sub_apply, adjMatrix_vecMul_apply, Pi.smul_apply,
      smul_eq_mul]
  have hα : α ᵥ* (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) = (θ + θ ^ 2) • α := funext fun w => by
    rw [hM, sum_neighborFinset_eq_of_mul_diagonal_mul_eq_zero G hN, Pi.smul_apply, smul_eq_mul]
    ring
  have h0 := congrFun (congrArg (α ᵥ* ·) hN) u
  simp only [vecMul_zero, ← vecMul_vecMul, hα, hM, smul_vecMul, vecMul_diagonal, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply] at h0
  have hθθ : θ + θ ^ 2 ≠ 0 := by
    have : θ + θ ^ 2 = θ * (θ + 1) := by ring
    rw [this]
    exact mul_ne_zero hθ0 fun h => hθ (by linarith)
  have : (θ + θ ^ 2) * (θ * α u ^ 2 - ∑ v ∈ G.neighborFinset u, α v ^ 2) = 0 := by
    rw [mul_sub, mul_sum, ← h0]
    ring_nf
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hθθ
  · linarith

/-- For `θ ≠ 0` on a nonempty vertex type, `θ I - A` has positive rank. -/
theorem one_le_rank_smul_one_sub_adjMatrix {V : Type*} [Finite V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ} (hθ : θ ≠ 0) :
    1 ≤ (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).rank := by
  obtain ⟨v⟩ := ‹Nonempty V›
  by_contra h
  have h0 : θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ = 0 := rank_eq_zero_iff.1 (by omega)
  have h0 := congrFun (congrFun h0 v) v
  exact hθ (by simpa using h0)

/-- Isomorphic graphs have the same rank of `θ I - A`. -/
theorem Iso.rank_smul_one_sub_adjMatrix {V W : Type*} [Finite V] [DecidableEq V]
    [Finite W] [DecidableEq W] {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (e : G ≃g G') (θ : ℝ) :
    (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).rank =
      (θ • (1 : Matrix W W ℝ) - G'.adjMatrix ℝ).rank := by
  have : θ • (1 : Matrix W W ℝ) - G'.adjMatrix ℝ =
      reindex e.toEquiv e.toEquiv (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) := by
    ext i j
    simp only [reindex_apply, submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, adjMatrix_apply, EmbeddingLike.apply_eq_iff_eq]
    have he : G.Adj (e.toEquiv.symm i) (e.toEquiv.symm j) ↔ G'.Adj i j := e.symm.map_adj_iff
    simp only [he]
  rw [this, rank_reindex]

/-- The rank of `θ I - A` is additive over disjoint unions. -/
theorem rank_smul_one_sub_adjMatrix_sum {V W : Type*} [Finite V] [DecidableEq V]
    [Finite W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj] (θ : ℝ) :
    (θ • (1 : Matrix (V ⊕ W) (V ⊕ W) ℝ) - (G ⊕g H).adjMatrix ℝ).rank =
      (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).rank +
        (θ • (1 : Matrix W W ℝ) - H.adjMatrix ℝ).rank := by
  rw [← rank_fromBlocks_zero₁₂_zero₂₁]
  congr 1
  ext (i | i) (j | j) <;> simp [Matrix.one_apply, adjMatrix_apply]

/-- A graph with no edge between `s` and `sᶜ` is the disjoint union of the induced graphs. -/
theorem nonempty_iso_sum_induce_compl {V : Type*} (G : SimpleGraph V) (s : Set V)
    (h : ∀ x ∈ s, ∀ y ∉ s, ¬ G.Adj x y) : Nonempty (G ≃g G.induce s ⊕g G.induce sᶜ) := by
  classical
  refine ⟨(⟨Equiv.Set.sumCompl s, ?_⟩ : G.induce s ⊕g G.induce sᶜ ≃g G).symm⟩
  rintro (⟨x, hx⟩ | ⟨x, hx⟩) (⟨y, hy⟩ | ⟨y, hy⟩)
  · simp
  · simpa using h x hx y hy
  · simpa using fun hxy ↦ h y hy x hx hxy.symm
  · simp

/-- An isolated edge `ab` splits off as a copy of `K₂`. -/
theorem nonempty_iso_top_sum_induce_of_isolated_edge {V : Type*} (G : SimpleGraph V) {a b : V}
    (hab : G.Adj a b) (ha : ∀ x, G.Adj a x → x = b) (hb : ∀ x, G.Adj b x → x = a) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2)) ⊕g G.induce ({a, b}ᶜ : Set V)) := by
  obtain ⟨e⟩ := G.nonempty_iso_sum_induce_compl {a, b} (by
    rintro x (rfl | rfl) y hy hxy
    · exact hy (.inr (ha y hxy))
    · exact hy (.inl (hb y hxy)))
  have hne := hab.ne
  let f : Fin 2 → ({a, b} : Set V) := ![⟨a, .inl rfl⟩, ⟨b, .inr rfl⟩]
  have hf : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [f, Subtype.ext_iff]
    · rintro ⟨x, rfl | rfl⟩
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  let g : (⊤ : SimpleGraph (Fin 2)) ≃g G.induce ({a, b} : Set V) :=
    ⟨Equiv.ofBijective f hf, by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [f, hab, hab.symm]⟩
  exact ⟨e.trans (g.symm.sumCongr .refl)⟩

/-- A disjoint union with a graph on an empty vertex type is isomorphic to the first graph. -/
theorem nonempty_sum_iso_of_isEmpty {V W : Type*} [IsEmpty W] (G : SimpleGraph V)
    (H : SimpleGraph W) : Nonempty (G ⊕g H ≃g G) :=
  ⟨⟨Equiv.sumEmpty V W, by
    rintro (a | a) (b | b)
    · simp
    all_goals exact isEmptyElim ‹W›⟩⟩

/-- The dichotomy behind the star complement bound: either Lemma D applies, or `θ = 1` and `G`
has an isolated edge. -/
theorem two_mul_card_le_rank_mul_or_exists_isolated_edge {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ} (hθ0 : θ ≠ 0)
    (hθ : θ ≠ -1) :
    2 * Fintype.card V ≤ (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).rank *
        ((θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).rank + 1) ∨
      (θ = 1 ∧ ∃ a b, G.Adj a b ∧ (∀ x, G.Adj a x → x = b) ∧ (∀ x, G.Adj b x → x = a)) := by
  by_cases hk : ∀ α : V → ℝ, (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) * diagonal α *
      (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)ᵀ = 0 → α = 0
  · exact .inl (Matrix.two_mul_card_le_rank_mul_of_mul_diagonal_mul_transpose _ two_ne_zero hk)
  · right
    push Not at hk
    obtain ⟨α, hN, hα⟩ := hk
    rw [transpose_sub, transpose_smul, transpose_one, transpose_adjMatrix] at hN
    exact G.eq_one_and_exists_isolated_edge hα hθ0
      (G.sum_neighborFinset_eq_of_mul_diagonal_mul_eq_zero hN)
      (G.sum_neighborFinset_sq_eq_of_mul_diagonal_mul_eq_zero hθ0 hθ hN)

/-- **The star complement bound** (rank form). For `θ ∉ {0, -1}` and `t = rk (θ I - A)`,
`2 n ≤ t (t + 1)`, unless `θ = 1` and `G` is `K₂` or `K₂ ⊕ K₂`. -/
theorem two_mul_card_le_rank_mul_or {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ} (hθ0 : θ ≠ 0) (hθ : θ ≠ -1) :
    2 * Fintype.card V ≤ (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).rank *
        ((θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).rank + 1) ∨
      (θ = 1 ∧ (Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) ∨
        Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))))) := by
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
  rcases G.two_mul_card_le_rank_mul_or_exists_isolated_edge hθ0 hθ with
    h | ⟨rfl, a, b, hab, ha, hb⟩
  · exact .inl (hn ▸ h)
  classical
  obtain ⟨e⟩ := G.nonempty_iso_top_sum_induce_of_isolated_edge hab ha hb
  set H := G.induce ({a, b}ᶜ : Set V)
  have hcard : n = Fintype.card ↥({a, b}ᶜ : Set V) + 2 := by
    rw [← hn, Fintype.card_congr e.toEquiv, Fintype.card_sum, Fintype.card_fin, add_comm]
  have ht := e.rank_smul_one_sub_adjMatrix 1
  rw [rank_smul_one_sub_adjMatrix_sum] at ht
  have hr := one_le_rank_smul_one_sub_adjMatrix (⊤ : SimpleGraph (Fin 2)) one_ne_zero
  rcases ih _ (by omega) H rfl with h | ⟨-, f | f⟩
  · rcases (Fintype.card ↥({a, b}ᶜ : Set V)).eq_zero_or_pos with h0 | h0
    · have : IsEmpty ↥({a, b}ᶜ : Set V) := Fintype.card_eq_zero_iff.1 h0
      obtain ⟨g⟩ := nonempty_sum_iso_of_isEmpty (⊤ : SimpleGraph (Fin 2)) H
      exact .inr ⟨rfl, .inl ⟨e.trans g⟩⟩
    · have : Nonempty ↥({a, b}ᶜ : Set V) := Fintype.card_pos_iff.1 h0
      have hs := one_le_rank_smul_one_sub_adjMatrix H one_ne_zero
      left
      rw [ht, hcard]
      nlinarith
  · obtain ⟨f⟩ := f
    exact .inr ⟨rfl, .inr ⟨e.trans (Iso.refl.sumCongr f)⟩⟩
  · obtain ⟨f⟩ := f
    left
    have hs := f.rank_smul_one_sub_adjMatrix 1
    rw [rank_smul_one_sub_adjMatrix_sum] at hs
    have hc : Fintype.card ↥({a, b}ᶜ : Set V) = 4 := by
      rw [Fintype.card_congr f.toEquiv]
      simp
    rw [ht, hcard, hs, hc]
    nlinarith

end SimpleGraph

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
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.Sum
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank.Block
import TauCeti.LinearAlgebra.Matrix.Rank.Hadamard

/-!
# The star complement bound

Let `G` be a finite simple graph on `n` vertices with adjacency matrix `A`, let `θ` be a real
number with `θ ≠ 0` and `θ ≠ -1`, and let `t` be the rank of `θ I - A`. Then `2 n ≤ t (t + 1)`,
unless `θ = 1` and `G` is `K₂` or `K₂ ⊕ K₂`. Since `t` is the size of the complement of a star
set for `θ`, this is the bound of Bell and Rowlinson on star complements.

The proof is a strong induction on `n`. If the linear map `α ↦ (θ I - A) diag(α) (θ I - A)` is
injective, `Matrix.two_mul_card_le_rank_mul_of_mul_diagonal_mul_transpose` gives
`2 n ≤ t (t + 1)`. Otherwise a nonzero `α` with `(θ I - A) diag(α) (θ I - A) = 0` satisfies
`∑_{v ∼ u} α v = -θ² α u` and `∑_{v ∼ u} α v² = θ α u²` at every vertex `u`. These identities
force `θ = 1` and an edge `ab` such that `a` and `b` have no other neighbours; removing it lowers
`n` by `2` and `t` by `1`.

## Main statements

* `SimpleGraph.two_mul_card_le_rank_mul_or_nonempty_iso`: the bound `2 n ≤ t (t + 1)` with its
  two exceptions.

## References

* F. K. Bell, P. Rowlinson, *On the multiplicities of graph eigenvalues*, Bull. London Math.
  Soc. 35 (2003) 401–408, doi:10.1112/S0024609303002030.
* D. Cvetković, P. Rowlinson, S. Simić, *Spectral Generalizations of Line Graphs*, London Math.
  Soc. Lecture Note Ser. 314, Cambridge University Press, 2004, Theorem 5.3.1.
-/

public section

open Finset Matrix

namespace SimpleGraph

/-- If `∑_{v ∼ u} α v² = θ α u²` with `α u ≠ 0` and `θ ≠ 0`, then `θ > 0`. -/
private theorem pos_of_sum_neighborFinset_sq_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {θ : ℝ} {α : V → ℝ} {u : V} (hu : α u ≠ 0) (hθ : θ ≠ 0)
    (h2 : ∑ v ∈ G.neighborFinset u, α v ^ 2 = θ * α u ^ 2) : 0 < θ := by
  have : 0 ≤ ∑ v ∈ G.neighborFinset u, α v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have : 0 < α u ^ 2 := by positivity
  rcases lt_or_gt_of_ne hθ with h | h
  · nlinarith
  · exact h

/-- If `∑_{v ∼ u} α v = -θ² α u` and `∑_{v ∼ u} α v² = θ α u²`, then
`∑_{v ∼ u} (θ α v + α u)² = (deg u - θ³) α u²`. -/
private theorem sum_neighborFinset_mul_add_sq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {θ : ℝ} {α : V → ℝ} {u : V}
    (h1 : ∑ v ∈ G.neighborFinset u, α v = -θ ^ 2 * α u)
    (h2 : ∑ v ∈ G.neighborFinset u, α v ^ 2 = θ * α u ^ 2) :
    ∑ v ∈ G.neighborFinset u, (θ * α v + α u) ^ 2 = ((G.degree u : ℝ) - θ ^ 3) * α u ^ 2 := by
  have : ∀ v, (θ * α v + α u) ^ 2 = θ ^ 2 * α v ^ 2 + 2 * θ * α u * α v + α u ^ 2 :=
    fun v => by ring
  simp only [this, sum_add_distrib, ← mul_sum, sum_const, card_neighborFinset_eq_degree,
    nsmul_eq_mul, h1, h2]
  ring

/-- If a nonzero `α` satisfies `∑_{v ∼ u} α v = -θ² α u` and `∑_{v ∼ u} α v² = θ α u²` at
every vertex `u`, and `θ ≠ 0`, then `θ = 1` and every vertex `u` with `α u ≠ 0` has degree `1`. -/
private theorem eq_one_and_degree_eq_one_of_sum_neighborFinset {V : Type*} [Fintype V]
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
  have hθpos := G.pos_of_sum_neighborFinset_sq_eq hj hθ (h2 j)
  have hdc : ∑ u, (G.degree u : ℝ) * α u ^ 2 = θ * ∑ u, α u ^ 2 := by
    simp_rw [← nsmul_eq_mul, ← sum_sum_neighborFinset, h2, mul_sum]
  have hloc : ∀ u, 0 ≤ ((G.degree u : ℝ) - θ ^ 3) * α u ^ 2 := fun u => by
    rw [← G.sum_neighborFinset_mul_add_sq (h1 u) (h2 u)]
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

/-- If a nonzero `α` satisfies `∑_{v ∼ u} α v = -θ² α u` and `∑_{v ∼ u} α v² = θ α u²` at
every vertex `u`, and `θ ≠ 0`, then `θ = 1` and `G` has an edge `ab` such that `a` and `b` have
no other neighbours. -/
private theorem eq_one_and_exists_isolated_edge {V : Type*} [Fintype V] (G : SimpleGraph V)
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

/-- If `(θ I - A) diag(α) (θ I - A) = 0`, then `∑_{v ∼ u} α v = -θ² α u` at every vertex `u`. -/
private theorem sum_neighborFinset_eq_of_mul_diagonal_mul_eq_zero {V : Type*} [Fintype V]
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
      simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one,
        adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte, sub_zero, add_zero]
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

/-- If `(θ I - A) diag(α) (θ I - A) = 0` with `θ ∉ {0, -1}`, then `∑_{v ∼ u} α v² = θ α u²` at
every vertex `u`. -/
private theorem sum_neighborFinset_sq_eq_of_mul_diagonal_mul_eq_zero {V : Type*} [Fintype V]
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
theorem one_le_rank_smul_one_sub_adjMatrix {V K : Type*} [Finite V] [DecidableEq V] [Field K]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {θ : K} (hθ : θ ≠ 0) :
    1 ≤ (θ • (1 : Matrix V V K) - G.adjMatrix K).rank := by
  obtain ⟨v⟩ := ‹Nonempty V›
  by_contra h
  have h0 : θ • (1 : Matrix V V K) - G.adjMatrix K = 0 := rank_eq_zero_iff.1 (by omega)
  have h0 := congrFun (congrFun h0 v) v
  exact hθ (by simpa using h0)

/-- Isomorphic graphs have the same rank of `θ I - A`. -/
theorem Iso.rank_smul_one_sub_adjMatrix {V W K : Type*} [Finite V] [DecidableEq V]
    [Finite W] [DecidableEq W] [Field K] {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (e : G ≃g G') (θ : K) :
    (θ • (1 : Matrix V V K) - G.adjMatrix K).rank =
      (θ • (1 : Matrix W W K) - G'.adjMatrix K).rank := by
  rw [← e.reindex_adjMatrix (α := K), ← rank_reindex (e : V ≃ W) (e : V ≃ W)]
  rw [← coe_reindexLinearEquiv K K, map_sub, map_smul, coe_reindexLinearEquiv, reindex_apply,
    submatrix_one_equiv]

/-- The rank of `θ I - A` is additive over disjoint unions. -/
theorem rank_smul_one_sub_adjMatrix_sum {V W K : Type*} [Finite V] [DecidableEq V]
    [Finite W] [DecidableEq W] [Field K] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj] (θ : K) :
    (θ • (1 : Matrix (V ⊕ W) (V ⊕ W) K) - (G ⊕g H).adjMatrix K).rank =
      (θ • (1 : Matrix V V K) - G.adjMatrix K).rank +
        (θ • (1 : Matrix W W K) - H.adjMatrix K).rank := by
  rw [adjMatrix_sum, ← fromBlocks_one, ← rank_fromBlocks_zero₁₂_zero₂₁]
  simp only [fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, smul_zero, neg_zero,
    add_zero]

/-- Either `α ↦ (θ I - A) diag(α) (θ I - A)` is injective, so that `2 n ≤ t (t + 1)` for
`t = rk (θ I - A)`, or `θ = 1` and `G` has an edge `ab` such that `a` and `b` have no other
neighbours. -/
private theorem two_mul_card_le_rank_mul_or_exists_isolated_edge {V : Type*} [Fintype V]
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
theorem two_mul_card_le_rank_mul_or_nonempty_iso {V : Type*} [Fintype V] [DecidableEq V]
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
  obtain ⟨e⟩ := nonempty_iso_top_sum_induce_of_adj hab ha hb
  set H := G.induce ({a, b}ᶜ : Set V)
  have hcard : n = Fintype.card ↥({a, b}ᶜ : Set V) + 2 := by
    rw [← hn, Fintype.card_congr e.toEquiv, Fintype.card_sum, Fintype.card_fin, add_comm]
  have ht := e.rank_smul_one_sub_adjMatrix (1 : ℝ)
  rw [rank_smul_one_sub_adjMatrix_sum] at ht
  have hr := one_le_rank_smul_one_sub_adjMatrix (⊤ : SimpleGraph (Fin 2)) (one_ne_zero (α := ℝ))
  rcases ih _ (by omega) H rfl with h | ⟨-, f | f⟩
  · rcases (Fintype.card ↥({a, b}ᶜ : Set V)).eq_zero_or_pos with h0 | h0
    · have : IsEmpty ↥({a, b}ᶜ : Set V) := Fintype.card_eq_zero_iff.1 h0
      exact .inr ⟨rfl, .inl ⟨e.trans (Iso.sumEmpty _ H)⟩⟩
    · have : Nonempty ↥({a, b}ᶜ : Set V) := Fintype.card_pos_iff.1 h0
      have hs := one_le_rank_smul_one_sub_adjMatrix H (one_ne_zero (α := ℝ))
      left
      rw [ht, hcard]
      nlinarith
  · obtain ⟨f⟩ := f
    exact .inr ⟨rfl, .inr ⟨e.trans (Iso.refl.sumCongr f)⟩⟩
  · obtain ⟨f⟩ := f
    left
    have hs := f.rank_smul_one_sub_adjMatrix (1 : ℝ)
    rw [rank_smul_one_sub_adjMatrix_sum] at hs
    have hc : Fintype.card ↥({a, b}ᶜ : Set V) = 4 := by
      rw [Fintype.card_congr f.toEquiv]
      simp
    rw [ht, hcard, hs, hc]
    nlinarith

end SimpleGraph

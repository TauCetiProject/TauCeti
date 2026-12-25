/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Matrix.Eigenvalues.Inertia
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Complement

/-!
# Laplacian eigenvalues forced by independent sets and cliques

Let `G` be a finite simple graph on `n` vertices with Laplacian eigenvalues `ν₁ ≥ ⋯ ≥ νₙ`. An
independent set `S` whose vertices have degree at most `δ` forces `ν_{n - #S + 1} ≤ δ`: on the
`#S`-dimensional space of vectors supported on `S` the Laplacian form is `∑_{v ∈ S} d(v) x_v²`,
so Courant–Fischer applies. A clique `K` is an independent set of the complement, and the
complement formula for the Laplacian eigenvalues turns this into the lower bound `#K ≤ ν_{#K - 1}`.

## Main results

* `SimpleGraph.IsIndepSet.dotProduct_mulVec_lapMatrix_le`: the Laplacian form on vectors supported
  on an independent set.
* `SimpleGraph.IsIndepSet.lapEigenvalues_le`: the upper eigenvalue bound forced by an independent
  set.
* `SimpleGraph.IsClique.card_le_lapEigenvalues`: the lower eigenvalue bound forced by a clique.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §3.11.2,
  the proof of Theorem 3.11.2 (Step 3), p. 61.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The Laplacian form on an independent set.** If `S` is an independent set of `G` whose
vertices have degree at most `δ`, then on every vector `x` supported on `S` the Laplacian form,
which is `∑_{v ∈ S} d(v) x_v²`, is at most `δ ‖x‖²`. -/
theorem IsIndepSet.dotProduct_mulVec_lapMatrix_le {S : Finset V} (hS : G.IsIndepSet (S : Set V))
    {δ : ℝ} (hδ : ∀ v ∈ S, (G.degree v : ℝ) ≤ δ) {x : V → ℝ} (hx : ∀ v ∉ S, x v = 0) :
    x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) ≤ δ * (x ⬝ᵥ x) := by
  simp only [dotProduct, mul_sum]
  refine sum_le_sum fun v _ ↦ ?_
  by_cases hv : v ∈ S
  · -- Every neighbour of a vertex of `S` lies outside `S`, where `x` vanishes.
    rw [lapMatrix_mulVec_apply, sum_eq_zero fun w hw ↦ hx w fun hwS ↦
      hS (mem_coe.2 hv) (mem_coe.2 hwS) (G.ne_of_adj ((G.mem_neighborFinset v w).1 hw))
        ((G.mem_neighborFinset v w).1 hw), sub_zero]
    nlinarith [hδ v hv, mul_self_nonneg (x v)]
  · simp [hx v hv]

/-- **An independent set bounds an eigenvalue from above.** If `S` is an independent set of `G`
whose vertices have degree at most `δ`, then the Laplacian eigenvalue at every index `i` with
`n ≤ i + #S` is at most `δ`: on the `#S`-dimensional space of vectors supported on `S` the
Laplacian form is `∑_{v ∈ S} d(v) x_v² ≤ δ ‖x‖²` (Courant–Fischer). -/
theorem IsIndepSet.lapEigenvalues_le {S : Finset V} (hS : G.IsIndepSet (S : Set V)) {δ : ℝ}
    (hδ : ∀ v ∈ S, (G.degree v : ℝ) ≤ δ) {i : Fin (Fintype.card V)}
    (hi : Fintype.card V ≤ i + #S) : G.lapEigenvalues i ≤ δ := by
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
      simpa only [star_trivial, RCLike.re_to_real] using
        hS.dotProduct_mulVec_lapMatrix_le hδ (hF a))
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

end SimpleGraph

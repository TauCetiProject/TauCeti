/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Expanders.Bipartite.Mixing
import TauCeti.Analysis.Real.Sqrt

/-!
# The edge-set lemma for bipartite expanders

Let `R : V × P → U × P` be a bijective `D`-regular bipartite multigraph with `n` left vertices
and second singular value `σ₂`. For sets `S` of left and `T` of right vertices, write `e(S, T)`
for the number of edges with left end in `S` and right end in `T`.

The mixing lemma and the inequality `√(|S| |T|) ≤ (|S| + |T|) / 2` bound the average degree of
the subgraph spanned by `S ∪ T`:

  `e(S, T) ≤ D |S| |T| / n + σ₂ (|S| + |T|) / 2`.

From this bound follows the edge-set lemma: if `D ≥ 1`, `δ₀ > 0`, `σ₂ ≤ ε D` and `ε ≤ δ₀ / 3`,
and a set `F` of edges has its left ends in a set `S` with `|S| ≤ δ₀ n / 9`, then at most
`(3/4) |S|` right vertices have at least `δ₀ D / 2` of their ports on edges of `F`. The
analysis of decoding procedures for Tanner codes on expanders rests on this statement.

## Main results

* `TauCeti.card_edges_le_add_secondSingularValue_mul`: the bound on the average degree.
* `TauCeti.sum_card_filter_mem_le_card_edges_image_fst`: the ports of the right vertices of `T`
  on edges of `F` are at most `e(S, T)` for the set `S` of left ends of `F`.
* `TauCeti.card_le_of_card_image_fst_le`: the edge-set lemma.

## References

* D. A. Spielman, *Spectral and Algebraic Graph Theory*, draft of April 2, 2025, Corollary 29.1.4
  and Lemma 29.5.1.
-/

public section

open Finset

namespace TauCeti

variable {U V P : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype P]

/-- **The average-degree bound.** For a bijective `R` with `D` ports, `n` left vertices and
second singular value `σ₂`, the number `e(S, T)` of edges with left end in `S` and right end in
`T` satisfies `e(S, T) ≤ D |S| |T| / n + σ₂ (|S| + |T|) / 2`. -/
theorem card_edges_le_add_secondSingularValue_mul {R : V × P → U × P} (hR : Function.Bijective R)
    (S : Finset U) (T : Finset V) :
    (#{p : V × P | (R p).1 ∈ S ∧ p.1 ∈ T} : ℝ) ≤
      Fintype.card P * #S * #T / Fintype.card U + secondSingularValue R * (#S + #T) / 2 := by
  have h := (le_abs_self _).trans (abs_card_edges_sub_le hR S T)
  have hsqrt : √((#S : ℝ) * #T) ≤ (#S + #T) / 2 := Real.sqrt_mul_le_half_add (by positivity)
  have := mul_le_mul_of_nonneg_left hsqrt (secondSingularValue_nonneg R)
  linarith

omit [Fintype U] in
/-- For a set `F` of edges with set of left ends `S`, the number of ports of the right vertices
of `T` that lie on edges of `F` is at most the number `e(S, T)` of edges with left end in `S` and
right end in `T`. -/
theorem sum_card_filter_mem_le_card_edges_image_fst [DecidableEq P] (R : V × P → U × P)
    (F : Finset (U × P)) (T : Finset V) :
    ∑ v ∈ T, #{j : P | R (v, j) ∈ F} ≤
      #{p : V × P | (R p).1 ∈ F.image Prod.fst ∧ p.1 ∈ T} := by
  rw [card_edges_eq_sum]
  refine Finset.sum_le_sum fun v _ ↦ Finset.card_le_card ?_
  intro j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Finset.mem_image_of_mem Prod.fst

/-- **The edge-set lemma.** Let `R` be bijective with `D ≥ 1` ports and `n` left vertices, let
`δ₀ > 0`, `σ₂ ≤ ε D` and `ε ≤ δ₀ / 3`. For a set `F` of edges, let `S` be the set of left ends
of edges of `F` and `T` the set of right vertices with at least `δ₀ D / 2` of their ports on
edges of `F`. If `|S| ≤ δ₀ n / 9`, then `|T| ≤ (3/4) |S|`. -/
theorem card_le_of_card_image_fst_le [DecidableEq P] [Nonempty P] (R : V × P → U × P)
    (hR : Function.Bijective R) {δ₀ ε : ℝ} (hδ₀ : 0 < δ₀)
    (hσ : secondSingularValue R ≤ ε * Fintype.card P) (hε : ε ≤ δ₀ / 3) (F : Finset (U × P))
    (hS : (#(F.image Prod.fst) : ℝ) ≤ δ₀ * Fintype.card U / 9) :
    (#{v : V | δ₀ * Fintype.card P / 2 ≤ (#{j : P | R (v, j) ∈ F} : ℝ)} : ℝ) ≤
      3 / 4 * #(F.image Prod.fst) := by
  set S := F.image Prod.fst
  set T : Finset V := {v : V | δ₀ * Fintype.card P / 2 ≤ (#{j : P | R (v, j) ∈ F} : ℝ)}
  set D : ℝ := (Fintype.card P : ℝ)
  have hD : 0 < D := by simp [D, Fintype.card_pos]
  have hs : (0 : ℝ) ≤ #S := by positivity
  have ht : (0 : ℝ) ≤ #T := by positivity
  -- Lower bound: every right vertex of `T` has at least `δ₀ D / 2` ports on edges of `F`.
  have hlow : (#T : ℝ) * (δ₀ * D / 2) ≤ #{p : V × P | (R p).1 ∈ S ∧ p.1 ∈ T} := by
    calc (#T : ℝ) * (δ₀ * D / 2) ≤ ∑ v ∈ T, (#{j : P | R (v, j) ∈ F} : ℝ) := by
          rw [← nsmul_eq_mul]
          -- `T` is a filter of `univ`, so `Finset.mem_filter` gives the threshold for `v ∈ T`.
          exact Finset.card_nsmul_le_sum T _ _ fun v hv ↦ (Finset.mem_filter.mp hv).2
      _ ≤ _ := mod_cast sum_card_filter_mem_le_card_edges_image_fst R F T
  -- Upper bound from the average-degree bound, `|S| ≤ δ₀ n / 9` and `σ₂ ≤ δ₀ D / 3`.
  have hup := card_edges_le_add_secondSingularValue_mul hR S T
  have hfirst : D * #S * #T / Fintype.card U ≤ δ₀ * D * #T / 9 := by
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
    calc D * #S * #T = D * #T * #S := by ring
      _ ≤ D * #T * (δ₀ * Fintype.card U / 9) := by gcongr
      _ = δ₀ * D * #T / 9 * Fintype.card U := by ring
  have hσ' : secondSingularValue R * (#S + #T) / 2 ≤ δ₀ / 3 * D * (#S + #T) / 2 := by
    have : secondSingularValue R ≤ δ₀ / 3 * D := hσ.trans (by gcongr)
    gcongr
  have hmain : δ₀ * D * (4 * #T) ≤ δ₀ * D * (3 * #S) := by linarith
  have := le_of_mul_le_mul_left hmain (by positivity)
  linarith

end TauCeti

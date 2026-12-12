/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Expanders.Bipartite.Mixing

/-!
# The edge-set lemma for bipartite expanders

Let `R : V × P → U × P` be a bijective `D`-regular bipartite multigraph with `n` left vertices
and second singular value `σ₂`. For sets `S` of left and `T` of right vertices, write `e(S, T)`
for the number of edges with left end in `S` and right end in `T`.

The edge-count bound `TauCeti.card_edges_le_add_secondSingularValue_mul` gives
`e(S, T) ≤ D |S| |T| / n + σ₂ (|S| + |T|) / 2`. If `D ≥ 1`, `δ₀ > 0`, `σ₂ ≤ δ₀ D / 3`,
`|S| ≤ δ₀ n / 9` and `|T| δ₀ D / 2 ≤ e(S, T)`, then `|T| ≤ (3/4) |S|`.

From this bound follows the edge-set lemma: if `D ≥ 1`, `δ₀ > 0`, `σ₂ ≤ ε D` and `ε ≤ δ₀ / 3`,
and `S` is the set of left ends of the edges of a set `F` of edges with `|S| ≤ δ₀ n / 9`, then at
most `(3/4) |S|` right vertices have at least `δ₀ D / 2` of their ports on edges of `F`. The
analysis of decoding procedures for Tanner codes on expanders rests on this statement.

## Main results

* `TauCeti.card_le_mul_card_of_mul_le_card_edges`: the bound `|T| ≤ (3/4) |S|` for arbitrary
  sets `S` and `T` with `|T| δ₀ D / 2 ≤ e(S, T)`.
* `TauCeti.card_filter_le_mul_card_image_fst`: the edge-set lemma.

## References

* D. A. Spielman, *Spectral and Algebraic Graph Theory*, draft of April 2, 2025, Corollary 29.1.4
  and Lemma 29.5.1.
-/

public section

open Finset

namespace TauCeti

variable {U V P : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype P]

/-- Let `R` be bijective with `D ≥ 1` ports and `n` left vertices, let `δ₀ > 0` and
`σ₂ ≤ δ₀ D / 3`. Let `S` be a set of left vertices with `|S| ≤ δ₀ n / 9` and `T` a set of right
vertices with `|T| δ₀ D / 2 ≤ e(S, T)`. Then `|T| ≤ (3/4) |S|`. -/
theorem card_le_mul_card_of_mul_le_card_edges [Nonempty P] {R : V × P → U × P}
    (hR : Function.Bijective R) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hσ : secondSingularValue R ≤ δ₀ / 3 * Fintype.card P) {S : Finset U} {T : Finset V}
    (hS : (#S : ℝ) ≤ δ₀ * Fintype.card U / 9)
    (hT : (#T : ℝ) * (δ₀ * Fintype.card P / 2) ≤ #{p : V × P | (R p).1 ∈ S ∧ p.1 ∈ T}) :
    (#T : ℝ) ≤ 3 / 4 * #S := by
  set D : ℝ := (Fintype.card P : ℝ)
  have hD : 0 < D := by simp [D, Fintype.card_pos]
  -- Upper bound from the edge-count bound, `|S| ≤ δ₀ n / 9` and `σ₂ ≤ δ₀ D / 3`.
  have hup := card_edges_le_add_secondSingularValue_mul hR S T
  have hfirst : D * #S * #T / Fintype.card U ≤ δ₀ * D * #T / 9 := by
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
    calc D * #S * #T = D * #T * #S := by ring
      _ ≤ D * #T * (δ₀ * Fintype.card U / 9) := by gcongr
      _ = δ₀ * D * #T / 9 * Fintype.card U := by ring
  have hσ' : secondSingularValue R * (#S + #T) / 2 ≤ δ₀ / 3 * D * (#S + #T) / 2 := by gcongr
  have hmain : δ₀ * D * (4 * #T) ≤ δ₀ * D * (3 * #S) := by linarith
  have := le_of_mul_le_mul_left hmain (by positivity)
  linarith

/-- **The edge-set lemma.** Let `R` be bijective with `D ≥ 1` ports and `n` left vertices, let
`δ₀ > 0`, `σ₂ ≤ ε D` and `ε ≤ δ₀ / 3`. For a set `F` of edges, let `S` be the set of left ends
of edges of `F` and `T` the set of right vertices with at least `δ₀ D / 2` of their ports on
edges of `F`. If `|S| ≤ δ₀ n / 9`, then `|T| ≤ (3/4) |S|`. -/
theorem card_filter_le_mul_card_image_fst [DecidableEq P] [Nonempty P] (R : V × P → U × P)
    (hR : Function.Bijective R) {δ₀ ε : ℝ} (hδ₀ : 0 < δ₀)
    (hσ : secondSingularValue R ≤ ε * Fintype.card P) (hε : ε ≤ δ₀ / 3) (F : Finset (U × P))
    (hS : (#(F.image Prod.fst) : ℝ) ≤ δ₀ * Fintype.card U / 9) :
    (#{v : V | δ₀ * Fintype.card P / 2 ≤ (#{j : P | R (v, j) ∈ F} : ℝ)} : ℝ) ≤
      3 / 4 * #(F.image Prod.fst) := by
  refine card_le_mul_card_of_mul_le_card_edges hR hδ₀ (hσ.trans (by gcongr)) hS ?_
  -- Each port on an edge of `F` has its left end in the set of left ends of `F`.
  calc _ ≤ ∑ v ∈ {v : V | δ₀ * Fintype.card P / 2 ≤ (#{j : P | R (v, j) ∈ F} : ℝ)},
        (#{j : P | R (v, j) ∈ F} : ℝ) := by
        rw [← nsmul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ fun v hv ↦ by
          simpa only [Finset.mem_filter_univ] using hv
    _ ≤ _ := by
        rw [card_edges_eq_sum]
        push_cast
        exact Finset.sum_le_sum fun v _ ↦ mod_cast Finset.card_le_card
          (Finset.monotone_filter_right _ fun _ _ h ↦ Finset.mem_image_of_mem Prod.fst h)

end TauCeti

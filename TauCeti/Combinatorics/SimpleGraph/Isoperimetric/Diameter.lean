/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import TauCeti.Combinatorics.SimpleGraph.Isoperimetric

/-!
# Expansion bounds the diameter

A graph on `n` vertices with maximum degree `D` and isoperimetric constant at least `ε > 0`
has diameter at most `2 log n / log (1 + ε / D)`. The balls around a vertex grow by the factor
`1 + ε / D` as long as they contain at most half of the vertices, so a ball of radius at most
`log n / log (1 + ε / D)` contains more than half of them, and two such balls meet.

## Main results

* `SimpleGraph.mul_card_ball_le_card_ball_succ`: if a ball `B` around a vertex has
  `2 |B| ≤ n`, the ball of the next radius has at least `(1 + ε / D) |B|` vertices, for every
  `ε ≤ h(G)`.
* `SimpleGraph.pow_le_card_ball`: hence, while all smaller balls hold at most half of the
  vertices, the ball of radius `r` has at least `(1 + ε / D)^r` vertices, for `0 ≤ ε ≤ h(G)`.
* `SimpleGraph.diam_le_of_le_isoperimetricConstant`: the diameter bound.

## References

* M. Krebs and A. Shaheen, *Expander Families and Cayley Graphs: A Beginner's Guide*, Oxford
  University Press (2011), Lemma 4.5 and Proposition 4.6, p. 97, which state the bound for
  `D`-regular graphs with `ε = h(G)`.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The balls of `G` grow by the factor `1 + ε / D` while they hold at most half of the
vertices: if the ball `B` of radius `r` around `v` has `2 |B| ≤ n`, then the ball of radius
`r + 1` has at least `(1 + ε / D) |B|` vertices, for every `ε ≤ h(G)`, where `D` is the maximum
degree. -/
theorem mul_card_ball_le_card_ball_succ {ε : ℝ} (hh : ε ≤ G.isoperimetricConstant) (v : V) (r : ℕ)
    (hr : 2 * #{w | G.dist v w ≤ r} ≤ Fintype.card V) :
    (1 + ε / G.maxDegree) * #{w | G.dist v w ≤ r} ≤ #{w | G.dist v w ≤ r + 1} := by
  set B : Finset V := {w | G.dist v w ≤ r}
  set B' : Finset V := {w | G.dist v w ≤ r + 1}
  have hB : B.Nonempty := ⟨v, by simp [B]⟩
  have hBB' : B ⊆ B' := fun w hw ↦ by
    simp only [B, B', mem_filter, mem_univ, true_and] at hw ⊢; omega
  have hbd : #(G.edgeBoundary B) ≤ G.maxDegree * #(B' \ B) :=
    G.card_edgeBoundary_le_maxDegree_mul fun a b ha hb hab ↦ by
      simp only [B, B', mem_sdiff, mem_filter, mem_univ, true_and] at ha hb ⊢
      rcases hab.diff_dist_adj (u := v) with h | h | h <;> omega
  have hpos : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hiso : ε * #B ≤ #(G.edgeBoundary B) :=
    (mul_le_mul_of_nonneg_right hh hpos.le).trans
      ((le_div_iff₀ hpos).1 (G.isoperimetricConstant_le hB hr))
  have hsub : ((#(B' \ B) : ℕ) : ℝ) = #B' - #B := by
    rw [card_sdiff_of_subset hBB', Nat.cast_sub (card_le_card hBB')]
  rcases (Nat.zero_le G.maxDegree).eq_or_lt with hD | hD
  · rw [← hD, Nat.cast_zero, div_zero, add_zero, one_mul]
    exact_mod_cast card_le_card hBB'
  have hD' : (0 : ℝ) < G.maxDegree := by exact_mod_cast hD
  have hbd' : ε * #B ≤ G.maxDegree * (#B' - #B) := by
    rw [← hsub]; exact hiso.trans (by exact_mod_cast hbd)
  have : ε / G.maxDegree * #B ≤ #B' - #B := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hD']
    linarith
  linarith

/-- While all smaller balls hold at most half of the vertices, the ball of radius `r` around `v`
has at least `(1 + ε / D)^r` vertices, for `0 ≤ ε ≤ h(G)`. -/
theorem pow_le_card_ball {ε : ℝ} (hε : 0 ≤ ε) (hh : ε ≤ G.isoperimetricConstant) (v : V) :
    ∀ r : ℕ, (∀ s < r, 2 * #{w | G.dist v w ≤ s} ≤ Fintype.card V) →
      (1 + ε / G.maxDegree) ^ r ≤ #{w | G.dist v w ≤ r}
  | 0, _ => by
    rw [pow_zero, Nat.one_le_cast]
    exact one_le_card.2 ⟨v, by simp⟩
  | r + 1, hr => by
    have ih := pow_le_card_ball hε hh v r fun s hs ↦ hr s (by omega)
    rw [pow_succ, mul_comm]
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans
      (G.mul_card_ball_le_card_ball_succ hh v r (hr r (by omega)))

/-- **Expansion bounds the diameter.** A graph on `n` vertices with maximum degree `D` and
`0 < ε ≤ h(G)` has diameter at most `2 log n / log (1 + ε / D)`. The hypotheses make the graph
connected, with `n ≥ 2` and `D ≥ 1`, since `h(G) = 0` otherwise. -/
theorem diam_le_of_le_isoperimetricConstant {ε : ℝ} (hε : 0 < ε)
    (hh : ε ≤ isoperimetricConstant G) :
    (G.diam : ℝ) ≤ 2 * Real.log (Fintype.card V) / Real.log (1 + ε / G.maxDegree) := by
  have hV : 2 ≤ Fintype.card V := by
    by_contra! hV
    rw [G.isoperimetricConstant_of_card_lt_two hV] at hh
    linarith
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hG : G.Connected := (G.isoperimetricConstant_pos_iff_connected hV).1 (hε.trans_le hh)
  have hD : (0 : ℝ) < G.maxDegree := hε.trans_le <| hh.trans <|
    (G.isoperimetricConstant_le_degree hne.some).trans
      (by exact_mod_cast G.degree_le_maxDegree hne.some)
  set c : ℝ := 1 + ε / G.maxDegree
  have hc : 1 < c := by simp only [c]; linarith [div_pos hε hD]
  have hlc : 0 < Real.log c := Real.log_pos hc
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  set m : ℕ := ⌊Real.log (Fintype.card V) / Real.log c⌋₊
  have hm : (m : ℝ) ≤ Real.log (Fintype.card V) / Real.log c :=
    Nat.floor_le (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Fintype.card V)))
      hlc.le)
  have hpow : (Fintype.card V : ℝ) < c ^ (m + 1) := by
    rw [← Real.log_lt_log_iff hn (by positivity), Real.log_pow, ← div_lt_iff₀ hlc]
    exact_mod_cast Nat.lt_floor_add_one _
  -- Some ball of radius at most `m` around each vertex holds more than half of the vertices.
  have hball (v : V) : ∃ s ≤ m, Fintype.card V < 2 * #{w | G.dist v w ≤ s} := by
    by_contra! H
    have := pow_le_card_ball G hε.le hh v (m + 1) fun s hs ↦ H s (by omega)
    have := card_le_univ ({w | G.dist v w ≤ m + 1} : Finset V)
    have : (#({w | G.dist v w ≤ m + 1} : Finset V) : ℝ) ≤ Fintype.card V := by exact_mod_cast this
    linarith
  obtain ⟨u, w, huw⟩ := G.exists_dist_eq_diam
  obtain ⟨s, hs, hus⟩ := hball u
  obtain ⟨s', hs', hws⟩ := hball w
  obtain ⟨z, hz⟩ := inter_nonempty_of_card_lt_card_add_card (subset_univ _) (subset_univ _)
    (by rw [card_univ]; omega : #(univ : Finset V) < #({x | G.dist u x ≤ s} : Finset V) +
      #({x | G.dist w x ≤ s'} : Finset V))
  simp only [mem_inter, mem_filter, mem_univ, true_and] at hz
  have hdist : G.diam ≤ 2 * m := by
    rw [← huw]
    have := hG.dist_triangle (u := u) (v := z) (w := w)
    rw [dist_comm (u := z)] at this
    omega
  calc (G.diam : ℝ) ≤ 2 * m := by exact_mod_cast hdist
    _ ≤ 2 * (Real.log (Fintype.card V) / Real.log c) := by linarith
    _ = _ := by rw [mul_div_assoc]

end SimpleGraph

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics
public import TauCeti.Combinatorics.SimpleGraph.Cayley.Diameter
public import TauCeti.Combinatorics.SimpleGraph.Isoperimetric.Diameter

/-!
# The abelian obstruction to expansion

Cayley graphs of commutative groups with connection sets of bounded size are not expanders.
In a commutative group the order of the steps of a walk does not matter, so the ball of radius
`D` in the Cayley graph of a symmetric set `S` of `d` elements consists of the products
`∏ s ^ c s` over `s ∈ S` with exponents `c s ≤ D`. A connected such graph of diameter `D`
therefore has at most `(D + 1) ^ d` vertices: its diameter is at least `|G| ^ (1 / d) - 1`, a
power of the number of vertices. A graph of bounded degree with isoperimetric constant at
least `ε > 0` has diameter logarithmic in the number of vertices, so it cannot be a large
abelian Cayley graph.

The statements are given for `SimpleGraph.mulCayley` on commutative groups and, through
`to_additive`, for `SimpleGraph.addCayley` on additive commutative groups.

## Main results

* `TauCeti.card_le_of_le_isoperimetricConstant_mulCayley`: if the Cayley graph of a finite
  commutative group `G` with a connection set of at most `k` elements has isoperimetric constant
  at least `ε > 0`, then `|G| ≤ (2 log |G| / log (1 + ε / (2 k)) + 1) ^ (2 k)`.
* `TauCeti.exists_forall_isoperimetricConstant_mulCayley_lt`,
  `TauCeti.exists_forall_isoperimetricConstant_addCayley_lt`: for every `k` and `ε > 0`, every
  Cayley graph of a large enough finite commutative group with a connection set of at most `k`
  elements has isoperimetric constant below `ε`.

## References

* M. Krebs and A. Shaheen, *Expander Families and Cayley Graphs: A Beginner's Guide*, Oxford
  University Press (2011), Proposition 4.25 and Corollary 4.26, p. 104.
* A. Lubotzky, *Discrete Groups, Expanding Graphs and Invariant Measures*, Progress in
  Mathematics 125, Birkhäuser (1994), Proposition 3.3.7, p. 33.
-/

public section

open SimpleGraph Finset
open scoped Pointwise

namespace TauCeti

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- **Expanding abelian Cayley graphs are small.** If the Cayley graph of a finite commutative
group `G` with a connection set of at most `k` elements has isoperimetric constant at least
`ε > 0`, then `|G| ≤ (2 log |G| / log (1 + ε / (2 k)) + 1) ^ (2 k)`. -/
@[to_additive /-- **Expanding abelian Cayley graphs are small.** If the additive Cayley graph of
a finite commutative group `A` with a connection set of at most `k` elements has isoperimetric
constant at least `ε > 0`, then `|A| ≤ (2 log |A| / log (1 + ε / (2 k)) + 1) ^ (2 k)`. -/]
theorem card_le_of_le_isoperimetricConstant_mulCayley (S : Finset G)
    [DecidableRel (mulCayley (S : Set G)).Adj] {k : ℕ} (hk : #S ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hh : ε ≤ (mulCayley (S : Set G)).isoperimetricConstant) :
    (Fintype.card G : ℝ) ≤
      (2 * Real.log (Fintype.card G) / Real.log (1 + ε / (2 * k)) + 1) ^ (2 * k) := by
  have hV : 2 ≤ Fintype.card G := by
    by_contra! hV
    rw [isoperimetricConstant_of_card_lt_two _ hV] at hh
    linarith
  have hconn : (mulCayley (S : Set G)).Connected :=
    (isoperimetricConstant_pos_iff_connected _ hV).1 (hε.trans_le hh)
  have hgraph : mulCayley ((S ∪ S⁻¹ : Finset G) : Set G) = mulCayley (S : Set G) := by
    simp [mulCayley_union, mulCayley_inv]
  have hT : #(S ∪ S⁻¹) ≤ 2 * k := (Finset.card_union_le _ _).trans (by rw [card_inv]; omega)
  have hcard := card_le_diam_mulCayley_add_one_pow (S := S ∪ S⁻¹)
    (by ext x; simp [or_comm]) (by rw [hgraph]; exact hconn)
  rw [hgraph] at hcard
  have hΔ : (mulCayley (S : Set G)).maxDegree ≤ 2 * k :=
    maxDegree_le_of_forall_degree_le _ _ fun v ↦ le_trans (by convert degree_mulCayley_le S v) hT
  have hΔ0 : (0 : ℝ) < (mulCayley (S : Set G)).maxDegree := hε.trans_le <| hh.trans <|
    (isoperimetricConstant_le_degree _ 1).trans (by exact_mod_cast degree_le_maxDegree _ 1)
  have hΔ' : ((mulCayley (S : Set G)).maxDegree : ℝ) ≤ 2 * k := by exact_mod_cast hΔ
  have hk0 : (0 : ℝ) < 2 * k := hΔ0.trans_le hΔ'
  have hlog : Real.log (1 + ε / (2 * k)) ≤
      Real.log (1 + ε / (mulCayley (S : Set G)).maxDegree) :=
    Real.log_le_log (by positivity) (by gcongr)
  have hdiam : ((mulCayley (S : Set G)).diam : ℝ) ≤
      2 * Real.log (Fintype.card G) / Real.log (1 + ε / (2 * k)) :=
    (diam_le_of_le_isoperimetricConstant _ hε hh).trans <|
      div_le_div_of_nonneg_left (by positivity)
        (Real.log_pos (by linarith [div_pos hε hk0])) hlog
  calc (Fintype.card G : ℝ) ≤ (((mulCayley (S : Set G)).diam : ℝ) + 1) ^ #(S ∪ S⁻¹) := by
        exact_mod_cast hcard
    _ ≤ (((mulCayley (S : Set G)).diam : ℝ) + 1) ^ (2 * k) :=
        pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (mulCayley (S : Set G)).diam]) hT
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _

/-- **No abelian expanders.** For every `k` and `ε > 0`, every Cayley graph of a large enough
finite commutative group with a connection set of at most `k` elements has isoperimetric
constant below `ε`. No symmetry or connectedness is assumed: a disconnected graph has
isoperimetric constant `0`. -/
@[to_additive /-- **No abelian expanders.** For every `k` and `ε > 0`, every additive Cayley
graph of a large enough finite commutative group with a connection set of at most `k` elements
has isoperimetric constant below `ε`. No symmetry or connectedness is assumed: a disconnected
graph has isoperimetric constant `0`. -/]
theorem exists_forall_isoperimetricConstant_mulCayley_lt (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (S : Finset G)
      [DecidableRel (mulCayley (S : Set G)).Adj], #S ≤ k → N ≤ Fintype.card G →
        (mulCayley (S : Set G)).isoperimetricConstant < ε := by
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually
      (Real.eventually_mul_log_add_one_pow_lt (2 / Real.log (1 + ε / (2 * k))) (2 * k)))
  refine ⟨N, fun G _ _ _ S _ hk hcard ↦ ?_⟩
  by_contra! hh
  have h := card_le_of_le_isoperimetricConstant_mulCayley S hk hε hh
  rw [mul_div_right_comm] at h
  exact (hN _ hcard).not_ge h

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Flap
public import TauCeti.Combinatorics.SimpleGraph.Minor.Basic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Combinatorics.SimpleGraph.BalancedSeparator.Haven
import TauCeti.Combinatorics.SimpleGraph.BalancedSeparator.Separation

/-!
# The separator theorem for graphs with an excluded minor

Let `G` be a graph on `n` vertices that does not have a given graph on `h` vertices, for instance
the complete graph, as a minor, and give its vertices nonnegative weights with total `W`. The
theorem of Alon, Seymour and Thomas states that at most `h ^ (3 / 2) * n ^ (1 / 2)` vertices can be
deleted so that every component of the rest has weight at most `W / 2`.

If no such set exists, then every set `X` of at most `h ^ (3 / 2) * n ^ (1 / 2)` vertices has a flap
of weight more than `W / 2`. Two such flaps would meet, so it is unique, and these heavy flaps form
a haven. A haven of this order gives a covey with `h` members, which has every graph on `h` vertices
as a minor.

The theorem is also stated for separations: the vertices are covered by two sets `A` and `B` with
no edge between `A \ B` and `B \ A`, each of these two differences has weight at most `2 * W / 3`,
and `A ∩ B` has at most `h ^ (3 / 2) * n ^ (1 / 2)` vertices.

Sizes are counted by `Set.ncard` and `Nat.card`, which are `0` for infinite sets, so the results are
of interest for finite graphs only.

## Main results

* `SimpleGraph.exists_forall_isFlap_finsum_le_half`: the separator theorem, for flaps.
* `SimpleGraph.exists_separation_finsum_le`: the separator theorem, for separations.

## References

* N. Alon, P. Seymour and R. Thomas, *A separator theorem for nonplanar graphs*,
  J. Amer. Math. Soc. 3 (1990), 801-808, <https://doi.org/10.1090/S0894-0347-1990-1065053-0>,
  items (1.2) and (1.4).
-/

public section

open Set TauCeti

namespace SimpleGraph

variable {V U : Type*} [Finite U] {G : SimpleGraph V} {H : SimpleGraph U} {w : V → ℝ}

/-- **The separator theorem of Alon, Seymour and Thomas**. Let `G` be a graph on `n` vertices that
does not have the graph `H` on `h` vertices as a minor. For every nonnegative weight on the
vertices, there is a set `X` of at most `h ^ (3 / 2) * n ^ (1 / 2)` vertices such that every
`X`-flap contains at most half of the total weight. -/
theorem exists_forall_isFlap_finsum_le_half (hG : ¬G.IsMinor H) (hw : 0 ≤ w) :
    ∃ X : Set V, (X.ncard : ℝ) ≤ (Nat.card U : ℝ) ^ (3 / 2 : ℝ) * √(Nat.card V) ∧
      ∀ C, G.IsFlap X C → ∑ᶠ v ∈ C, w v ≤ (∑ᶠ v, w v) / 2 := by
  obtain hV | hV := (finite_or_infinite V).symm
  · exact ⟨univ, by simp, by simp⟩
  by_contra! hX
  choose! β hβ using hX
  have hβ' : G.IsHaven ((Nat.card U : ℝ) ^ (3 / 2 : ℝ) * √(Nat.card V)) β := by
    refine ⟨fun X _ hX ↦ (hβ X hX).1, fun X Y hXY _ hY ↦ ?_⟩
    have hX := (Nat.cast_le.mpr (ncard_le_ncard hXY)).trans hY
    -- The flap of `X` containing `β Y` is heavy, so it is `β X`.
    obtain ⟨D, hD, hYD⟩ := (hβ Y hY).1.exists_superset hXY
    have hDw := finsum_mem_le_finsum_mem_of_subset hYD (toFinite _) fun v _ ↦ hw v
    exact (hβ X hX).1.eq_of_inter_nonempty hD (inter_nonempty_of_finsum_lt_add (g := w)
      (toFinite _) (fun v _ ↦ hw v) (by linarith [(hβ X hX).2, (hβ Y hY).2])) ▸ hYD
  obtain ⟨𝒞, h𝒞, hcard⟩ := hβ'.exists_isCovey_card_eq
  exact hG (h𝒞.isMinor ((Finite.equivFin U).trans (𝒞.equivFinOfCardEq hcard).symm).toEmbedding)

/-- **The separator theorem of Alon, Seymour and Thomas**, for separations. Let `G` be a graph on
`n` vertices that does not have the graph `H` on `h` vertices as a minor. For every nonnegative
weight on the vertices, the vertices are covered by two sets `A` and `B` with at most
`h ^ (3 / 2) * n ^ (1 / 2)` common vertices, with no edge between `A \ B` and `B \ A`, and with at
most two thirds of the total weight in each of these differences. -/
theorem exists_separation_finsum_le (hG : ¬G.IsMinor H) (hw : 0 ≤ w) :
    ∃ A B : Set V, A ∪ B = univ ∧
      ((A ∩ B).ncard : ℝ) ≤ (Nat.card U : ℝ) ^ (3 / 2 : ℝ) * √(Nat.card V) ∧
      (∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬G.Adj a b) ∧
      ∑ᶠ v ∈ A \ B, w v ≤ 2 * (∑ᶠ v, w v) / 3 ∧ ∑ᶠ v ∈ B \ A, w v ≤ 2 * (∑ᶠ v, w v) / 3 := by
  have hW : 0 ≤ 2 * (∑ᶠ v, w v) / 3 := by linarith [finsum_nonneg hw]
  obtain hV | hV := (finite_or_infinite V).symm
  · exact ⟨univ, univ, by simp, by simp, by simp, by simpa, by simpa⟩
  obtain ⟨X, hcard, hX⟩ := exists_forall_isFlap_finsum_le_half hG hw
  obtain ⟨A, B, hAB, rfl, h⟩ := (forall_isFlap_finsum_le_iff_exists_separation hw).mp
    fun C hC ↦ (hX C hC).trans (by linarith)
  exact ⟨A, B, hAB, hcard, h⟩

end SimpleGraph

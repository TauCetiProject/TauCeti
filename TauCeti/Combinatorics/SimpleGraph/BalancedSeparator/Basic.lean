/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Covey
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Flap
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Combinatorics.SimpleGraph.BalancedSeparator.Haven
import TauCeti.Combinatorics.SimpleGraph.BalancedSeparator.Separation

/-!
# The separator theorem for graphs without a complete minor

Let `G` be a graph on `n` vertices without a complete minor on `h` vertices, that is, without a
covey of `h` members, and give its vertices nonnegative weights with total `W`. The theorem of Alon,
Seymour and Thomas states that at most `h ^ (3 / 2) * n ^ (1 / 2)` vertices can be deleted so that
every component of the rest has weight at most `W / 2`.

If no such set exists, then every set `X` of at most `h ^ (3 / 2) * n ^ (1 / 2)` vertices has a flap
of weight more than `W / 2`. Two such flaps would meet, so it is unique, and these heavy flaps form
a haven. A haven of this order gives a covey with `h` members.

The theorem is also stated for separations: the vertices are covered by two sets `A` and `B` with
no edge between `A \ B` and `B \ A`, each of these two differences has weight at most `2 * W / 3`,
and `A ∩ B` has at most `h ^ (3 / 2) * n ^ (1 / 2)` vertices.

## Main results

* `SimpleGraph.exists_forall_isFlap_finsum_le_half`: the separator theorem, for flaps.
* `SimpleGraph.exists_separation_finsum_le`: the separator theorem, for separations.

## References

* N. Alon, P. Seymour and R. Thomas, *A separator theorem for nonplanar graphs*,
  J. Amer. Math. Soc. 3 (1990), 801-808, <https://doi.org/10.1090/S0894-0347-1990-1065053-0>,
  Theorem 1.2 and Proposition 1.3.
-/

public section

open Set TauCeti

namespace SimpleGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {w : V → ℝ}

/-- **The separator theorem of Alon, Seymour and Thomas**. Let `G` be a graph on `n` vertices
without a covey of `h` members, that is, without a complete minor on `h` vertices. For every
nonnegative weight on the vertices, there is a set `X` of at most `h ^ (3 / 2) * n ^ (1 / 2)`
vertices such that every `X`-flap contains at most half of the total weight. -/
theorem exists_forall_isFlap_finsum_le_half {h : ℕ} (hG : ¬∃ 𝒞, G.IsCovey 𝒞 ∧ 𝒞.card = h)
    (hw : 0 ≤ w) : ∃ X : Set V, (X.ncard : ℝ) ≤ (h : ℝ) ^ (3 / 2 : ℝ) * √(Nat.card V) ∧
      ∀ C, G.IsFlap X C → ∑ᶠ v ∈ C, w v ≤ (∑ᶠ v, w v) / 2 := by
  by_contra! hX
  choose! β hβ using hX
  refine hG (IsHaven.exists_isCovey_card_eq (β := β)
    ⟨fun X _ hX ↦ (hβ X hX).1, fun X Y hXY _ hY ↦ ?_⟩)
  have hX := (Nat.cast_le.mpr (ncard_le_ncard hXY)).trans hY
  -- The flap of `X` containing `β Y` is heavy, so it is `β X`.
  obtain ⟨D, hD, hYD⟩ := (hβ Y hY).1.exists_superset hXY
  have hDw := finsum_mem_le_finsum_mem_of_subset hYD (toFinite _) fun v _ ↦ hw v
  exact (hβ X hX).1.eq_of_inter_nonempty hD (inter_nonempty_of_finsum_lt_add (g := w) (toFinite _)
    (fun v _ ↦ hw v) (by linarith [(hβ X hX).2, (hβ Y hY).2])) ▸ hYD

/-- **The separator theorem of Alon, Seymour and Thomas**, for separations. Let `G` be a graph on
`n` vertices without a covey of `h` members, that is, without a complete minor on `h` vertices. For
every nonnegative weight on the vertices, the vertices are covered by two sets `A` and `B` with at
most `h ^ (3 / 2) * n ^ (1 / 2)` common vertices, with no edge between `A \ B` and `B \ A`, and with
at most two thirds of the total weight in each of these differences. -/
theorem exists_separation_finsum_le {h : ℕ} (hG : ¬∃ 𝒞, G.IsCovey 𝒞 ∧ 𝒞.card = h) (hw : 0 ≤ w) :
    ∃ A B : Set V, A ∪ B = univ ∧ ((A ∩ B).ncard : ℝ) ≤ (h : ℝ) ^ (3 / 2 : ℝ) * √(Nat.card V) ∧
      (∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬G.Adj a b) ∧
      ∑ᶠ v ∈ A \ B, w v ≤ 2 * (∑ᶠ v, w v) / 3 ∧ ∑ᶠ v ∈ B \ A, w v ≤ 2 * (∑ᶠ v, w v) / 3 := by
  obtain ⟨X, hcard, hX⟩ := exists_forall_isFlap_finsum_le_half hG hw
  have hW : 0 ≤ ∑ᶠ v, w v := finsum_nonneg hw
  obtain ⟨A, B, hAB, rfl, h⟩ := (forall_isFlap_finsum_le_iff_exists_separation hw).mp
    fun C hC ↦ (hX C hC).trans (by linarith)
  exact ⟨A, B, hAB, hcard, h⟩

end SimpleGraph

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Weighted
public import TauCeti.Combinatorics.MultiDigraph.RotationMap
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Neighbourhoods in the pairing model

In the pairing model (or configuration model) of a random `d`-regular multigraph, every vertex of
`V` carries a set `P` of `d` half-edges, and a perfect matching `D` of `V × P` joins the half-edges
in pairs. The graph is `TauCeti.MultiDigraph.ofRotationMap D.val`, whose two arcs for the
pair `{x, D.val x}` are opposite. This file computes, for one fixed matching, how far the
out-neighbourhood `N(S)` of a set `S` of vertices falls short of the upper bound `d * |S|` on its
size.

A pair of `D` is internal to `S` when both of its half-edges are at vertices of `S`. Every other
half-edge at `S` is joined to a half-edge at an outside vertex. Write

* `t` for the number `#(D.internalPairs S)` of internal pairs,
* `r` for `(ofRotationMap D.val).repeatCount S`, the number of half-edges at `S` joined to the
  outside minus the number of outside vertices they reach,
* `c` for `#(N(S) ∩ S)`, the number of vertices of `S` with a half-edge in an internal pair
  (`TauCeti.PerfectMatching.mem_outNeighborFinset_iff_exists_mem_internalPairs`).

Then `d * |S| - |N(S)| = (t + r) + (t - c)`
(`TauCeti.PerfectMatching.card_mul_card_sub_card_outNeighborFinset`). So if the
deficiency exceeds `(a + b) * |S|` with `0 ≤ b`, then either `t + r > a * |S|`, or some subset `U`
of `S`, namely `N(S) ∩ S`, contains more than `(1 + b) * |U|` internal pairs
(`TauCeti.PerfectMatching.lt_or_exists_subset_of_lt_card_mul_card_sub`). To show that a uniformly
random matching gives a vertex expander, it is enough to bound the probabilities of these two
events.

## References

* B. Bollobás, *A probabilistic proof of an asymptotic formula for the number of labelled regular
  graphs*, European J. Combin. 1 (1980), 311-316 (the pairing model).
* S. Vadhan, *Pseudorandomness*, Foundations and Trends in Theoretical Computer Science 7 (2012),
  Chapter 4 (vertex expansion of random regular graphs).
-/

public section

open Finset

namespace TauCeti

namespace PerfectMatching

open MultiDigraph

variable {V P : Type*} [Fintype V] [Fintype P] [DecidableEq V] [DecidableEq P]
  (D : PerfectMatching (V × P)) (S : Finset V)

section InternalPairs

/-- The pairs of a perfect matching of the half-edges `V × P` whose two half-edges are both at
vertices of `S`. A pair joining two half-edges at the same vertex of `S` is included. -/
def internalPairs : Finset (Sym2 (V × P)) :=
  D.edgeFinset ∩ (S ×ˢ univ).sym2

variable {D S} {T : Finset V}

@[simp]
theorem mem_internalPairs {e : Sym2 (V × P)} :
    e ∈ D.internalPairs S ↔ e ∈ D.edgeFinset ∧ ∀ x ∈ e, x.1 ∈ S := by
  simp [internalPairs, mem_sym2_iff]

/-- The pair of a half-edge `x` is internal to `S` exactly when `x` and its partner are both at
vertices of `S`. -/
theorem mk_apply_mem_internalPairs {x : V × P} :
    s(x, D.val x) ∈ D.internalPairs S ↔ x.1 ∈ S ∧ (D.val x).1 ∈ S := by
  simp

theorem internalPairs_mono (h : S ⊆ T) : D.internalPairs S ⊆ D.internalPairs T :=
  fun _ he ↦ mem_internalPairs.2 ((mem_internalPairs.1 he).imp_right fun hS x hx ↦ h (hS x hx))

variable (D S)

@[simp]
theorem internalPairs_empty : D.internalPairs ∅ = ∅ := by
  simp [internalPairs]

/-- Every pair of the matching is internal to the set of all vertices. -/
@[simp]
theorem internalPairs_univ : D.internalPairs univ = D.edgeFinset := by
  ext
  simp

/-- The arcs from `S` to `S` number exactly twice the internal pairs. -/
theorem two_mul_card_internalPairs :
    2 * #(D.internalPairs S) = #((ofRotationMap D.val).interedges S S) := by
  rw [internalPairs, two_mul_card_edgeFinset_inter_sym2]
  congr 1
  ext x
  simp

/-- The half-edges at `S` are the two halves of each internal pair and those joined to the
outside. -/
theorem two_mul_card_internalPairs_add_card_interedges_compl :
    2 * #(D.internalPairs S) + #((ofRotationMap D.val).interedges S Sᶜ) =
      Fintype.card P * #S := by
  rw [two_mul_card_internalPairs, card_interedges_add_card_interedges_compl]
  simp [mul_comm]

end InternalPairs

section Neighborhood

variable {S} in
/-- A vertex of `S` is an out-neighbour of `S` exactly when one of its half-edges belongs to an
internal pair. -/
theorem mem_outNeighborFinset_iff_exists_mem_internalPairs {v : V} (hv : v ∈ S) :
    v ∈ (ofRotationMap D.val).outNeighborFinset S ↔
      ∃ i, s((v, i), D.val (v, i)) ∈ D.internalPairs S := by
  simp only [mem_outNeighborFinset, ofRotationMap_src, ofRotationMap_tgt,
    mk_apply_mem_internalPairs]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(D.val x).2, hv, by simpa using hx⟩
  · rintro ⟨i, -, hi⟩
    exact ⟨D.val (v, i), hi, by simp⟩

/-- The number of vertices of `S` that are out-neighbours of `S` is at most twice the number of
internal pairs. -/
theorem card_outNeighborFinset_inter_le_two_mul :
    #((ofRotationMap D.val).outNeighborFinset S ∩ S) ≤ 2 * #(D.internalPairs S) := by
  rw [two_mul_card_internalPairs]
  exact (ofRotationMap D.val).card_outNeighborFinset_inter_le_card_interedges S S

/-- Restricting to the vertices of `S` that meet an internal pair keeps every internal pair. -/
@[simp]
theorem internalPairs_outNeighborFinset_inter :
    D.internalPairs ((ofRotationMap D.val).outNeighborFinset S ∩ S) = D.internalPairs S := by
  refine (internalPairs_mono inter_subset_right).antisymm fun e he ↦ ?_
  obtain ⟨heD, heS⟩ := mem_internalPairs.1 he
  refine mem_internalPairs.2 ⟨heD, fun x hx ↦ mem_inter.2 ⟨?_, heS x hx⟩⟩
  rw [mem_outNeighborFinset_iff_exists_mem_internalPairs D (heS x hx)]
  exact ⟨x.2, D.eq_mk_of_mem_edgeFinset heD hx ▸ he⟩

end Neighborhood

section Deficiency

/-- **The deficiency identity in the pairing model.** With `t` internal pairs, `r` repeats and `c`
vertices of `S` that are out-neighbours of `S`, the out-neighbourhood of `S` falls short of
`|P| * |S|` by `(t + r) + (t - c)`. -/
theorem card_mul_card_sub_card_outNeighborFinset :
    (Fintype.card P * #S - #((ofRotationMap D.val).outNeighborFinset S) : ℤ) =
      (#(D.internalPairs S) + (ofRotationMap D.val).repeatCount S) +
        (#(D.internalPairs S) - #((ofRotationMap D.val).outNeighborFinset S ∩ S)) := by
  have h₁ := D.two_mul_card_internalPairs_add_card_interedges_compl S
  have h₂ := (ofRotationMap D.val).repeatCount_add_card_outNeighborFinset_sdiff S
  have h₃ := card_inter_add_card_sdiff ((ofRotationMap D.val).outNeighborFinset S) S
  zify at h₁ h₂ h₃
  linarith

/-- **Dichotomy for sets that expand badly.** If the out-neighbourhood of `S` falls short of
`|P| * |S|` by more than `(a + b) * |S|`, with `0 ≤ b`, then either `S` has more than `a * |S|`
internal pairs and repeats, or some subset `U` of `S` has more than `(1 + b) * |U|` internal
pairs. -/
theorem lt_or_exists_subset_of_lt_card_mul_card_sub {a b : ℝ} (hb : 0 ≤ b)
    (h : (a + b) * #S <
      Fintype.card P * #S - #((ofRotationMap D.val).outNeighborFinset S)) :
    a * #S < #(D.internalPairs S) + (ofRotationMap D.val).repeatCount S ∨
      ∃ U ⊆ S, (1 + b) * #U < #(D.internalPairs U) := by
  refine or_iff_not_imp_left.2 fun hA ↦
    ⟨(ofRotationMap D.val).outNeighborFinset S ∩ S, inter_subset_right, ?_⟩
  rw [internalPairs_outNeighborFinset_inter]
  have hdef := congrArg (Int.cast : ℤ → ℝ) (D.card_mul_card_sub_card_outNeighborFinset S)
  push_cast at hdef
  have hU : (#((ofRotationMap D.val).outNeighborFinset S ∩ S) : ℝ) ≤ #S :=
    mod_cast card_le_card inter_subset_right
  linarith [mul_le_mul_of_nonneg_left hU hb]

end Deficiency

end PerfectMatching

end TauCeti

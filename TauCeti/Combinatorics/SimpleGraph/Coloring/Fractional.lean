/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Fractional colourings

A fractional colouring of a finite simple graph `G` is a weighting `w : Finset V → ℝ` of the
vertex sets, nonnegative, vanishing off the cocliques (independent sets) of `G`, and giving every
vertex total weight at least `1`. The fractional chromatic number `χ_f(G)` is the infimum of the
total weights `∑ s, w s` of the fractional colourings.

## Main definitions

* `SimpleGraph.IsFractionalColouring G w`: `w` is a fractional colouring of `G`.
* `SimpleGraph.fractionalChromaticNumber G`: the fractional chromatic number `χ_f(G)`.

## Main results

* `SimpleGraph.exists_isFractionalColouring_sum_eq_of_cover`: a nonnegatively weighted family of
  cocliques, indexed by any finite type, that gives every vertex weight at least `1` yields a
  fractional colouring of the same total weight.
* `SimpleGraph.fractionalChromaticNumber_le_sum`, `SimpleGraph.fractionalChromaticNumber_nonneg`,
  `SimpleGraph.fractionalChromaticNumber_le_card`: `χ_f(G)` is at most the total weight of every
  fractional colouring, at least `0`, and at most the number of vertices (weight `1` on every
  singleton).
* `SimpleGraph.fractionalChromaticNumber_of_isEmpty`: `χ_f = 0` on the empty vertex type.
* `SimpleGraph.Hom.fractionalChromaticNumber_le`: a homomorphism `G →g H` gives
  `χ_f(G) ≤ χ_f(H)`; hence `SimpleGraph.Iso.fractionalChromaticNumber_eq`.

The definitions and the cover lemma are adapted from the user's `lean-ASGT`,
`ASGT/CocliquesColouringsAndTheta/Colouring.lean` (`IsFractionalColouring`,
`fractionalChromaticNumber`, `exists_isFractionalColouring_of_cover`).

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory*, Springer GTM 207 (2001), §7.1, p. 135, and
  Corollary 7.4.2, p. 139.
-/

public section

open Finset

namespace SimpleGraph

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

variable (G : SimpleGraph V) in
/-- A **fractional colouring** of `G`: nonnegative weights on the vertex sets, vanishing off the
cocliques of `G`, such that the sets containing each vertex have total weight at least `1`. -/
def IsFractionalColouring (w : Finset V → ℝ) : Prop :=
  (∀ s, 0 ≤ w s) ∧ (∀ s, w s ≠ 0 → G.IsIndepSet (s : Set V)) ∧
    ∀ x, 1 ≤ ∑ s with x ∈ s, w s

variable (G : SimpleGraph V) in
/-- The defining conditions of a fractional colouring. -/
theorem isFractionalColouring_iff (w : Finset V → ℝ) :
    G.IsFractionalColouring w ↔ (∀ s, 0 ≤ w s) ∧ (∀ s, w s ≠ 0 → G.IsIndepSet (s : Set V)) ∧
      ∀ x, 1 ≤ ∑ s with x ∈ s, w s := Iff.rfl

variable (G : SimpleGraph V) in
/-- The **fractional chromatic number** `χ_f(G)`: the infimum of the total weights of the
fractional colourings of `G`. -/
noncomputable def fractionalChromaticNumber : ℝ :=
  sInf {t | ∃ w, G.IsFractionalColouring w ∧ ∑ s, w s = t}

variable (G : SimpleGraph V) in
/-- The fractional chromatic number is the infimum of the total weights of the fractional
colourings. -/
theorem fractionalChromaticNumber_def :
    G.fractionalChromaticNumber = sInf {t | ∃ w, G.IsFractionalColouring w ∧ ∑ s, w s = t} :=
  (rfl)

variable {G : SimpleGraph V} {H : SimpleGraph W} {w : Finset V → ℝ}

/-- The weights of a fractional colouring are nonnegative. -/
theorem IsFractionalColouring.nonneg (hw : G.IsFractionalColouring w) (s : Finset V) :
    0 ≤ w s :=
  hw.1 s

/-- A set of nonzero weight in a fractional colouring is a coclique. -/
theorem IsFractionalColouring.isIndepSet (hw : G.IsFractionalColouring w) {s : Finset V}
    (hs : w s ≠ 0) : G.IsIndepSet (s : Set V) :=
  hw.2.1 s hs

/-- In a fractional colouring, the sets containing a vertex have total weight at least `1`. -/
theorem IsFractionalColouring.one_le_sum (hw : G.IsFractionalColouring w) (x : V) :
    1 ≤ ∑ s with x ∈ s, w s :=
  hw.2.2 x

/-- A fractional colouring has nonnegative total weight. -/
theorem IsFractionalColouring.sum_nonneg (hw : G.IsFractionalColouring w) : 0 ≤ ∑ s, w s :=
  Finset.sum_nonneg fun s _ ↦ hw.nonneg s

/-- **Fractional colourings from weighted families of cocliques.** If `S : ι → Finset V` is a
family of vertex sets, indexed by a finite type, with nonnegative weights `c` such that every
member of nonzero weight is a coclique of `G` and the members containing each vertex have total
weight at least `1`, then `s ↦ ∑_{i, S i = s} c i` is a fractional colouring of `G` with total
weight `∑ i, c i`. -/
theorem exists_isFractionalColouring_sum_eq_of_cover {ι : Type*} [Fintype ι] (S : ι → Finset V)
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (hS : ∀ i, c i ≠ 0 → G.IsIndepSet (S i : Set V))
    (hcover : ∀ x, 1 ≤ ∑ i with x ∈ S i, c i) :
    ∃ w, G.IsFractionalColouring w ∧ ∑ s, w s = ∑ i, c i := by
  refine ⟨fun s ↦ ∑ i with S i = s, c i,
    ⟨fun s ↦ Finset.sum_nonneg fun i _ ↦ hc i, fun s hs ↦ ?_, fun x ↦ ?_⟩,
    sum_fiberwise univ S c⟩
  · obtain ⟨i, hi⟩ := exists_ne_zero_of_sum_ne_zero hs
    exact (mem_filter.1 hi.1).2 ▸ hS i hi.2
  · refine (hcover x).trans_eq ?_
    rw [sum_fiberwise_eq_sum_filter]
    simp only [mem_filter, mem_univ, true_and]

/-- The total weights of the fractional colourings are bounded below by `0`. -/
private lemma bddBelow_sum_isFractionalColouring :
    BddBelow {t | ∃ w, G.IsFractionalColouring w ∧ ∑ s, w s = t} :=
  ⟨0, by rintro _ ⟨w, hw, rfl⟩; exact hw.sum_nonneg⟩

/-- The fractional chromatic number is at most the total weight of every fractional
colouring. -/
theorem fractionalChromaticNumber_le_sum (hw : G.IsFractionalColouring w) :
    G.fractionalChromaticNumber ≤ ∑ s, w s :=
  csInf_le bddBelow_sum_isFractionalColouring ⟨w, hw, rfl⟩

variable (G) in
/-- Weight `1` on every singleton is a fractional colouring of total weight `n`, the number of
vertices. -/
theorem exists_isFractionalColouring_sum_eq_card :
    ∃ w, G.IsFractionalColouring w ∧ ∑ s, w s = Fintype.card V := by
  obtain ⟨w, hw, hsum⟩ := exists_isFractionalColouring_sum_eq_of_cover (G := G)
    (fun x : V ↦ {x}) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun _ _ ↦ by simp)
    (fun x ↦ by simp [filter_eq])
  exact ⟨w, hw, by simpa using hsum⟩

variable (G) in
/-- The fractional chromatic number is at most the number of vertices. -/
theorem fractionalChromaticNumber_le_card : G.fractionalChromaticNumber ≤ Fintype.card V := by
  obtain ⟨w, hw, hsum⟩ := G.exists_isFractionalColouring_sum_eq_card
  exact hsum ▸ fractionalChromaticNumber_le_sum hw

/-- A lower bound for the total weight of every fractional colouring is a lower bound for the
fractional chromatic number. -/
theorem le_fractionalChromaticNumber {a : ℝ}
    (h : ∀ w, G.IsFractionalColouring w → a ≤ ∑ s, w s) : a ≤ G.fractionalChromaticNumber := by
  obtain ⟨w, hw, -⟩ := G.exists_isFractionalColouring_sum_eq_card
  exact le_csInf ⟨_, w, hw, rfl⟩ fun _ ⟨w, hw, ht⟩ ↦ ht ▸ h w hw

variable (G) in
/-- The fractional chromatic number is nonnegative. -/
theorem fractionalChromaticNumber_nonneg : 0 ≤ G.fractionalChromaticNumber :=
  le_fractionalChromaticNumber fun _ hw ↦ hw.sum_nonneg

variable (G) in
/-- On the empty vertex type the fractional chromatic number is `0`, attained by the zero
weighting. -/
@[simp]
theorem fractionalChromaticNumber_of_isEmpty [IsEmpty V] : G.fractionalChromaticNumber = 0 :=
  le_antisymm (by simpa using G.fractionalChromaticNumber_le_card)
    G.fractionalChromaticNumber_nonneg

/-- **Homomorphisms and fractional colourings.** A homomorphism `G →g H` pulls a fractional
colouring of `H` back to one of `G` with the same total weight, so `χ_f(G) ≤ χ_f(H)`. -/
theorem Hom.fractionalChromaticNumber_le (f : G →g H) :
    G.fractionalChromaticNumber ≤ H.fractionalChromaticNumber := by
  refine le_fractionalChromaticNumber fun w hw ↦ ?_
  -- The preimage of a coclique of `H` is a coclique of `G`.
  have hS (t : Finset W) (ht : w t ≠ 0) :
      G.IsIndepSet ((univ.filter fun x ↦ f x ∈ t : Finset V) : Set V) := by
    intro x hx y hy _ hadj
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    exact hw.isIndepSet ht hx hy (f.map_adj hadj).ne (f.map_adj hadj)
  obtain ⟨v, hv, hsum⟩ := exists_isFractionalColouring_sum_eq_of_cover
    (fun t : Finset W ↦ univ.filter fun x ↦ f x ∈ t) w hw.nonneg hS
    (fun x ↦ by simpa using hw.one_le_sum (f x))
  exact hsum ▸ fractionalChromaticNumber_le_sum hv

/-- Isomorphic graphs have the same fractional chromatic number. -/
theorem Iso.fractionalChromaticNumber_eq (e : G ≃g H) :
    G.fractionalChromaticNumber = H.fractionalChromaticNumber :=
  le_antisymm e.toHom.fractionalChromaticNumber_le e.symm.toHom.fractionalChromaticNumber_le

end SimpleGraph

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import TauCeti.Combinatorics.SetFamily.FractionalCover
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic

/-!
# Fractional colourings

A fractional colouring of a finite simple graph `G` is a weighting `w : Finset V → ℝ` of the
vertex sets, nonnegative, vanishing off the cocliques (independent sets) of `G`, and giving every
vertex total weight at least `1`. The fractional chromatic number `χ_f(G)` is the infimum of the
total weights `∑ s, w s` of the fractional colourings.

## Main definitions

* `SimpleGraph.IsFractionalColoring G w`: `w` is a fractional colouring of `G`.
* `SimpleGraph.fractionalChromaticNumber G`: the fractional chromatic number `χ_f(G)`.

## Main results

* `SimpleGraph.isFractionalColoring_iff_isFractionalCover`: a fractional colouring is a
  fractional cover (`TauCeti.IsFractionalCover`) of the vertex sets supported on cocliques.
* `SimpleGraph.isFractionalColoring_sum_fiber_of_cover`: a nonnegatively weighted family of
  cocliques, indexed by any finite type, that gives every vertex weight at least `1` yields the
  fractional colouring `s ↦ ∑_{i, S i = s} c i`;
  `SimpleGraph.exists_isFractionalColoring_sum_eq_of_cover` records that its total weight is
  `∑ i, c i`.
* `SimpleGraph.IsFractionalColoring.isFractionalCover_isIndepSet`: conversely, a fractional
  colouring restricts to a fractional cover of the family of the cocliques of `G`, with the same
  sums (`SimpleGraph.IsFractionalColoring.sum_isIndepSet_filter`).
* `SimpleGraph.Hom.exists_isFractionalColoring_sum_eq`: a homomorphism `G →g H` pulls a
  fractional colouring of `H` back to one of `G` of the same total weight, using
  `SimpleGraph.Hom.isIndepSet_preimage`.
* `SimpleGraph.fractionalChromaticNumber_le_sum`, `SimpleGraph.le_fractionalChromaticNumber_iff`,
  `SimpleGraph.fractionalChromaticNumber_nonneg`, `SimpleGraph.fractionalChromaticNumber_le_card`:
  `χ_f(G)` is at most the total weight of every fractional colouring, its lower bounds are the
  common lower bounds of these totals, and `0 ≤ χ_f(G) ≤ |V|`.
* `SimpleGraph.fractionalChromaticNumber_eq_zero_of_isEmpty`: `χ_f = 0` on the empty vertex type.
* `SimpleGraph.fractionalChromaticNumber_mono_of_hom`: a homomorphism `G →g H` gives
  `χ_f(G) ≤ χ_f(H)`; hence `SimpleGraph.fractionalChromaticNumber_congr` for isomorphic graphs.

The definitions and the cover lemma are adapted from the lean-ASGT project
(<https://github.com/bjbraams/lean-ASGT>), `ASGT/CocliquesColouringsAndTheta/Colouring.lean`
(`IsFractionalColouring`, `fractionalChromaticNumber`, `exists_isFractionalColouring_of_cover`).
Declaration names use the spelling `Coloring` of Mathlib's `SimpleGraph.Coloring`.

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
def IsFractionalColoring (w : Finset V → ℝ) : Prop :=
  (∀ s, 0 ≤ w s) ∧ (∀ s, w s ≠ 0 → G.IsIndepSet (s : Set V)) ∧
    ∀ x, 1 ≤ ∑ s with x ∈ s, w s

variable (G : SimpleGraph V) in
/-- The defining conditions of a fractional colouring. -/
theorem isFractionalColoring_iff (w : Finset V → ℝ) :
    G.IsFractionalColoring w ↔ (∀ s, 0 ≤ w s) ∧ (∀ s, w s ≠ 0 → G.IsIndepSet (s : Set V)) ∧
      ∀ x, 1 ≤ ∑ s with x ∈ s, w s := Iff.rfl

variable (G : SimpleGraph V) in
/-- The **fractional chromatic number** `χ_f(G)`: the infimum of the total weights of the
fractional colourings of `G`. -/
noncomputable def fractionalChromaticNumber : ℝ :=
  sInf {t | ∃ w, G.IsFractionalColoring w ∧ ∑ s, w s = t}

variable (G : SimpleGraph V) in
/-- The fractional chromatic number is the infimum of the total weights of the fractional
colourings. -/
theorem fractionalChromaticNumber_def :
    G.fractionalChromaticNumber = sInf {t | ∃ w, G.IsFractionalColoring w ∧ ∑ s, w s = t} :=
  (rfl)

variable {G : SimpleGraph V} {H : SimpleGraph W} {w : Finset V → ℝ}

/-- The weights of a fractional colouring are nonnegative. -/
theorem IsFractionalColoring.nonneg (hw : G.IsFractionalColoring w) (s : Finset V) :
    0 ≤ w s :=
  hw.1 s

/-- A set of nonzero weight in a fractional colouring is a coclique. -/
theorem IsFractionalColoring.isIndepSet (hw : G.IsFractionalColoring w) {s : Finset V}
    (hs : w s ≠ 0) : G.IsIndepSet (s : Set V) :=
  hw.2.1 s hs

/-- In a fractional colouring, the sets containing a vertex have total weight at least `1`. -/
theorem IsFractionalColoring.one_le_sum (hw : G.IsFractionalColoring w) (x : V) :
    1 ≤ ∑ s with x ∈ s, w s :=
  hw.2.2 x

/-- A fractional colouring has nonnegative total weight. -/
@[grind →]
theorem IsFractionalColoring.sum_nonneg (hw : G.IsFractionalColoring w) : 0 ≤ ∑ s, w s :=
  Finset.sum_nonneg fun s _ ↦ hw.nonneg s

/-- A fractional colouring is a fractional cover (`TauCeti.IsFractionalCover`) of the family of
all vertex sets, supported on cocliques. -/
theorem isFractionalColoring_iff_isFractionalCover :
    G.IsFractionalColoring w ↔ TauCeti.IsFractionalCover (id : Finset V → Finset V) w ∧
      ∀ s, w s ≠ 0 → G.IsIndepSet (s : Set V) := by
  simp only [isFractionalColoring_iff, TauCeti.isFractionalCover_iff, id]
  constructor
  · rintro ⟨h0, hi, h1⟩
    exact ⟨⟨h0, fun _ x _ ↦ h1 x⟩, hi⟩
  · rintro ⟨⟨h0, h1⟩, hi⟩
    exact ⟨h0, hi, fun x ↦ h1 {x} x (mem_singleton_self x)⟩

/-- **Fractional colourings from weighted families of cocliques.** If `S : ι → Finset V` is a
family of vertex sets, indexed by a finite type, with nonnegative weights `c` such that every
member of nonzero weight is a coclique of `G` and the members containing each vertex have total
weight at least `1`, then the fibre sums `s ↦ ∑_{i, S i = s} c i` form a fractional colouring of
`G`. Its total weight is `∑ i, c i`, by `Finset.sum_fiberwise`. -/
theorem isFractionalColoring_sum_fiber_of_cover {ι : Type*} [Fintype ι] (S : ι → Finset V)
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (hS : ∀ i, c i ≠ 0 → G.IsIndepSet (S i : Set V))
    (hcover : ∀ x, 1 ≤ ∑ i with x ∈ S i, c i) :
    G.IsFractionalColoring fun s ↦ ∑ i with S i = s, c i := by
  refine ⟨fun s ↦ Finset.sum_nonneg fun i _ ↦ hc i, fun s hs ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨i, hi⟩ := exists_ne_zero_of_sum_ne_zero hs
    exact (mem_filter.1 hi.1).2 ▸ hS i hi.2
  · refine (hcover x).trans_eq ?_
    rw [sum_fiberwise_eq_sum_filter]
    simp only [mem_filter, mem_univ, true_and]

/-- A nonnegatively weighted family of cocliques, indexed by a finite type, that gives every
vertex weight at least `1` yields a fractional colouring of the same total weight (the fibre sums
of `SimpleGraph.isFractionalColoring_sum_fiber_of_cover`). -/
theorem exists_isFractionalColoring_sum_eq_of_cover {ι : Type*} [Fintype ι] (S : ι → Finset V)
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (hS : ∀ i, c i ≠ 0 → G.IsIndepSet (S i : Set V))
    (hcover : ∀ x, 1 ≤ ∑ i with x ∈ S i, c i) :
    ∃ w, G.IsFractionalColoring w ∧ ∑ s, w s = ∑ i, c i :=
  ⟨_, isFractionalColoring_sum_fiber_of_cover S c hc hS hcover, sum_fiberwise univ S c⟩

/-- Summing a fractional colouring over the cocliques that satisfy `p` gives the same value as
summing it over all vertex sets that satisfy `p`. -/
theorem IsFractionalColoring.sum_isIndepSet_filter (hw : G.IsFractionalColoring w)
    [Fintype {s : Finset V // G.IsIndepSet (s : Set V)}] (p : Finset V → Prop)
    [DecidablePred p] :
    ∑ s : {s : Finset V // G.IsIndepSet (s : Set V)} with p s.val, w s.val = ∑ s with p s, w s := by
  classical
  -- the subtype sum is the sum over the finset of cocliques
  have hmem (s : Finset V) :
      s ∈ ({s | G.IsIndepSet (s : Set V)} : Finset (Finset V)) ↔ G.IsIndepSet (s : Set V) := by
    simp
  rw [sum_filter, sum_filter, ← sum_subtype _ hmem fun s ↦ if p s then w s else 0]
  exact sum_filter_of_ne fun s _ hs ↦ hw.isIndepSet fun h ↦ hs (by simp [h])

/-- A fractional colouring of `G` restricts to a fractional cover of the family of the cocliques
of `G`. -/
theorem IsFractionalColoring.isFractionalCover_isIndepSet (hw : G.IsFractionalColoring w)
    [Fintype {s : Finset V // G.IsIndepSet (s : Set V)}] :
    TauCeti.IsFractionalCover (fun s : {s : Finset V // G.IsIndepSet (s : Set V)} ↦ (s : Finset V))
      fun s ↦ w s where
  nonneg s := hw.nonneg s
  one_le_sum _ x _ := (hw.one_le_sum x).trans_eq (hw.sum_isIndepSet_filter (x ∈ ·)).symm

variable (G) in
/-- The total weights of the fractional colourings form a set bounded below. -/
theorem bddBelow_sum_isFractionalColoring :
    BddBelow {t | ∃ w, G.IsFractionalColoring w ∧ ∑ s, w s = t} :=
  ⟨0, by rintro _ ⟨w, hw, rfl⟩; exact hw.sum_nonneg⟩

/-- The fractional chromatic number is at most the total weight of every fractional
colouring. -/
theorem fractionalChromaticNumber_le_sum (hw : G.IsFractionalColoring w) :
    G.fractionalChromaticNumber ≤ ∑ s, w s := by
  rw [fractionalChromaticNumber_def]
  exact csInf_le (bddBelow_sum_isFractionalColoring G) ⟨w, hw, rfl⟩

variable (G) in
/-- The singleton weighting `s ↦ ∑_{x, {x} = s} 1`, which is `1` on the singletons and `0`
elsewhere, is a fractional colouring: the case of
`SimpleGraph.isFractionalColoring_sum_fiber_of_cover` for the family of singletons. -/
theorem isFractionalColoring_sum_singleton :
    G.IsFractionalColoring fun s ↦ ∑ x with ({x} : Finset V) = s, (1 : ℝ) :=
  isFractionalColoring_sum_fiber_of_cover (fun x : V ↦ {x}) (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun _ _ ↦ by simp) (fun x ↦ by simp [filter_eq])

variable (G) in
/-- There is a fractional colouring of total weight `Fintype.card V`, the number of vertices
(for instance the singleton weighting `SimpleGraph.isFractionalColoring_sum_singleton`). -/
theorem exists_isFractionalColoring_sum_eq_card :
    ∃ w, G.IsFractionalColoring w ∧ ∑ s, w s = Fintype.card V :=
  ⟨_, G.isFractionalColoring_sum_singleton, by
    rw [sum_fiberwise univ (fun x : V ↦ ({x} : Finset V)) fun _ ↦ (1 : ℝ)]
    simp⟩

variable (G) in
/-- The fractional chromatic number is at most the number of vertices. -/
theorem fractionalChromaticNumber_le_card : G.fractionalChromaticNumber ≤ Fintype.card V := by
  obtain ⟨w, hw, hsum⟩ := G.exists_isFractionalColoring_sum_eq_card
  exact hsum ▸ fractionalChromaticNumber_le_sum hw

/-- The lower bounds of the fractional chromatic number are the common lower bounds of the total
weights of the fractional colourings. -/
theorem le_fractionalChromaticNumber_iff {a : ℝ} :
    a ≤ G.fractionalChromaticNumber ↔ ∀ w, G.IsFractionalColoring w → a ≤ ∑ s, w s := by
  refine ⟨fun h w hw ↦ h.trans (fractionalChromaticNumber_le_sum hw), fun h ↦ ?_⟩
  obtain ⟨w, hw, -⟩ := G.exists_isFractionalColoring_sum_eq_card
  rw [fractionalChromaticNumber_def]
  exact le_csInf ⟨_, w, hw, rfl⟩ fun _ ⟨w, hw, ht⟩ ↦ ht ▸ h w hw

/-- A lower bound for the total weight of every fractional colouring is a lower bound for the
fractional chromatic number. -/
theorem le_fractionalChromaticNumber {a : ℝ}
    (h : ∀ w, G.IsFractionalColoring w → a ≤ ∑ s, w s) : a ≤ G.fractionalChromaticNumber :=
  le_fractionalChromaticNumber_iff.2 h

variable (G) in
/-- The fractional chromatic number is nonnegative. -/
theorem fractionalChromaticNumber_nonneg : 0 ≤ G.fractionalChromaticNumber :=
  le_fractionalChromaticNumber fun _ hw ↦ hw.sum_nonneg

variable (G) in
/-- On the empty vertex type the fractional chromatic number is `0`. -/
@[simp]
theorem fractionalChromaticNumber_eq_zero_of_isEmpty [IsEmpty V] :
    G.fractionalChromaticNumber = 0 :=
  le_antisymm (by simpa using G.fractionalChromaticNumber_le_card)
    G.fractionalChromaticNumber_nonneg

/-- **Pulling fractional colourings back along a homomorphism.** For a homomorphism `G →g H`
and a fractional colouring `w` of `H`, the preimages `f ⁻¹' t` with the weights `w t` give a
fractional colouring of `G` of the same total weight. -/
theorem Hom.exists_isFractionalColoring_sum_eq (f : G →g H) {w : Finset W → ℝ}
    (hw : H.IsFractionalColoring w) :
    ∃ v, G.IsFractionalColoring v ∧ ∑ s, v s = ∑ t, w t :=
  exists_isFractionalColoring_sum_eq_of_cover (fun t : Finset W ↦ univ.filter fun x ↦ f x ∈ t)
    w hw.nonneg
    (fun t ht ↦ by
      rw [coe_filter_univ]
      exact f.isIndepSet_preimage (s := (t : Set W)) (hw.isIndepSet ht))
    (fun x ↦ by simpa using hw.one_le_sum (f x))

/-- **Monotonicity under homomorphisms** (Godsil–Royle, Corollary 7.4.2). A homomorphism
`G →g H` gives `χ_f(G) ≤ χ_f(H)`. -/
theorem fractionalChromaticNumber_mono_of_hom (f : G →g H) :
    G.fractionalChromaticNumber ≤ H.fractionalChromaticNumber := by
  refine le_fractionalChromaticNumber fun w hw ↦ ?_
  obtain ⟨v, hv, hsum⟩ := f.exists_isFractionalColoring_sum_eq hw
  exact hsum ▸ fractionalChromaticNumber_le_sum hv

/-- Isomorphic graphs have the same fractional chromatic number. -/
theorem fractionalChromaticNumber_congr (e : G ≃g H) :
    G.fractionalChromaticNumber = H.fractionalChromaticNumber :=
  le_antisymm (fractionalChromaticNumber_mono_of_hom e.toHom)
    (fractionalChromaticNumber_mono_of_hom e.symm.toHom)

end SimpleGraph

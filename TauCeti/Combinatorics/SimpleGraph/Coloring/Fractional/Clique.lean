/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Coloring.Fractional.Basic
import TauCeti.Combinatorics.SetFamily.FractionalCover

/-!
# Fractional cliques and the dual form of the fractional chromatic number

A *fractional clique* of a finite graph `G` is a nonnegative weight on the vertices under which
every coclique has total weight at most `1`; the indicator function of a clique is an example.
The total weight of a fractional clique is at most that of a fractional colouring, and by linear
programming duality the largest total weight of a fractional clique equals the least total weight
of a fractional colouring, the fractional chromatic number `χ_f(G)`. So `χ_f(G)` can be bounded
from above by a fractional colouring and from below by a fractional clique, and both bounds can
be sharp.

For the complement graph the two programs are about cliques: `χ_f(Gᶜ)` is the least total weight
of a fractional cover of the vertices by cliques of `G`, the *fractional clique cover number* of
`G`, and it is the largest total weight of a vertex weighting under which every clique of `G` has
weight at most `1`.

## Main definitions

* `SimpleGraph.IsFractionalClique G y`: `y` is a fractional clique of `G`.

## Main results

* `SimpleGraph.IsFractionalClique.sum_le_fractionalChromaticNumber`: a fractional clique has total
  weight at most `χ_f(G)`.
* `SimpleGraph.isGreatest_fractionalChromaticNumber`: `χ_f(G)` is the largest total weight of a
  fractional clique.
* `SimpleGraph.isFractionalColoring_compl_iff`, `SimpleGraph.isFractionalClique_compl_iff`: the
  fractional colourings and fractional cliques of `Gᶜ`, in terms of the cliques of `G`.
* `SimpleGraph.fractionalChromaticNumber_top`: the complete graph on `n` vertices has
  fractional chromatic number `n`.

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory*, Springer GTM 207 (2001), Chapter 7.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {y : V → ℝ}

variable (G) in
/-- A **fractional clique** of `G`: a nonnegative weight on the vertices under which every
coclique of `G` has total weight at most `1`. -/
@[mk_iff]
structure IsFractionalClique (y : V → ℝ) : Prop where
  /-- Every vertex has nonnegative weight. -/
  nonneg (v : V) : 0 ≤ y v
  /-- Every coclique has total weight at most `1`. -/
  sum_le_one {s : Finset V} (hs : G.IsIndepSet (s : Set V)) : ∑ v ∈ s, y v ≤ 1

/-- The fractional cliques of the complement of `G` are the nonnegative vertex weights under which
every clique of `G` has total weight at most `1`. -/
theorem isFractionalClique_compl_iff : Gᶜ.IsFractionalClique y ↔
    (∀ v, 0 ≤ y v) ∧ ∀ s : Finset V, G.IsClique (s : Set V) → ∑ v ∈ s, y v ≤ 1 := by
  simp [isFractionalClique_iff]

variable [Fintype V] [DecidableEq V] {w : Finset V → ℝ}

/-- The fractional colourings of the complement of `G` are the fractional covers of the vertices
by cliques of `G`. -/
theorem isFractionalColoring_compl_iff : Gᶜ.IsFractionalColoring w ↔
    (∀ s, 0 ≤ w s) ∧ (∀ s, w s ≠ 0 → G.IsClique (s : Set V)) ∧
      ∀ x, 1 ≤ ∑ s with x ∈ s, w s := by
  simp [isFractionalColoring_iff]

/-- The cocliques of `G` cover the vertices, as the singletons are cocliques. -/
private theorem biUnion_isIndepSet [Fintype {s : Finset V // G.IsIndepSet (s : Set V)}] :
    univ.biUnion (fun s : {s : Finset V // G.IsIndepSet (s : Set V)} ↦ (s : Finset V)) = univ :=
  eq_univ_of_forall fun v ↦ mem_biUnion.2 ⟨⟨{v}, by simp⟩, mem_univ _, mem_singleton_self v⟩

/-- **Weak duality.** The total weight of a fractional clique is at most the total weight of a
fractional colouring. -/
theorem IsFractionalClique.sum_le_sum (hy : G.IsFractionalClique y)
    (hw : G.IsFractionalColoring w) : ∑ v, y v ≤ ∑ s, w s := by
  classical
  -- A fractional colouring vanishes off the cocliques, so its total weight is a sum over them.
  have hsum : ∑ s : {s : Finset V // G.IsIndepSet (s : Set V)}, w s = ∑ s, w s := by
    simpa only [filter_true] using hw.sum_isIndepSet_filter fun _ ↦ True
  have h := hw.isFractionalCover_isIndepSet.sum_le_sum_mul (c := fun _ ↦ 1)
    (fun v _ ↦ hy.nonneg v) fun s ↦ hy.sum_le_one s.property
  rw [biUnion_isIndepSet] at h
  simpa only [one_mul, hsum] using h

/-- The total weight of a fractional clique is at most the fractional chromatic number. -/
theorem IsFractionalClique.sum_le_fractionalChromaticNumber (hy : G.IsFractionalClique y) :
    ∑ v, y v ≤ G.fractionalChromaticNumber :=
  le_fractionalChromaticNumber fun _ hw ↦ hy.sum_le_sum hw

variable (G)

/-- **Strong duality.** Some fractional clique has the fractional chromatic number as its total
weight. -/
theorem exists_isFractionalClique_sum_eq :
    ∃ y, G.IsFractionalClique y ∧ ∑ v, y v = G.fractionalChromaticNumber := by
  classical
  let S (s : {s : Finset V // G.IsIndepSet (s : Set V)}) : Finset V := s
  obtain ⟨x, y, hx, hy, hle, heq⟩ := TauCeti.exists_isFractionalCover_sum_eq_sum_mul S
    (c := fun _ ↦ 1) fun _ ↦ zero_le_one
  have hyG : G.IsFractionalClique y := ⟨hy, fun hs ↦ hle ⟨_, hs⟩⟩
  refine ⟨y, hyG, hyG.sum_le_fractionalChromaticNumber.antisymm ?_⟩
  obtain ⟨w, hw, hsum⟩ := exists_isFractionalColoring_sum_eq_of_cover S x hx.nonneg
    (fun s _ ↦ s.property) fun v ↦ hx.one_le_sum ⟨{v}, by simp⟩ v (mem_singleton_self v)
  have hS : univ.biUnion S = univ := biUnion_isIndepSet
  calc
    G.fractionalChromaticNumber ≤ ∑ s, w s := fractionalChromaticNumber_le_sum hw
    _ = ∑ s, x s := hsum
    _ = ∑ v ∈ univ.biUnion S, y v := by simp only [heq, one_mul]
    _ = ∑ v, y v := by rw [hS]

/-- The fractional chromatic number is the largest total weight of a fractional clique. -/
theorem isGreatest_fractionalChromaticNumber :
    IsGreatest {t | ∃ y, G.IsFractionalClique y ∧ ∑ v, y v = t} G.fractionalChromaticNumber :=
  ⟨G.exists_isFractionalClique_sum_eq, by
    rintro _ ⟨y, hy, rfl⟩
    exact hy.sum_le_fractionalChromaticNumber⟩

/-- The fractional chromatic number of a complete graph is its number of vertices. -/
@[simp]
theorem fractionalChromaticNumber_top :
    (⊤ : SimpleGraph V).fractionalChromaticNumber = Fintype.card V := by
  refine (fractionalChromaticNumber_le_card _).antisymm ?_
  have h : (⊤ : SimpleGraph V).IsFractionalClique 1 := ⟨fun _ ↦ zero_le_one, fun {s} hs ↦ by
    have : #s ≤ 1 := card_le_one.2 fun a ha b hb ↦ by_contra fun hab ↦
      hs ha hb hab ((top_adj a b).2 hab)
    simpa using this⟩
  simpa using h.sum_le_fractionalChromaticNumber

end SimpleGraph

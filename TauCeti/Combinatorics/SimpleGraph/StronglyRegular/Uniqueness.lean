/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.Kneser
public import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Clique.Triangle.Free
import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Moore

/-!
# Uniqueness of the pentagon and the Petersen graph

Every strongly regular graph with parameters `(5, 2, 0, 1)` is isomorphic to the pentagon `C₅`
(Mathlib's `SimpleGraph.cycleGraph 5`), and every strongly regular graph with parameters
`(10, 3, 0, 1)` is isomorphic to the Petersen graph `KG(5, 2)` (`TauCeti.petersenGraph`).
Together with `TauCeti.cycleGraph_five_isSRGWith` and `TauCeti.petersenGraph_isSRGWith`, this
says that these parameter sets determine their graphs up to isomorphism.

## Main results

* `SimpleGraph.IsSRGWith.nonempty_iso_cycleGraph_five`: a strongly regular graph with parameters
  `(5, 2, 0, 1)` is isomorphic to the pentagon.
* `TauCeti.nonempty_iso_compl_cycleGraph_five`: the pentagon is isomorphic to its complement.
* `SimpleGraph.IsSRGWith.nonempty_iso_petersenGraph`: a strongly regular graph with parameters
  `(10, 3, 0, 1)` is isomorphic to the Petersen graph.

## Implementation notes

A strongly regular graph with `ℓ = 0` and `μ = 1` has no triangle, and two distinct vertices have
at most one common neighbour. Fix a vertex `x`. For `(10, 3, 0, 1)`, let `a₀`, `a₁`, `a₂` be the
neighbours of `x` and `p`, `p'` the neighbours of `a₀` other than `x`. For `i = 1, 2`, let `uᵢ`
and `uᵢ'` be the common neighbours of `aᵢ` with `p` and with `p'`. The edges `u₁ u₂'` and
`u₁' u₂` are forced, because the common neighbour of `u₁` and `a₂` is a neighbour of `a₂` other
than `x` and not adjacent to `p`. This labels ten vertices of `G` so that every edge of the
Petersen graph joins two labelled vertices that are adjacent in `G`. Since `G` has no triangle,
the resulting homomorphism from the Petersen graph is an isomorphism
(`SimpleGraph.Hom.nonempty_iso_of_cliqueFree_three`): any two distinct vertices of the Petersen
graph are joined by a walk of length three, and any two distinct nonadjacent ones have a common
neighbour. The pentagon is the same argument with two neighbours of `x`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  §9.1.1, p. 115, and the remark after Theorem 9.1.5, p. 119.
* B. Nica, *A Brief Introduction to Spectral Graph Theory*, EMS Textbooks in Mathematics,
  European Mathematical Society, 2018, the remark after Theorem 8.15, pp. 78–79.
-/

public section

namespace SimpleGraph

open TauCeti

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}

/-- The neighbours of a vertex `a` of a graph with parameters `(n, k, ℓ, μ)` other than a fixed
neighbour `x` are `k - 1` in number. -/
private theorem IsSRGWith.card_erase_neighborFinset [DecidableEq V] (h : G.IsSRGWith n k ℓ μ)
    {a x : V} (hax : G.Adj a x) : ((G.neighborFinset a).erase x).card = k - 1 := by
  rw [Finset.card_erase_of_mem (G.mem_neighborFinset a x |>.2 hax),
    card_neighborFinset_eq_degree, h.regular a]

/-- The neighbours of `a` are its neighbour `x` and the other neighbours `s`. -/
private theorem adj_iff_of_erase_neighborFinset_eq [DecidableEq V] {a x : V} {s : Finset V}
    (hax : G.Adj a x) (hs : (G.neighborFinset a).erase x = s) (z : V) :
    G.Adj a z ↔ z = x ∨ z ∈ s := by
  rw [← mem_neighborFinset, ← Finset.insert_erase (G.mem_neighborFinset a x |>.2 hax), hs,
    Finset.mem_insert]

/-- In a strongly regular graph with parameters `(n, k, 0, 1)`, if `c` and `d` are both common
neighbours of the distinct vertices `v` and `w`, then `c = d`. -/
private theorem IsSRGWith.eq_of_adj_of_adj (h : G.IsSRGWith n k 0 1) {v w c d : V}
    (hvw : v ≠ w) (hvc : G.Adj v c) (hcw : G.Adj c w) (hvd : G.Adj v d) (hdw : G.Adj d w) :
    c = d :=
  h.commonNeighbors_subsingleton zero_le_one le_rfl hvw (G.mem_commonNeighbors.2 ⟨hvc, hcw.symm⟩)
    (G.mem_commonNeighbors.2 ⟨hvd, hdw.symm⟩)

/-- In a strongly regular graph with parameters `(n, k, 0, 1)`, let `a₀ ≠ a` be neighbours of `x`
and let `q ≠ x` be a neighbour of `a₀`. Then `a` and `q` have a common neighbour. -/
private theorem IsSRGWith.exists_adj_adj_of_adj_of_adj (h : G.IsSRGWith n k 0 1)
    {x a₀ a q : V} (hxa₀ : G.Adj x a₀) (hxa : G.Adj x a) (ha : a₀ ≠ a) (ha₀q : G.Adj a₀ q)
    (hqx : q ≠ x) : ∃ u, G.Adj a u ∧ G.Adj u q := by
  have haq : a ≠ q := by
    rintro rfl
    exact cliqueFree_three_iff.1 h.cliqueFree_three x a₀ hxa₀ a hxa ha₀q
  have hnaq : ¬G.Adj a q := fun haq' ↦
    hqx (h.eq_of_adj_of_adj ha hxa₀.symm hxa ha₀q haq'.symm).symm
  obtain ⟨u, hu⟩ := h.commonNeighbors_nonempty one_pos haq hnaq
  obtain ⟨hau, hqu⟩ := G.mem_commonNeighbors.1 hu
  exact ⟨u, hau, hqu.symm⟩

/-- **Uniqueness of the pentagon.** A strongly regular graph with parameters `(5, 2, 0, 1)` is
isomorphic to the pentagon `C₅`. -/
theorem IsSRGWith.nonempty_iso_cycleGraph_five (h : G.IsSRGWith 5 2 0 1) :
    Nonempty (G ≃g cycleGraph 5) := by
  classical
  have hT := cliqueFree_three_iff.1 h.cliqueFree_three
  obtain ⟨x⟩ : Nonempty V := by
    rw [← Fintype.card_pos_iff, h.card]
    norm_num
  -- `x` has two neighbours `a` and `b`; let `c` and `d` be their neighbours other than `x`.
  obtain ⟨a, b, hab, hNx⟩ :=
    Finset.card_eq_two.1 ((G.card_neighborFinset_eq_degree x).trans (h.regular x))
  have hxa : G.Adj x a := by simp [← mem_neighborFinset, hNx]
  have hxb : G.Adj x b := by simp [← mem_neighborFinset, hNx]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (h.card_erase_neighborFinset hxa.symm)
  obtain ⟨d, hd⟩ := Finset.card_eq_one.1 (h.card_erase_neighborFinset hxb.symm)
  have hNb := adj_iff_of_erase_neighborFinset_eq hxb.symm hd
  have hac : G.Adj a c := (adj_iff_of_erase_neighborFinset_eq hxa.symm hc c).2 (by simp)
  have hbd : G.Adj b d := (hNb d).2 (by simp)
  have hcx : c ≠ x := Finset.ne_of_mem_erase (hc ▸ Finset.mem_singleton_self c)
  -- `b` and `c` have a common neighbour `e`, which is the neighbour `d` of `b` other than `x`.
  obtain ⟨e, hbe, hec⟩ := h.exists_adj_adj_of_adj_of_adj hxa hxb hab hac hcx
  have hcd : G.Adj c d := by
    rcases (hNb e).1 hbe with rfl | he
    · exact absurd hac (hT e a hxa c hec)
    · exact (Finset.mem_singleton.1 he ▸ hec).symm
  -- `x, a, c, d, b` is a pentagon in `G`.
  let ψ : Fin 5 → V := ![x, a, c, d, b]
  have hom : ∀ ⦃i j⦄, (cycleGraph 5).Adj i j → G.Adj (ψ i) (ψ j) := by
    intro i j hij
    -- Each edge of the model is, up to symmetry, one of the adjacencies established above.
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | assumption
      | exact Adj.symm (by assumption)
  exact (Hom.nonempty_iso_of_cliqueFree_three ⟨ψ, @hom⟩ h.cliqueFree_three (by simp [h.card])
    (by decide) (by decide)).map Iso.symm

/-- The pentagon is isomorphic to its complement. -/
theorem _root_.TauCeti.nonempty_iso_compl_cycleGraph_five :
    Nonempty (cycleGraph 5 ≃g (cycleGraph 5)ᶜ) :=
  -- The complement parameters reduce to the same four numerals, 5, 2, 0 and 1.
  cycleGraph_five_isSRGWith.compl.nonempty_iso_cycleGraph_five.map Iso.symm

/-- The labelling of the Petersen graph used to recognize it: `x = {3, 4}`, its neighbours
`a₀ = {1, 2}`, `a₁ = {0, 2}`, `a₂ = {0, 1}`, the further neighbours `p = {0, 3}` and
`p' = {0, 4}` of `a₀`, and the common neighbours `u₁ = {1, 4}`, `u₁' = {1, 3}`, `u₂ = {2, 4}` and
`u₂' = {2, 3}` of `a₁` and `a₂` with `p` and `p'`. -/
private def petersenLabel (i : Fin 10) : {s : Finset (Fin 5) | s.card = 2} :=
  ⟨![{3, 4}, {1, 2}, {0, 2}, {0, 1}, {0, 3}, {0, 4}, {1, 4}, {1, 3}, {2, 4}, {2, 3}] i, by
    revert i
    decide⟩

/-- The labelling of the Petersen graph is a bijection. -/
private theorem bijective_petersenLabel : Function.Bijective petersenLabel :=
  (Fintype.bijective_iff_injective_and_card _).2
    ⟨by decide, by rw [Fintype.card_fin, petersenGraph_card.1]⟩

/-- In a strongly regular graph with parameters `(n, 3, 0, 1)`, let `a₁` and `a₂` be distinct
neighbours of `x`, let `q` and `q'` be vertices not adjacent to `x`, let `u` be a common
neighbour of `a₁` and `q`, and let `v ≠ v'` be common neighbours of `a₂` with `q` and with `q'`.
Then `u` is adjacent to `v'`: this is the hexagon edge in the labelling of the Petersen graph. -/
private theorem IsSRGWith.adj_of_hexagon (h : G.IsSRGWith n 3 0 1)
    {x a₁ a₂ q q' u v v' : V} (hxa₁ : G.Adj x a₁) (hxa₂ : G.Adj x a₂) (ha : a₁ ≠ a₂)
    (hxq : ¬G.Adj x q) (hxq' : ¬G.Adj x q') (ha₁u : G.Adj a₁ u) (huq : G.Adj u q)
    (ha₂v : G.Adj a₂ v) (hvq : G.Adj v q) (ha₂v' : G.Adj a₂ v') (hv'q' : G.Adj v' q')
    (hvv' : v ≠ v') : G.Adj u v' := by
  classical
  have hT := cliqueFree_three_iff.1 h.cliqueFree_three
  -- The neighbours of `a₂` are `x`, `v` and `v'`.
  have hNa₂ : G.neighborFinset a₂ = {x, v, v'} := by
    refine (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hxa₂.symm, ha₂v,
      ha₂v']) ?_).symm
    rw [card_neighborFinset_eq_degree, h.regular a₂]
    exact (Finset.card_eq_three.2
      ⟨x, v, v', fun hxv ↦ hxq (hxv ▸ hvq), fun hxv' ↦ hxq' (hxv' ▸ hv'q'), hvv', rfl⟩).ge
  -- `u` and `a₂` are distinct and nonadjacent, and their common neighbour is `v'`.
  have hux : u ≠ x := fun hux ↦ hxq (hux ▸ huq)
  have hua₂ : u ≠ a₂ := by
    rintro rfl
    exact hT x a₁ hxa₁ u hxa₂ ha₁u
  have hnua₂ : ¬G.Adj u a₂ := fun hua₂' ↦ hux (h.eq_of_adj_of_adj ha ha₁u hua₂' hxa₁.symm hxa₂)
  obtain ⟨w, hw⟩ := h.commonNeighbors_nonempty one_pos hua₂ hnua₂
  obtain ⟨huw, ha₂w⟩ := G.mem_commonNeighbors.1 hw
  have hw' : w = x ∨ w = v ∨ w = v' := by
    simpa [hNa₂] using (G.mem_neighborFinset a₂ w).2 ha₂w
  rcases hw' with rfl | rfl | rfl
  · exact absurd ha₁u (hT w a₁ hxa₁ u huw.symm)
  · exact absurd hvq (hT u w huw q huq)
  · exact huw

/-- **Uniqueness of the Petersen graph.** A strongly regular graph with parameters
`(10, 3, 0, 1)` is isomorphic to the Petersen graph. -/
theorem IsSRGWith.nonempty_iso_petersenGraph (h : G.IsSRGWith 10 3 0 1) :
    Nonempty (G ≃g petersenGraph) := by
  classical
  have hT := cliqueFree_three_iff.1 h.cliqueFree_three
  obtain ⟨x⟩ : Nonempty V := by
    rw [← Fintype.card_pos_iff, h.card]
    norm_num
  -- `x` has three neighbours `a₀`, `a₁`, `a₂`, and `a₀` has two neighbours `p`, `p'` other
  -- than `x`.
  obtain ⟨a₀, a₁, a₂, h01, h02, h12, hNx⟩ :=
    Finset.card_eq_three.1 ((G.card_neighborFinset_eq_degree x).trans (h.regular x))
  have hxa₀ : G.Adj x a₀ := by simp [← mem_neighborFinset, hNx]
  have hxa₁ : G.Adj x a₁ := by simp [← mem_neighborFinset, hNx]
  have hxa₂ : G.Adj x a₂ := by simp [← mem_neighborFinset, hNx]
  obtain ⟨p, p', hpp', hp⟩ := Finset.card_eq_two.1 (h.card_erase_neighborFinset hxa₀.symm)
  have hNa₀ := adj_iff_of_erase_neighborFinset_eq hxa₀.symm hp
  have ha₀p : G.Adj a₀ p := (hNa₀ p).2 (by simp)
  have ha₀p' : G.Adj a₀ p' := (hNa₀ p').2 (by simp)
  have hpx : p ≠ x := Finset.ne_of_mem_erase (s := G.neighborFinset a₀) (by simp [hp])
  have hp'x : p' ≠ x := Finset.ne_of_mem_erase (s := G.neighborFinset a₀) (by simp [hp])
  have hxp : ¬G.Adj x p := hT a₀ x hxa₀.symm p ha₀p
  have hxp' : ¬G.Adj x p' := hT a₀ x hxa₀.symm p' ha₀p'
  -- `u₁`, `u₁'`, `u₂`, `u₂'` are the common neighbours of `a₁` and `a₂` with `p` and `p'`.
  obtain ⟨u₁, ha₁u₁, hu₁p⟩ := h.exists_adj_adj_of_adj_of_adj hxa₀ hxa₁ h01 ha₀p hpx
  obtain ⟨u₁', ha₁u₁', hu₁'p'⟩ := h.exists_adj_adj_of_adj_of_adj hxa₀ hxa₁ h01 ha₀p' hp'x
  obtain ⟨u₂, ha₂u₂, hu₂p⟩ := h.exists_adj_adj_of_adj_of_adj hxa₀ hxa₂ h02 ha₀p hpx
  obtain ⟨u₂', ha₂u₂', hu₂'p'⟩ := h.exists_adj_adj_of_adj_of_adj hxa₀ hxa₂ h02 ha₀p' hp'x
  -- `u₂ ≠ u₂'`, since otherwise `p` and `p'` would have the two common neighbours `a₀` and `u₂`.
  have hu₂ : u₂ ≠ u₂' := by
    rintro rfl
    have ha₀u₂ := h.eq_of_adj_of_adj hpp' ha₀p.symm ha₀p' hu₂p.symm hu₂'p'
    exact hT x a₀ hxa₀ a₂ hxa₂ (ha₀u₂ ▸ ha₂u₂.symm)
  have hu₁u₂' := h.adj_of_hexagon hxa₁ hxa₂ h12 hxp hxp' ha₁u₁ hu₁p ha₂u₂ hu₂p ha₂u₂' hu₂'p' hu₂
  have hu₁'u₂ := h.adj_of_hexagon hxa₁ hxa₂ h12 hxp' hxp ha₁u₁' hu₁'p' ha₂u₂' hu₂'p' ha₂u₂ hu₂p
    hu₂.symm
  -- The labelled vertices span a copy of the Petersen graph in `G`.
  let ψ : Fin 10 → V := ![x, a₀, a₁, a₂, p, p', u₁, u₁', u₂, u₂']
  have hom : ∀ ⦃i j⦄, (petersenGraph.comap petersenLabel).Adj i j → G.Adj (ψ i) (ψ j) := by
    intro i j hij
    -- Each edge of the model is, up to symmetry, one of the adjacencies established above.
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | assumption
      | exact Adj.symm (by assumption)
  obtain ⟨e⟩ := Hom.nonempty_iso_of_cliqueFree_three ⟨ψ, @hom⟩ h.cliqueFree_three
    (by simp [h.card]) (by decide) (by decide)
  exact ⟨e.symm.trans (.ofBijective petersenLabel bijective_petersenLabel fun _ _ ↦ comap_adj)⟩

end SimpleGraph

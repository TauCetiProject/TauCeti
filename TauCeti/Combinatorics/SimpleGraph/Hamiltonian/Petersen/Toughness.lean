/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Petersen.Basic
public import TauCeti.Combinatorics.SimpleGraph.Kneser.ErdosKoRado
public import Mathlib.Algebra.Order.Field.Rat
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Finite
import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Toughness
import TauCeti.Combinatorics.SimpleGraph.Kneser.Petersen
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The toughness of the Petersen graph

The toughness of a graph is the least value of `#S / c(G - S)` over the vertex sets `S` whose
deletion leaves at least two connected components, `c(G - S)` being their number. The Petersen
graph has toughness `4/3`. It is 1-tough, like every graph whose vertex deletions are all
Hamiltonian, but this bound is not attained.

* Whenever deleting `S` leaves at least two components, there are at most `3/4 · #S` of them.
  Every vertex deletion of the Petersen graph is Hamiltonian, so deleting `k ≥ 2` vertices leaves
  fewer than `k` components, and at most `10 - k` remain. The only case left is that of five
  deleted vertices leaving four components. One vertex from each component, chosen through any
  remaining vertex, would then form a coclique of size four, which is a star of `2`-subsets
  through one point; two different stars would have to fit into the five remaining vertices, but
  they share at most one vertex.
* Deleting the star of a point leaves the six `2`-subsets of the other four points, which form
  three disjoint edges, so four deleted vertices leave three components.

## Main results

* `TauCeti.four_mul_card_connectedComponent_petersenGraph_induce_compl_le`: deleting a set `S`
  that leaves at least two components leaves at most `3/4 · #S` of them.
* `TauCeti.card_connectedComponent_petersenGraph_induce_compl_kneserStar`: deleting the star of a
  point leaves three components.
* `TauCeti.isLeast_card_div_natCard_connectedComponent_petersenGraph`: the toughness of the
  Petersen graph is `4/3`.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory with Applications*, North-Holland, 1976,
  Theorem 4.2 and the remark following it on the Petersen graph.
-/

public section

namespace TauCeti

open SimpleGraph Finset

private theorem card_kneserStar_two_fin_five (a : Fin 5) : #(kneserStar 2 a) = 4 := by
  rw [card_kneserStar one_le_two]
  rfl

/-- Two stars of `2`-subsets of `Fin 5` through different points share at most one vertex, the
`2`-subset of the two points. -/
private theorem card_inter_kneserStar_le_one {a b : Fin 5} (hab : a ≠ b) :
    #(kneserStar 2 a ∩ kneserStar 2 b) ≤ 1 := by
  have key (s : {s : Finset (Fin 5) | s.card = 2}) (ha : a ∈ (s : Finset (Fin 5)))
      (hb : b ∈ (s : Finset (Fin 5))) : (s : Finset (Fin 5)) = {a, b} :=
    (eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
      (by rw [s.property, card_pair hab])).symm
  rw [card_le_one]
  intro s hs t ht
  simp only [mem_inter, mem_kneserStar] at hs ht
  exact Subtype.ext ((key s hs.1 hs.2).trans (key t ht.1 ht.2).symm)

/-- If deleting a set `S` of vertices from the Petersen graph leaves four components, every
remaining vertex lies in a star of `2`-subsets that avoids `S`. -/
private theorem exists_mem_kneserStar_subset_compl_of_card_connectedComponent_eq_four
    {S : Finset {s : Finset (Fin 5) | s.card = 2}}
    (hc : Nat.card (petersenGraph.induce ((S : Set _)ᶜ)).ConnectedComponent = 4)
    {y : {s : Finset (Fin 5) | s.card = 2}} (hy : y ∉ S) :
    ∃ a, y ∈ kneserStar 2 a ∧ kneserStar 2 a ⊆ Sᶜ := by
  obtain ⟨I, hyI, hI, hcard⟩ := (petersenGraph.induce ((S : Set _)ᶜ))
    |>.exists_isIndepSet_mem_card_eq_natCard_connectedComponent ⟨y, hy⟩
  let J := I.map (Function.Embedding.subtype _)
  have hJ : petersenGraph.IsIndepSet (J : Set _) := by
    intro x hx z hz hne hadj
    obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
    obtain ⟨z', hz', rfl⟩ := mem_map.mp hz
    exact hI hx' hz' (fun h ↦ hne (congrArg _ h)) hadj
  obtain ⟨a, ha⟩ := exists_eq_kneserStar_of_isIndepSet_petersenGraph hJ
    (by rw [card_map, hcard, hc])
  refine ⟨a, ha ▸ mem_map_of_mem _ hyI, ha ▸ fun x hx ↦ ?_⟩
  obtain ⟨x', -, rfl⟩ := mem_map.mp hx
  exact mem_compl.mpr x'.property

/-- Deleting five vertices of the Petersen graph never leaves four components. -/
private theorem card_connectedComponent_petersenGraph_induce_compl_ne_four
    {S : Finset {s : Finset (Fin 5) | s.card = 2}} (hS : #S = 5) :
    Nat.card (petersenGraph.induce ((S : Set _)ᶜ)).ConnectedComponent ≠ 4 := by
  intro hc
  have hSc : #Sᶜ = 5 := by rw [card_compl, hS, petersenGraph_card.1]
  obtain ⟨y, hy⟩ : Sᶜ.Nonempty := card_pos.mp (by omega)
  obtain ⟨a, -, ha⟩ :=
    exists_mem_kneserStar_subset_compl_of_card_connectedComponent_eq_four hc (mem_compl.mp hy)
  -- the star through `a` has four vertices, so it misses some remaining vertex `z`
  obtain ⟨z, hz, hza⟩ : ∃ z ∈ Sᶜ, z ∉ kneserStar 2 a := by
    by_contra! h
    have := card_le_card h
    rw [hSc, card_kneserStar_two_fin_five] at this
    omega
  obtain ⟨b, hzb, hb⟩ :=
    exists_mem_kneserStar_subset_compl_of_card_connectedComponent_eq_four hc (mem_compl.mp hz)
  have hab : a ≠ b := by
    rintro rfl
    exact hza hzb
  -- two stars with at most one common vertex do not fit into five vertices
  have hunion := card_union_add_card_inter (kneserStar 2 a) (kneserStar 2 b)
  have hle := card_le_card (union_subset ha hb)
  rw [card_kneserStar_two_fin_five, card_kneserStar_two_fin_five] at hunion
  have := card_inter_kneserStar_le_one hab
  omega

/-- If deleting a set `S` of vertices from the Petersen graph leaves at least two components,
then it leaves at most `3/4 · #S` of them. -/
theorem four_mul_card_connectedComponent_petersenGraph_induce_compl_le
    {S : Finset {s : Finset (Fin 5) | s.card = 2}}
    (hS : 2 ≤ Nat.card (petersenGraph.induce ((S : Set _)ᶜ)).ConnectedComponent) :
    4 * Nat.card (petersenGraph.induce ((S : Set _)ᶜ)).ConnectedComponent ≤ 3 * #S := by
  -- at most as many components as remaining vertices
  have hrem : Nat.card (petersenGraph.induce ((S : Set _)ᶜ)).ConnectedComponent + #S ≤ 10 := by
    have h := Nat.card_le_card_of_surjective _
      fun C : (petersenGraph.induce ((S : Set _)ᶜ)).ConnectedComponent ↦ C.exists_rep
    have hcard : Nat.card ((S : Set {s : Finset (Fin 5) | s.card = 2})ᶜ : Set _) = 10 - #S := by
      rw [Nat.card_coe_set_eq, ← coe_compl, Set.ncard_coe_finset, card_compl,
        petersenGraph_card.1]
    have := card_le_univ S
    rw [petersenGraph_card.1] at this
    omega
  have hne := card_connectedComponent_petersenGraph_induce_compl_ne_four (S := S)
  rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · -- the Petersen graph is connected, as it has a Hamiltonian path
    obtain ⟨w, p, hp⟩ := exists_isHamiltonian_walk_petersenGraph ⟨{0, 1}, by decide⟩
    have := hp.card_connectedComponent_induce_compl_le_add_one ∅
    rw [card_empty] at this
    omega
  · have hle := card_connectedComponent_petersenGraph_induce_compl_le ⟨v, hv⟩
    by_cases h : 1 < #S
    · have hlt := card_connectedComponent_induce_compl_lt_of_isHamiltonian_induce_ne
        (isHamiltonian_petersenGraph_induce_ne v) hv h
      by_cases h5 : #S = 5
      · have := hne h5
        omega
      · omega
    · omega

/-- Two adjacent vertices of the Petersen graph avoiding the point `4` are complementary
`2`-subsets of `{0, 1, 2, 3}`, so they get the same label: the one of them that contains `0`. -/
private theorem ite_eq_ite_of_adj_of_four_notMem {x y : {s : Finset (Fin 5) | s.card = 2}}
    (hx4 : 4 ∉ (x : Finset (Fin 5))) (hy4 : 4 ∉ (y : Finset (Fin 5)))
    (hadj : petersenGraph.Adj x y) :
    (if 0 ∈ (x : Finset (Fin 5)) then (x : Finset (Fin 5)) else {0, 1, 2, 3} \ x) =
      if 0 ∈ (y : Finset (Fin 5)) then (y : Finset (Fin 5)) else {0, 1, 2, 3} \ y := by
  have hdisj := (kneserGraph_adj.mp hadj).2
  have hU {z : {s : Finset (Fin 5) | s.card = 2}} (hz : 4 ∉ (z : Finset (Fin 5))) :
      (z : Finset (Fin 5)) ⊆ {0, 1, 2, 3} := by
    intro i hi
    have h4 : i ≠ 4 := by
      rintro rfl
      exact hz hi
    fin_cases i <;> simp_all
  -- two disjoint `2`-subsets of `{0, 1, 2, 3}` are complements of each other there
  have hxy : (x : Finset (Fin 5)) ∪ y = {0, 1, 2, 3} :=
    eq_of_subset_of_card_le (union_subset (hU hx4) (hU hy4))
      (by rw [card_union_of_disjoint hdisj, x.property, y.property]; rfl)
  have hx : {0, 1, 2, 3} \ (y : Finset (Fin 5)) = x := by
    rw [← hxy, union_sdiff_right, sdiff_eq_self_of_disjoint hdisj]
  have hy : {0, 1, 2, 3} \ (x : Finset (Fin 5)) = y := by
    rw [← hxy, union_sdiff_left, sdiff_eq_self_of_disjoint hdisj.symm]
  by_cases h0 : (0 : Fin 5) ∈ (x : Finset (Fin 5))
  · simp only [h0, disjoint_left.mp hdisj h0, ↓reduceIte, hx]
  · have h0y : (0 : Fin 5) ∈ (y : Finset (Fin 5)) := by
      have h0 : (0 : Fin 5) ∈ ({0, 1, 2, 3} : Finset (Fin 5)) := by decide
      rw [← hxy, mem_union] at h0
      tauto
    simp only [h0, h0y, ↓reduceIte, hy]

/-- Deleting the star of the point `4` from the Petersen graph leaves three components: the
remaining six `2`-subsets of `{0, 1, 2, 3}` form three disjoint edges. -/
private theorem card_connectedComponent_petersenGraph_induce_compl_kneserStar_four :
    Nat.card (petersenGraph.induce ((kneserStar 2 (4 : Fin 5) : Set _)ᶜ)).ConnectedComponent =
      3 := by
  refine le_antisymm ?_ ?_
  · have h := card_connectedComponent_induce_compl_lt_of_isHamiltonian_induce_ne
      (isHamiltonian_petersenGraph_induce_ne ⟨{0, 4}, by decide⟩) (S := kneserStar 2 4)
      (by simp) (by rw [card_kneserStar_two_fin_five]; decide)
    rw [card_kneserStar_two_fin_five] at h
    omega
  · -- a `2`-subset of `{0, 1, 2, 3}` and its complement there have the same label
    let φ (x : ((kneserStar 2 (4 : Fin 5) : Set {s : Finset (Fin 5) | s.card = 2})ᶜ : Set _)) :
        Finset (Fin 5) :=
      if 0 ∈ (x : Finset (Fin 5)) then x else {0, 1, 2, 3} \ x
    have hφ : ∀ x y : ((kneserStar 2 (4 : Fin 5) : Set {s : Finset (Fin 5) | s.card = 2})ᶜ :
        Set _), petersenGraph.Adj (x : {s : Finset (Fin 5) | s.card = 2}) y → φ x = φ y :=
      fun x y ↦ ite_eq_ite_of_adj_of_four_notMem
        (fun h ↦ x.property (mem_kneserStar.mpr h)) (fun h ↦ y.property (mem_kneserStar.mpr h))
    have hreach {x y} (h : (petersenGraph.induce
        ((kneserStar 2 (4 : Fin 5) : Set _)ᶜ)).Reachable x y) : φ x = φ y := by
      obtain ⟨p⟩ := h
      induction p with
      | nil => rfl
      | cons h _ ih => exact (hφ _ _ h).trans ih
    let r : Fin 3 → ((kneserStar 2 (4 : Fin 5) : Set {s : Finset (Fin 5) | s.card = 2})ᶜ :
        Set _) :=
      ![⟨⟨{0, 1}, by decide⟩, by simp⟩, ⟨⟨{0, 2}, by decide⟩, by simp⟩,
        ⟨⟨{0, 3}, by decide⟩, by simp⟩]
    have hinj : Function.Injective fun i ↦ (petersenGraph.induce
        ((kneserStar 2 (4 : Fin 5) : Set _)ᶜ)).connectedComponentMk (r i) := by
      intro i j h
      have := hreach (ConnectedComponent.exact h)
      revert this
      fin_cases i <;> fin_cases j <;> decide
    simpa using Nat.card_le_card_of_injective _ hinj

/-- Deleting the star of a point `a`, the four `2`-subsets containing it, from the Petersen graph
leaves three components: the remaining six `2`-subsets of the other four points form three
disjoint edges. -/
theorem card_connectedComponent_petersenGraph_induce_compl_kneserStar (a : Fin 5) :
    Nat.card (petersenGraph.induce ((kneserStar 2 a : Set _)ᶜ)).ConnectedComponent = 3 := by
  -- the transposition of `4` and `a` maps the star of `4` onto the star of `a`
  let φ := (Equiv.swap 4 a).kneserGraphIso 2
  have hbij : Set.BijOn φ ((kneserStar 2 (4 : Fin 5) : Set _)ᶜ) ((kneserStar 2 a : Set _)ᶜ) :=
    Equiv.bijOn (e := φ.toEquiv) fun s ↦ by simp [φ, Equiv.kneserGraphIso_apply]
  rw [← Nat.card_congr (φ.induce hbij).connectedComponentEquiv]
  exact card_connectedComponent_petersenGraph_induce_compl_kneserStar_four

/-- The toughness of the Petersen graph is `4/3`: over the vertex sets `S` whose deletion leaves
at least two components, the least value of `#S` divided by the number of components is `4/3`. -/
theorem isLeast_card_div_natCard_connectedComponent_petersenGraph :
    IsLeast {r : ℚ | ∃ S : Finset {s : Finset (Fin 5) | s.card = 2},
      2 ≤ Nat.card (petersenGraph.induce ((S : Set _)ᶜ)).ConnectedComponent ∧
        r = #S / Nat.card (petersenGraph.induce ((S : Set _)ᶜ)).ConnectedComponent} (4 / 3) := by
  refine ⟨⟨kneserStar 2 4, ?_, ?_⟩, ?_⟩
  · rw [card_connectedComponent_petersenGraph_induce_compl_kneserStar]
    decide
  · rw [card_connectedComponent_petersenGraph_induce_compl_kneserStar,
      card_kneserStar_two_fin_five]
    norm_num
  · rintro r ⟨S, hS, rfl⟩
    have h := four_mul_card_connectedComponent_petersenGraph_induce_compl_le hS
    rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast (by omega))]
    exact_mod_cast (by omega)

end TauCeti

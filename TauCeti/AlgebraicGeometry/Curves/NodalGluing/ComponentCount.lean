/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import TauCeti.Combinatorics.Graph.Serre.Card
import TauCeti.Combinatorics.Graph.Serre.Cycle.FiniteBasis
import TauCeti.Data.Set.Card.Arithmetic

/-!
# Counting the components of a stable tree of components

Let a marked nodal curve have finitely many components `ι`, marks labelled by `L`, and a finite
tree as Serre graph (`TauCeti.NodalGluing.serreGraph`), as for a curve of genus zero with rational
components. Then the curve has one node fewer than components
(`NodalGluing.natCard_add_one_of_isTree`), by the Euler formula for finite trees
(`TauCeti.SerreGraph.IsTree.card_geomEdge_add_one`).

Suppose moreover that every component other than one component `i₀` carries at least three
special points. This is the stability condition of the contracted components of a stable map
whose only non-contracted component is `i₀`, as for a genus-zero stable map in a class that does
not split into classes of nonconstant spheres, such as the line class of complex projective space.
Then

`#ι + deg i₀ + #(marks on i₀) ≤ #L + 1`

(`NodalGluing.Marking.natCard_add_degree_add_encard_le`), where `deg i₀` is the degree of `i₀` in
the Serre graph, its number of branches. Indeed, the special points of a component are at most its
branches and its marks (`NodalGluing.Marking.encard_specialPoints_le_degree_add`), the branches
and the marks of all components number `2(#ι - 1) + #L`, and the `#ι - 1` components other than
`i₀` take at least `3(#ι - 1)` of them. If the curve has a component other than `i₀`, then `i₀`
carries a branch, since the tree is connected, and so `#ι + #(marks on i₀) ≤ #L`
(`NodalGluing.Marking.natCard_add_encard_le_of_ne`).

So a stable map with a single non-contracted component and `#L` marks has at most `#L` components
as soon as it has a node, and then the marks on its non-contracted component number at most
`#L - #ι`. These bounds describe the stable maps with contracted components that compactify a
space of maps from smooth marked curves.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2 (1997), 45–96, §1, for stable
  maps and the stability condition of their contracted components.
* J.-P. Serre, *Trees*, Chapter I, §2.2, for trees.
-/

public section

namespace TauCeti

namespace NodalGluing

variable {ι Flag : Type*} {X : ι → Type*} {d : FlagPairData ι Flag X} {L : Type*}
  {m : Marking d L} [Finite ι]

/-- **A tree of components has one node fewer than components.** For a nodal curve with finitely
many components whose Serre graph is a tree, the flag pairs, the nodes of the curve, number one
fewer than the components. -/
theorem natCard_add_one_of_isTree (hT : (serreGraph d).IsTree) :
    Nat.card Flag + 1 = Nat.card ι := by
  have : Finite (Flag × Bool) := hT.isAcyclic.finite_E
  have hE : Nat.card (Flag × Bool) = 2 * Nat.card (serreGraph d).GeomEdge :=
    (serreGraph d).card_E_eq_two_mul_card_geomEdge
  have hV : Nat.card (serreGraph d).GeomEdge + 1 = Nat.card ι := hT.card_geomEdge_add_one
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hE
  omega

/-- **The stability bound on a tree of components.** Let a marked nodal curve have finitely many
components and a tree as Serre graph, and let every component other than `i₀` carry at least three
special points, as do the contracted components of a stable map whose only non-contracted
component is `i₀`. Then the number of components, the degree of `i₀` in the Serre graph and the
number of marks on `i₀` add up to at most one more than the number of marks. -/
theorem Marking.natCard_add_degree_add_encard_le (hT : (serreGraph d).IsTree) {i₀ : ι}
    (hstab : ∀ i ≠ i₀, 2 < (m.specialPoints i).encard) :
    (Nat.card ι : ℕ∞) + (serreGraph d).degree i₀ + {l | (m.point l).1 = i₀}.encard ≤
      ENat.card L + 1 := by
  classical
  cases finite_or_infinite L
  swap
  · simp
  have := Fintype.ofFinite ι
  have : Finite (Flag × Bool) := hT.isAcyclic.finite_E
  -- The branches and the marks of all components number `#(Flag × Bool) + #L`.
  have hsum : ∑ i : ι, ({p : Flag × Bool | (flagPoint d p).1 = i}.encard +
      {l | (m.point l).1 = i}.encard) = Nat.card (Flag × Bool) + Nat.card L := by
    rw [Finset.sum_add_distrib, ← ENat.card_eq_sum_encard_fiberwise,
      ← ENat.card_eq_sum_encard_fiberwise, ENat.card_eq_coe_natCard, ENat.card_eq_coe_natCard]
  -- Every component other than `i₀` has at least three of them.
  have key : (Finset.univ.erase i₀).card • (3 : ℕ∞) +
      ({p : Flag × Bool | (flagPoint d p).1 = i₀}.encard + {l | (m.point l).1 = i₀}.encard) ≤
      Nat.card (Flag × Bool) + Nat.card L := by
    rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), add_comm]
    gcongr
    refine Finset.card_nsmul_le_sum _ _ _ fun i hi => ?_
    rw [← serreGraph_degree]
    exact (Order.add_one_le_of_lt (hstab i (Finset.ne_of_mem_erase hi))).trans
      (m.encard_specialPoints_le_degree_add i)
  have hF := natCard_add_one_of_isTree hT
  have hcard : (Finset.univ.erase i₀).card + 1 = Nat.card ι := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Nat.card_eq_fintype_card,
      Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨i₀⟩)]
  rw [serreGraph_degree, ENat.card_eq_coe_natCard]
  lift {p : Flag × Bool | (flagPoint d p).1 = i₀}.encard to ℕ using
    Set.encard_ne_top_iff.2 (Set.toFinite _) with a
  lift {l | (m.point l).1 = i₀}.encard to ℕ using Set.encard_ne_top_iff.2 (Set.toFinite _) with b
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at key
  rw [← hcard] at hF ⊢
  simp only [nsmul_eq_mul] at key
  norm_cast at key ⊢
  omega

/-- **The stability bound on a tree of components with a node.** Under the hypotheses of
`NodalGluing.Marking.natCard_add_degree_add_encard_le`, if the curve has a component other than
`i₀`, then the number of components and the number of marks on `i₀` add up to at most the number
of marks. -/
theorem Marking.natCard_add_encard_le_of_ne (hT : (serreGraph d).IsTree) {i₀ j : ι}
    (hj : j ≠ i₀) (hstab : ∀ i ≠ i₀, 2 < (m.specialPoints i).encard) :
    (Nat.card ι : ℕ∞) + {l | (m.point l).1 = i₀}.encard ≤ ENat.card L := by
  have h := m.natCard_add_degree_add_encard_le hT hstab
  have hdeg : 1 ≤ (serreGraph d).degree i₀ := Order.one_le_iff_ne_zero.2
    ((((serreGraph d).connected_iff.1 hT.connected).2).degree_ne_zero (b := j) hj)
  rw [add_right_comm] at h
  exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 ((add_le_add_right hdeg _).trans h)

end NodalGluing

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.F4.ShortRoot.PrimeField.ChevalleyRelations
public import TauCeti.Algebra.Lie.F4.ShortRoot.PrimeField.RankOne.Long
public import TauCeti.Algebra.Lie.F4.ShortRoot.PrimeField.RankOne.Short
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.RankOne

/-!
# Commuting rank-one subgroups in the characteristic-two F₄ carrier

In the Dynkin diagram of type `F₄`, numbered `0 — 1 ⇒ 2 — 3`, the long nodes are `0` and `1` and
the short nodes are `2` and `3`. A long node and a short node are joined only in the pair
`(1, 2)`; for each of the other three pairs the two simple roots are orthogonal, and neither their
sum nor their difference is a root.

For such a pair, this file shows that the two rank-one subgroups of the carrier generated over
`𝔽₂`, the images of `TauCeti.F4ShortRoot.PrimeField.longRankOnePoints` and of
`TauCeti.F4ShortRoot.PrimeField.shortRankOnePoints`, commute elementwise and meet trivially.
Multiplication therefore embeds the product of two copies of `SL₂` into the carrier. The
intersection is trivial because the centre of `SL₂` is trivial in characteristic two; in the
carrier over a ring where `-1 ≠ 1` the two central involutions could coincide.

The pair `(0, 3)` of end nodes is the one exchanged by the exceptional isogeny, so the product of
its two rank-one subgroups carries the rank-one subgroup of the Ree groups `²F₄(q)` attached to
that orbit of nodes.

## Main results

* `TauCeti.F4ShortRoot.PrimeField.commute_longRankOnePoints_shortRankOnePoints`: the two rank-one
  subgroups at nonadjacent nodes commute.
* `TauCeti.F4ShortRoot.PrimeField.longRankOnePoints_eq_shortRankOnePoints_iff`: they meet only in
  the identity.
* `TauCeti.F4ShortRoot.PrimeField.longRankOnePoints_mul_shortRankOnePoints_inj`: a product of an
  element of the first and an element of the second determines both.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, §3 and §6.
* R. W. Carter, *Simple Groups of Lie Type*, Chapter 6.
-/

public section

open scoped MatrixGroups
open Matrix.SpecialLinearGroup

namespace TauCeti.F4ShortRoot.PrimeField

variable (K : Type*) [Field K] [Algebra (ZMod 2) K] {i j : Fin 2}

/-- **Rank-one subgroups at nonadjacent nodes commute.** For a long node and a short node of the
`F₄` diagram that are not joined, every element of the long-node copy of `SL₂` commutes with
every element of the short-node copy. -/
theorem commute_longRankOnePoints_shortRankOnePoints
    (hij : CartanMatrix.F₄ (i.castAdd 2) (j.natAdd 2) = 0) (g h : SL(2, K)) :
    Commute (longRankOnePoints K i g) (shortRankOnePoints K j h) := by
  have hne : i.castAdd 2 ≠ j.natAdd 2 := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  -- Each root element of the short-node subgroup commutes with the long-node subgroup.
  have hroot : ∀ x : points K,
      (∀ t, Commute (rootSubgroupPoints (.inl (i.castAdd 2)) K t) x) →
      (∀ t, Commute (rootSubgroupPoints (.inr (i.castAdd 2)) K t) x) →
      ∀ g, Commute (longRankOnePoints K i g) x := by
    intro x hpos hneg g
    have hle := (longRankOnePoints K i).sl2_range_le_of_transvection_mem
      (H := Subgroup.centralizer {x})
      (fun t ↦ Subgroup.mem_centralizer_singleton_iff.mpr <| by
        simpa only [longRankOnePoints_upper_transvection] using hpos _)
      (fun t ↦ Subgroup.mem_centralizer_singleton_iff.mpr <| by
        simpa only [longRankOnePoints_lower_transvection] using hneg _)
    exact Subgroup.mem_centralizer_singleton_iff.mp (hle ⟨g, rfl⟩)
  have hle := (shortRankOnePoints K j).sl2_range_le_of_transvection_mem
    (H := Subgroup.centralizer {longRankOnePoints K i g})
    (fun t ↦ Subgroup.mem_centralizer_singleton_iff.mpr <| by
      simpa only [shortRankOnePoints_upper_transvection] using
        (hroot _ (fun s ↦ commute_rootSubgroupPoints_inl_inl hij K s _)
          (fun s ↦ commute_rootSubgroupPoints_inr_inl hne K s _) g).symm)
    (fun t ↦ Subgroup.mem_centralizer_singleton_iff.mpr <| by
      simpa only [shortRankOnePoints_lower_transvection] using
        (hroot _ (fun s ↦ commute_rootSubgroupPoints_inl_inr hne K s _)
          (fun s ↦ commute_rootSubgroupPoints_inr_inr hij K s _) g).symm)
  exact (Subgroup.mem_centralizer_singleton_iff.mp (hle ⟨h, rfl⟩)).symm

/-- **Rank-one subgroups at nonadjacent nodes meet trivially.** An element of the long-node copy
of `SL₂` equal to an element of the short-node copy is central in `SL₂`, and in characteristic two
the centre of `SL₂` is trivial. -/
theorem longRankOnePoints_eq_shortRankOnePoints_iff
    (hij : CartanMatrix.F₄ (i.castAdd 2) (j.natAdd 2) = 0) (g h : SL(2, K)) :
    longRankOnePoints K i g = shortRankOnePoints K j h ↔ g = 1 ∧ h = 1 := by
  refine ⟨fun hgh ↦ ?_, by rintro ⟨rfl, rfl⟩; rw [map_one, map_one]⟩
  have hcenter : g ∈ Subgroup.center SL(2, K) := by
    rw [Subgroup.mem_center_iff]
    intro g'
    apply longRankOnePoints_injective K i
    rw [map_mul, map_mul, hgh]
    exact (commute_longRankOnePoints_shortRankOnePoints K hij g' h).eq
  have hneg : (-1 : SL(2, K)) = 1 := by
    have h2 : (-1 : K) = 1 := by
      simpa only [map_neg, map_one] using
        congrArg (algebraMap (ZMod 2) K) (by decide : (-1 : ZMod 2) = 1)
    ext a b
    simp [Matrix.one_apply, apply_ite, h2]
  have hg : g = 1 := (mem_center_iff_eq_one_or_eq_neg_one.mp hcenter).elim id (·.trans hneg)
  subst hg
  refine ⟨rfl, shortRankOnePoints_injective K j ?_⟩
  rw [← hgh, map_one, map_one]

/-- **Multiplication embeds the product of the two rank-one subgroups at nonadjacent nodes.** A
product of an element of the long-node copy of `SL₂` and an element of the short-node copy
determines both factors. -/
theorem longRankOnePoints_mul_shortRankOnePoints_inj
    (hij : CartanMatrix.F₄ (i.castAdd 2) (j.natAdd 2) = 0) {g g' h h' : SL(2, K)} :
    longRankOnePoints K i g * shortRankOnePoints K j h =
        longRankOnePoints K i g' * shortRankOnePoints K j h' ↔ g = g' ∧ h = h' := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hmeet : longRankOnePoints K i (g'⁻¹ * g) = shortRankOnePoints K j (h' * h⁻¹) := by
    rw [map_mul, map_mul, map_inv, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc,
      eq_mul_inv_iff_mul_eq]
    exact heq
  obtain ⟨hg, hh⟩ := (longRankOnePoints_eq_shortRankOnePoints_iff K hij _ _).mp hmeet
  exact ⟨(inv_mul_eq_one.mp hg).symm, (mul_inv_eq_one.mp hh).symm⟩

end TauCeti.F4ShortRoot.PrimeField

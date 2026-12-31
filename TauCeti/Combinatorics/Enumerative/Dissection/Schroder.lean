/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Dissection.Count
public import TauCeti.Combinatorics.Enumerative.Dissection.Tree
public import TauCeti.Combinatorics.Tree.Plane.STree.LeafSeries

/-!
# Plane trees counted by leaves and the small Schröder numbers

For `m ≥ 2`, the tree of a dissection is a bijection from the `S`-dissections of the convex
`(m + 1)`-gon with `r` regions onto the plane `S`-trees with `m` leaves and `r` internal vertices
(`TauCeti.Polygon.bijOn_dissectionTree`). Taking all numbers of regions together, it is a bijection
from all the `S`-dissections onto all the plane `S`-trees with `m` leaves.

For `S = {2, 3, …}` and `m ≥ 2` the `S`-dissections have no two-sided regions, and they are all the
dissections, since every region of a dissection has at least three sides. These are counted by the
small Schröder numbers (`TauCeti.card_dissections`). So the plane trees with `m` leaves in which
every internal vertex has at least two children number `s_m = 1, 1, 3, 11, 45, 197, …` for
`m = 1, 2, …`. These are the coefficients of the series `v = t + ∑_{k ≥ 2} vᵏ` counting these trees
by leaves (`TauCeti.PlaneTree.sTreeLeafSeries`).

## Main results

* `TauCeti.Polygon.bijOn_dissectionTree_leafSTrees`: for `m ≥ 2`, the tree of a dissection is a
  bijection from the `S`-dissections of the `(m + 1)`-gon onto the plane `S`-trees with `m` leaves.
* `TauCeti.Polygon.card_sDissections_eq_card_leafSTrees`: these two sets have the same cardinality.
* `TauCeti.PlaneTree.card_leafSTrees_Ici_two`: for `m ≠ 0`, the plane `{2, 3, …}`-trees with `m`
  leaves number `Nat.smallSchroder m`.
* `TauCeti.PlaneTree.coeff_sTreeLeafSeries_Ici_two`: for `m ≠ 0`, the coefficient of `tᵐ` in the
  leaf series of plane `{2, 3, …}`-trees is `Nat.smallSchroder m`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Proposition 6.2.1 (vi) and § 6.2.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Example I.15 and Note I.41, pp. 69–70.
-/

public section

open Finset TauCeti.PlaneTree

namespace TauCeti

namespace Polygon

variable {m : ℕ}

/-- **The tree of a dissection, all numbers of regions together.** For `m ≥ 2`, sending a
dissection to its tree is a bijection from the `S`-dissections of the convex `(m + 1)`-gon onto the
plane `S`-trees with `m` leaves. For `1 ∈ S` both sets are either empty or infinite. -/
theorem bijOn_dissectionTree_leafSTrees (S : Set ℕ) (hm : 2 ≤ m) :
    Set.BijOn
      (fun p : Finset (Fin (m + 1) × Fin (m + 1)) × (Fin (m + 1) × Fin (m + 1) →₀ ℕ) ↦
        dissectionTree p.1 p.2 (0, Fin.last m))
      {p | IsSDissection S (m + 1) p.1 p.2} (leafSTrees S m) := by
  have h r := bijOn_dissectionTree S hm r
  refine ⟨fun p hp ↦ ?_, fun p hp q hq hpq ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨hS, -, hl⟩ := mem_sTrees_iff.1 ((h _).mapsTo ⟨hp, rfl⟩)
    exact mem_leafSTrees.2 ⟨hS, hl⟩
  · -- the trees of `p` and `q` have `m` vertices more than the regions of `p` and `q`
    have hr : regionCount q.1 q.2 = regionCount p.1 p.2 := by
      have hp' := (mem_sTrees_iff.1 ((h _).mapsTo ⟨hp, rfl⟩)).2.1
      have hq' := (mem_sTrees_iff.1 ((h _).mapsTo ⟨hq, rfl⟩)).2.1
      dsimp only at hpq
      rw [hpq, hq'] at hp'
      exact Nat.add_left_cancel hp'
    exact (h _).injOn ⟨hp, rfl⟩ ⟨hq, hr⟩ hpq
  · obtain ⟨hS, hl⟩ := mem_leafSTrees.1 ht
    have hr : t.size = m + (t.size - m) := by
      have := t.leafCount_le_size
      omega
    obtain ⟨p, ⟨hp, -⟩, hpt⟩ := (h _).surjOn (mem_sTrees_iff.2 ⟨hS, hr, hl⟩)
    exact ⟨p, hp, hpt⟩

/-- For `m ≥ 2`, the convex `(m + 1)`-gon has as many `S`-dissections as there are plane `S`-trees
with `m` leaves. -/
theorem card_sDissections_eq_card_leafSTrees (S : Set ℕ) (hm : 2 ≤ m) :
    Nat.card {p : Finset (Fin (m + 1) × Fin (m + 1)) × (Fin (m + 1) × Fin (m + 1) →₀ ℕ) //
        IsSDissection S (m + 1) p.1 p.2} = Nat.card (leafSTrees S m) :=
  Nat.card_congr (bijOn_dissectionTree_leafSTrees S hm).equiv

end Polygon

namespace PlaneTree

variable {m : ℕ}

/-- **Small Schröder numbers count plane trees by leaves** (Flajolet–Sedgewick, Example I.15). For
`m ≠ 0`, the plane trees with `m` leaves in which every internal vertex has at least two children
number `Nat.smallSchroder m`: there are `1, 1, 3, 11, 45, …` for `m = 1, 2, 3, 4, 5, …`. Every plane
tree has a leaf, so for `m = 0` there are none, while `Nat.smallSchroder 0 = 1`. -/
theorem card_leafSTrees_Ici_two (hm : m ≠ 0) :
    Nat.card (leafSTrees (Set.Ici 2) m) = Nat.smallSchroder m := by
  have h1 : 1 ∉ Set.Ici 2 := by simp
  rcases m with _ | _ | n
  · exact absurd rfl hm
  · rw [leafSTrees_one h1, Nat.card_unique, Nat.smallSchroder_one]
  · -- a dissection of the `(n + 3)`-gon is a `{2, 3, …}`-dissection without two-sided regions
    have hN : 3 ≤ n + 3 := by omega
    rw [← Polygon.card_sDissections_eq_card_leafSTrees _ (by omega), ← card_dissections (n + 1)]
    exact Nat.card_congr
      { toFun p := ⟨p.val.1, ((Polygon.isSDissection_Ici_two_iff hN).1 p.property).1⟩
        invFun D := ⟨(D.val, 0), (Polygon.isSDissection_Ici_two_iff hN).2 ⟨D.property, rfl⟩⟩
        left_inv p := Subtype.ext <| Prod.ext rfl
          ((Polygon.isSDissection_Ici_two_iff hN).1 p.property).2.symm
        right_inv _ := rfl }

/-- **The leaf series of plane `{2, 3, …}`-trees.** For `m ≠ 0`, the coefficient of `tᵐ` in the
series `v = t + ∑_{k ≥ 2} vᵏ` counting the plane trees without vertices with one child by leaves is
the small Schröder number `Nat.smallSchroder m`. Its constant coefficient is `0`. -/
theorem coeff_sTreeLeafSeries_Ici_two (R : Type*) [Semiring R] (hm : m ≠ 0) :
    PowerSeries.coeff m (sTreeLeafSeries R (Set.Ici 2)) = Nat.smallSchroder m := by
  rw [coeff_sTreeLeafSeries, card_leafSTrees_Ici_two hm]

end PlaneTree

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.PlanePartition.Order
public import TauCeti.Order.UpperLower.Finite
import TauCeti.Data.Finset.Range

/-!
# Solid diagrams of plane partitions

Stacking `π (i, j)` unit cubes over every cell `(i, j)` turns a plane partition `π` into its solid
diagram, the finite set of the triples `(i, j, k)` with `k < π (i, j)`. This file shows that solid
diagrams identify the lattice of plane partitions with the lattice of finite lower sets of
`ℕ × ℕ × ℕ`, `TauCeti.finiteLowerSets (ℕ × ℕ × ℕ)`: the entrywise order becomes the inclusion, and
the entrywise maximum and minimum become the union and the intersection. For Young diagrams and
the finite lower sets of `ℕ × ℕ` this is `YoungDiagram.orderIsoFiniteLowerSets`.

## Main definitions

* `TauCeti.PlanePartition.solid`: the solid diagram of a plane partition.
* `TauCeti.PlanePartition.ofSolid`: the plane partition with a given solid diagram.
* `TauCeti.PlanePartition.orderIsoFiniteLowerSets`: the order isomorphism from the plane
  partitions onto the finite lower sets of `ℕ × ℕ × ℕ`.

## Main results

* `TauCeti.PlanePartition.card_solid`: the solid diagram has as many cubes as the size.
* `TauCeti.PlanePartition.range_solid`: the solid diagrams are the finite lower sets.
* `TauCeti.PlanePartition.solid_sup`, `TauCeti.PlanePartition.solid_inf`: the lattice operations
  are the union and the intersection of solid diagrams.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Section 7.21, pp. 371-372.
* D. M. Bressoud, *Proofs and Confirmations*, Chapter 3.
* G. E. Andrews, *The Theory of Partitions*, Section 11.2.
* C. Defant (AxiomProver), the repository `AxiomMath/EnumerativeCombinatorics`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0. The solid diagram is its
  `PlanePartition.diagram`, in `EnumerativeCombinatorics/Definitions.lean`, given here as a
  `Finset` instead of a `Set`.
-/

public section

open Finset

namespace TauCeti

namespace PlanePartition

variable {π ρ : PlanePartition}

/-! ### The solid diagram -/

/-- The **solid diagram** of a plane partition: the unit cubes `(i, j, k)` with `k < π (i, j)`,
stacked over the cells `(i, j)`. -/
def solid (π : PlanePartition) : Finset (ℕ × ℕ × ℕ) :=
  (π.shape.cells.sigma fun c => range (π c)).map
    ((Equiv.sigmaEquivProd _ _).trans (Equiv.prodAssoc _ _ _)).toEmbedding

@[simp]
theorem mem_solid {i j k : ℕ} : (i, j, k) ∈ π.solid ↔ k < π (i, j) := by
  simpa [solid] using Nat.ne_zero_of_lt

/-- The solid diagram has as many cubes as the size of the plane partition. -/
@[simp]
theorem card_solid (π : PlanePartition) : #π.solid = π.size := by
  simp [solid, size_eq_sum_shape]

/-- A solid diagram is a lower set. -/
theorem isLowerSet_solid (π : PlanePartition) : IsLowerSet (π.solid : Set (ℕ × ℕ × ℕ)) := by
  rintro ⟨i, j, k⟩ ⟨i', j', k'⟩ ⟨hi, hj, hk⟩ h
  exact mem_solid.2 <| hk.trans_lt <| (mem_solid.1 h).trans_le (π.antitone ⟨hi, hj⟩)

/-- One solid diagram is contained in another if and only if the plane partitions are so ordered
entry by entry. -/
@[simp]
theorem solid_subset_solid : π.solid ⊆ ρ.solid ↔ π ≤ ρ := by
  simp only [subset_iff, Prod.forall, mem_solid, le_def]
  exact forall₂_congr fun _ _ => forall_lt_iff_le

/-- A plane partition is determined by its solid diagram. -/
theorem solid_injective : Function.Injective solid := fun _ _ h =>
  le_antisymm (solid_subset_solid.1 h.le) (solid_subset_solid.1 h.ge)

@[simp]
theorem solid_inj : π.solid = ρ.solid ↔ π = ρ := solid_injective.eq_iff

@[simp]
theorem solid_eq_empty : π.solid = ∅ ↔ π = 0 := by
  rw [← card_eq_zero, card_solid, size_eq_zero]

@[simp]
theorem solid_zero : (0 : PlanePartition).solid = ∅ := solid_eq_empty.2 rfl

@[simp]
theorem solid_sup (π ρ : PlanePartition) : (π ⊔ ρ).solid = π.solid ∪ ρ.solid := by
  ext ⟨i, j, k⟩
  simp

@[simp]
theorem solid_inf (π ρ : PlanePartition) : (π ⊓ ρ).solid = π.solid ∩ ρ.solid := by
  ext ⟨i, j, k⟩
  simp

/-! ### Plane partitions from finite lower sets -/

private theorem injective_mk_mk (i j : ℕ) : Function.Injective fun k : ℕ => (i, j, k) :=
  (Prod.mk_right_injective i).comp (Prod.mk_right_injective j)

/-- The plane partition whose solid diagram is a given finite lower set `s` of `ℕ × ℕ × ℕ`: its
entry at `(i, j)` is the number of elements of `s` over the cell `(i, j)`. -/
noncomputable def ofSolid (s : Finset (ℕ × ℕ × ℕ)) (hs : IsLowerSet (s : Set (ℕ × ℕ × ℕ))) :
    PlanePartition where
  entries := Finsupp.onFinset (s.image fun x => (x.1, x.2.1))
    (fun c => #(s.preimage (fun k => (c.1, c.2, k)) (injective_mk_mk c.1 c.2).injOn))
    fun c hc => by
      obtain ⟨k, hk⟩ := card_ne_zero.1 hc
      exact mem_image.2 ⟨_, mem_preimage.1 hk, rfl⟩
  antitone_entries c d h := by
    simp only [Finsupp.onFinset_apply]
    refine card_le_card fun k hk => ?_
    rw [mem_preimage] at hk ⊢
    exact hs (Prod.mk_le_mk.2 ⟨h.1, Prod.mk_le_mk.2 ⟨h.2, le_rfl⟩⟩) hk

private theorem ofSolid_apply_eq_card_preimage {s : Finset (ℕ × ℕ × ℕ)}
    (hs : IsLowerSet (s : Set (ℕ × ℕ × ℕ))) (i j : ℕ) :
    ofSolid s hs (i, j) = #(s.preimage (fun k => (i, j, k)) (injective_mk_mk i j).injOn) :=
  (congrFun (coe_mk _ _) (i, j)).trans Finsupp.onFinset_apply

/-- The entry at `(i, j)` of the plane partition with solid diagram `s` is the number of elements
of `s` over the cell `(i, j)`. -/
theorem ofSolid_apply {s : Finset (ℕ × ℕ × ℕ)} (hs : IsLowerSet (s : Set (ℕ × ℕ × ℕ))) (i j : ℕ) :
    ofSolid s hs (i, j) = #{x ∈ s | x.1 = i ∧ x.2.1 = j} := by
  classical
  rw [ofSolid_apply_eq_card_preimage, card_preimage]
  exact congrArg card <| filter_congr fun x _ => by aesop

/-- The entry at `(i, j)` of the plane partition with solid diagram `s` exceeds `k` exactly when
the cube `(i, j, k)` belongs to `s`. -/
@[simp]
theorem lt_ofSolid_apply_iff {s : Finset (ℕ × ℕ × ℕ)} (hs : IsLowerSet (s : Set (ℕ × ℕ × ℕ)))
    {i j k : ℕ} : k < ofSolid s hs (i, j) ↔ (i, j, k) ∈ s := by
  rw [ofSolid_apply_eq_card_preimage, ← mem_iff_lt_card_of_isLowerSet, mem_preimage]
  rw [coe_preimage]
  exact hs.preimage fun _ _ h => ⟨le_rfl, le_rfl, h⟩

@[simp]
theorem solid_ofSolid {s : Finset (ℕ × ℕ × ℕ)} (hs : IsLowerSet (s : Set (ℕ × ℕ × ℕ))) :
    (ofSolid s hs).solid = s := by
  ext ⟨i, j, k⟩
  simp

@[simp]
theorem size_ofSolid {s : Finset (ℕ × ℕ × ℕ)} (hs : IsLowerSet (s : Set (ℕ × ℕ × ℕ))) :
    (ofSolid s hs).size = #s := by
  rw [← card_solid, solid_ofSolid]

@[simp]
theorem ofSolid_inj {s t : Finset (ℕ × ℕ × ℕ)} (hs : IsLowerSet (s : Set (ℕ × ℕ × ℕ)))
    (ht : IsLowerSet (t : Set (ℕ × ℕ × ℕ))) : ofSolid s hs = ofSolid t ht ↔ s = t := by
  rw [← solid_inj, solid_ofSolid, solid_ofSolid]

@[simp]
theorem ofSolid_solid (π : PlanePartition) : ofSolid π.solid π.isLowerSet_solid = π :=
  solid_injective (solid_ofSolid _)

/-- The solid diagrams are exactly the finite lower sets of `ℕ × ℕ × ℕ`. -/
theorem range_solid :
    Set.range solid = {s : Finset (ℕ × ℕ × ℕ) | IsLowerSet (s : Set (ℕ × ℕ × ℕ))} :=
  Set.ext fun _ => ⟨by rintro ⟨π, rfl⟩; exact π.isLowerSet_solid, fun h => ⟨_, solid_ofSolid h⟩⟩

/-- **Plane partitions are the finite lower sets of `ℕ × ℕ × ℕ`**: the solid diagram is an order
isomorphism from the plane partitions, ordered entry by entry, onto the finite lower sets, ordered
by inclusion. -/
noncomputable def orderIsoFiniteLowerSets : PlanePartition ≃o finiteLowerSets (ℕ × ℕ × ℕ) where
  toFun π := ⟨⟨π.solid, π.isLowerSet_solid⟩, mem_finiteLowerSets.2 π.solid.finite_toSet⟩
  invFun s := ofSolid (finiteLowerSets.finite_coe s).toFinset (by simp)
  left_inv π := solid_injective (by ext; simp)
  right_inv s := by ext; simp
  map_rel_iff' := coe_subset.trans solid_subset_solid

/-- The finite lower set of a plane partition is its solid diagram. -/
@[simp]
theorem coe_orderIsoFiniteLowerSets_apply (π : PlanePartition) :
    ((orderIsoFiniteLowerSets π : LowerSet (ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ)) = π.solid :=
  (rfl)

/-- A cube belongs to the finite lower set of a plane partition exactly when it belongs to the
solid diagram. -/
@[simp]
theorem mem_orderIsoFiniteLowerSets_apply {x : ℕ × ℕ × ℕ} :
    x ∈ (orderIsoFiniteLowerSets π : LowerSet (ℕ × ℕ × ℕ)) ↔ x ∈ π.solid :=
  (Iff.rfl)

/-- The solid diagram of the plane partition of a finite lower set consists of the elements of that
set. -/
@[simp]
theorem coe_solid_orderIsoFiniteLowerSets_symm_apply (s : finiteLowerSets (ℕ × ℕ × ℕ)) :
    ((orderIsoFiniteLowerSets.symm s).solid : Set (ℕ × ℕ × ℕ)) = (s : LowerSet (ℕ × ℕ × ℕ)) := by
  rw [← coe_orderIsoFiniteLowerSets_apply, OrderIso.apply_symm_apply]

end PlanePartition

end TauCeti

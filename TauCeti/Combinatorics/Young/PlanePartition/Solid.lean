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
# Solid diagrams and row conjugation of plane partitions

A plane partition `π` is a stack of unit cubes, `π (i, j)` cubes high over the cell `(i, j)`. The
cubes are the points `(i, j, k)` of `ℕ × ℕ × ℕ` with `k < π (i, j)`. They form the solid diagram of
`π`, a finite lower set for the componentwise order with as many points as the size of `π`, and
every finite lower set of `ℕ × ℕ × ℕ` is the solid diagram of exactly one plane partition. The
entrywise order becomes the inclusion of solid diagrams, and the entrywise maximum and minimum
become the union and the intersection, so the lattice of plane partitions is the lattice
`TauCeti.finiteLowerSets (ℕ × ℕ × ℕ)`. For Young diagrams and the finite lower sets of `ℕ × ℕ` this
is `YoungDiagram.orderIsoFiniteLowerSets`.

In the solid diagram the entries, the rows and the columns of a plane partition play the same role:
exchanging two of the three coordinates takes one plane partition to another of the same size. The
exchange of the first two coordinates is the transposition of `TauCeti.PlanePartition.transpose`.
The exchange of the last two is row conjugation, which replaces every row, a partition, by its
conjugate partition, and exchanges the number of columns with the largest part.

## Main definitions

* `TauCeti.PlanePartition.solid`: the solid diagram of a plane partition.
* `TauCeti.PlanePartition.ofSolid`: the plane partition with a given finite lower set as its solid
  diagram.
* `TauCeti.PlanePartition.solidEquiv`: plane partitions are the finite lower sets of `ℕ × ℕ × ℕ`.
* `TauCeti.PlanePartition.orderIsoFiniteLowerSets`: the order isomorphism from the plane
  partitions onto the lattice of finite lower sets of `ℕ × ℕ × ℕ`.
* `TauCeti.PlanePartition.rowConj`: row conjugation.

## Main results

* `TauCeti.PlanePartition.card_solid`: the solid diagram has as many points as the size.
* `TauCeti.PlanePartition.range_solid`: the solid diagrams are the finite lower sets.
* `TauCeti.PlanePartition.solid_sup`, `TauCeti.PlanePartition.solid_inf`: the lattice operations
  are the union and the intersection of solid diagrams.
* `TauCeti.PlanePartition.lt_rowConj_apply`: the entry of `π.rowConj` at `(i, k)` exceeds `j` if
  and only if the entry of `π` at `(i, j)` exceeds `k`.
* `TauCeti.PlanePartition.rowConj_apply`: the entry of `π.rowConj` at `(i, k)` is the number of
  entries of row `i` of `π` that exceed `k`.
* `TauCeti.PlanePartition.size_rowConj`: row conjugation preserves the size.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Section 7.21.
* G. E. Andrews, *The Theory of Partitions*, Section 11.2.
* C. Defant (AxiomProver), the repository `AxiomMath/EnumerativeCombinatorics`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0. The solid diagram corresponds to its
  `PlanePartition.diagram`, in `EnumerativeCombinatorics/Definitions.lean`.
-/

public section

open Finset

namespace TauCeti

namespace PlanePartition

variable {π ρ : PlanePartition}

/-! ### The solid diagram -/

/-- The **solid diagram** of a plane partition: the points `(i, j, k)` with `k < π (i, j)`, the
unit cubes of the stack that is `π (i, j)` cubes high over each cell `(i, j)`. -/
def solid (π : PlanePartition) : Finset (ℕ × ℕ × ℕ) :=
  (π.shape.cells.sigma fun c => range (π c)).map
    ((Equiv.sigmaEquivProd (ℕ × ℕ) ℕ).trans (Equiv.prodAssoc ℕ ℕ ℕ)).toEmbedding

/-- The point `(i, j, k)` lies in the solid diagram if and only if `k < π (i, j)`. -/
@[simp]
theorem mem_solid {i j k : ℕ} : (i, j, k) ∈ π.solid ↔ k < π (i, j) := by
  simp only [solid, mem_map_equiv, mem_sigma, YoungDiagram.mem_cells, mem_shape, mem_range]
  exact and_iff_right_of_imp Nat.ne_zero_of_lt

/-- The solid diagram of a plane partition has as many points as the size. -/
@[simp]
theorem card_solid (π : PlanePartition) : #π.solid = π.size := by
  simp [solid, size_eq_sum_shape]

/-- The solid diagram of a plane partition is a lower set. -/
theorem isLowerSet_solid (π : PlanePartition) : IsLowerSet (π.solid : Set (ℕ × ℕ × ℕ)) := by
  rintro ⟨i, j, k⟩ ⟨i', j', k'⟩ ⟨hi, hj, hk⟩ h
  simp only [mem_coe, mem_solid] at h ⊢
  exact hk.trans_lt (h.trans_le (π.antitone ⟨hi, hj⟩))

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

/-- The plane partition whose solid diagram is a given finite lower set `s` of `ℕ × ℕ × ℕ`: its
entry at `(i, j)` is the number of points of `s` over `(i, j)`. -/
noncomputable def ofSolid (s : Finset (ℕ × ℕ × ℕ)) (hs : IsLowerSet (s : Set (ℕ × ℕ × ℕ))) :
    PlanePartition where
  entries := Finsupp.onFinset (s.image fun x => (x.1, x.2.1))
    (fun c => #{k ∈ s.image fun x => x.2.2 | (c.1, c.2, k) ∈ s}) fun c hc => by
      obtain ⟨k, hk⟩ := card_ne_zero.1 hc
      exact mem_image.2 ⟨_, (mem_filter.1 hk).2, rfl⟩
  antitone_entries c d h := card_le_card <| monotone_filter_right _ fun _ _ hk =>
    hs (Prod.mk_le_mk.2 ⟨h.1, Prod.mk_le_mk.2 ⟨h.2, le_rfl⟩⟩) hk

/-- The entry of `ofSolid s hs` at `(i, j)` exceeds `k` if and only if `(i, j, k)` lies in `s`. -/
@[simp]
theorem lt_ofSolid_apply {s : Finset (ℕ × ℕ × ℕ)} {hs : IsLowerSet (s : Set (ℕ × ℕ × ℕ))}
    {i j k : ℕ} : k < ofSolid s hs (i, j) ↔ (i, j, k) ∈ s := by
  have hlower : IsLowerSet
      (({k ∈ s.image fun x => x.2.2 | (i, j, k) ∈ s} : Finset ℕ) : Set ℕ) := fun k l hlk hk => by
    have hl : (i, j, l) ∈ s :=
      hs (Prod.mk_le_mk.2 ⟨le_rfl, Prod.mk_le_mk.2 ⟨le_rfl, hlk⟩⟩) (mem_filter.1 hk).2
    exact mem_filter.2 ⟨mem_image.2 ⟨_, hl, rfl⟩, hl⟩
  refine (mem_iff_lt_card_of_isLowerSet hlower).symm.trans ?_
  exact mem_filter.trans (and_iff_right_of_imp fun h => mem_image.2 ⟨_, h, rfl⟩)

/-- The entry of `ofSolid s hs` at `(i, j)` is the number of points of `s` over `(i, j)`. -/
theorem ofSolid_apply {s : Finset (ℕ × ℕ × ℕ)} (hs : IsLowerSet (s : Set (ℕ × ℕ × ℕ))) (i j : ℕ) :
    ofSolid s hs (i, j) = #{x ∈ s | x.1 = i ∧ x.2.1 = j} := by
  have h : {x ∈ s | x.1 = i ∧ x.2.1 = j} = {i} ×ˢ {j} ×ˢ range (ofSolid s hs (i, j)) := by
    ext ⟨i', j', k⟩
    simp only [mem_filter, mem_product, mem_singleton, mem_range, lt_ofSolid_apply]
    grind
  simp [h]

/-- The solid diagram of `ofSolid s hs` is `s`. -/
@[simp]
theorem solid_ofSolid (s : Finset (ℕ × ℕ × ℕ)) (hs : IsLowerSet (s : Set (ℕ × ℕ × ℕ))) :
    (ofSolid s hs).solid = s := by
  ext ⟨i, j, k⟩
  simp

@[simp]
theorem ofSolid_solid (π : PlanePartition) : ofSolid π.solid π.isLowerSet_solid = π :=
  solid_injective (solid_ofSolid _ _)

@[simp]
theorem size_ofSolid (s : Finset (ℕ × ℕ × ℕ)) (hs : IsLowerSet (s : Set (ℕ × ℕ × ℕ))) :
    (ofSolid s hs).size = #s := by
  rw [← card_solid, solid_ofSolid]

@[simp]
theorem ofSolid_inj {s t : Finset (ℕ × ℕ × ℕ)} (hs : IsLowerSet (s : Set (ℕ × ℕ × ℕ)))
    (ht : IsLowerSet (t : Set (ℕ × ℕ × ℕ))) : ofSolid s hs = ofSolid t ht ↔ s = t := by
  rw [← solid_inj, solid_ofSolid, solid_ofSolid]

/-- The solid diagrams are exactly the finite lower sets of `ℕ × ℕ × ℕ`. -/
theorem range_solid :
    Set.range solid = {s : Finset (ℕ × ℕ × ℕ) | IsLowerSet (s : Set (ℕ × ℕ × ℕ))} :=
  Set.ext fun _ => ⟨by rintro ⟨π, rfl⟩; exact π.isLowerSet_solid, fun h => ⟨_, solid_ofSolid _ h⟩⟩

/-- **Plane partitions are the finite lower sets of `ℕ × ℕ × ℕ`**, through their solid diagrams. -/
noncomputable def solidEquiv :
    PlanePartition ≃ {s : Finset (ℕ × ℕ × ℕ) // IsLowerSet (s : Set (ℕ × ℕ × ℕ))} where
  toFun π := ⟨π.solid, π.isLowerSet_solid⟩
  invFun s := ofSolid s.val s.property
  left_inv := ofSolid_solid
  right_inv _ := Subtype.ext (solid_ofSolid _ _)

@[simp]
theorem val_solidEquiv_apply (π : PlanePartition) : (solidEquiv π).val = π.solid := (rfl)

@[simp]
theorem solidEquiv_symm_apply
    (s : {s : Finset (ℕ × ℕ × ℕ) // IsLowerSet (s : Set (ℕ × ℕ × ℕ))}) :
    solidEquiv.symm s = ofSolid s.val s.property := (rfl)

/-- The lattice form of `TauCeti.PlanePartition.solidEquiv`: the solid diagram is an order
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

/-- Transposition exchanges the first two coordinates of the solid diagram. -/
theorem solid_transpose (π : PlanePartition) : π.transpose.solid = π.solid.map
    ((Equiv.prodAssoc ℕ ℕ ℕ).symm.trans <| ((Equiv.prodComm ℕ ℕ).prodCongr (Equiv.refl ℕ)).trans
      (Equiv.prodAssoc ℕ ℕ ℕ)).toEmbedding := by
  ext ⟨i, j, k⟩
  simp

/-! ### Row conjugation -/

/-- **Row conjugation**: every row of a plane partition, a partition, is replaced by its conjugate
partition. In the solid diagram this exchanges the last two coordinates. -/
noncomputable def rowConj (π : PlanePartition) : PlanePartition :=
  ofSolid (π.solid.map ((Equiv.refl ℕ).prodCongr (Equiv.prodComm ℕ ℕ)).toEmbedding) <| by
    rintro ⟨i, k, j⟩ ⟨i', k', j'⟩ h hx
    simp only [mem_coe, mem_map_equiv] at hx ⊢
    exact π.isLowerSet_solid (Prod.mk_le_mk.2 ⟨h.1, Prod.mk_le_mk.2 ⟨h.2.2, h.2.1⟩⟩) hx

/-- Row conjugation exchanges the last two coordinates of the solid diagram. -/
theorem solid_rowConj (π : PlanePartition) : π.rowConj.solid =
    π.solid.map ((Equiv.refl ℕ).prodCongr (Equiv.prodComm ℕ ℕ)).toEmbedding :=
  solid_ofSolid _ _

/-- The entry of `π.rowConj` at `(i, k)` exceeds `j` if and only if the entry of `π` at `(i, j)`
exceeds `k`. -/
@[simp]
theorem lt_rowConj_apply {i j k : ℕ} : j < π.rowConj (i, k) ↔ k < π (i, j) := by
  simp [← mem_solid, solid_rowConj, mem_map_equiv]

/-- The entry of `π.rowConj` at `(i, k)` is the number of entries of row `i` of `π` that exceed
`k`, so row `i` of `π.rowConj` is the conjugate partition of row `i` of `π`. -/
theorem rowConj_apply (π : PlanePartition) (i k : ℕ) :
    π.rowConj (i, k) = #{j ∈ range π.numCols | k < π (i, j)} := by
  rw [← card_range (π.rowConj (i, k))]
  congr 1
  ext j
  simp only [mem_range, lt_rowConj_apply, mem_filter]
  refine (and_iff_right_of_imp fun h => ?_).symm
  exact lt_numCols_iff.2 (Nat.ne_zero_of_lt (h.trans_le (π.antitone ⟨i.zero_le, le_rfl⟩)))

/-- Row conjugation is an involution. -/
@[simp]
theorem rowConj_rowConj (π : PlanePartition) : π.rowConj.rowConj = π :=
  ext fun _ _ => eq_of_forall_lt_iff fun _ => by simp

@[simp]
theorem rowConj_inj : π.rowConj = ρ.rowConj ↔ π = ρ :=
  (Function.Involutive.injective rowConj_rowConj).eq_iff

/-- Row conjugation preserves the size. -/
@[simp]
theorem size_rowConj (π : PlanePartition) : π.rowConj.size = π.size := by
  rw [← card_solid, solid_rowConj, card_map, card_solid]

@[simp]
theorem rowConj_zero : (0 : PlanePartition).rowConj = 0 := by
  rw [← size_eq_zero, size_rowConj, size_zero]

/-- Row conjugation preserves the number of rows. -/
@[simp]
theorem numRows_rowConj (π : PlanePartition) : π.rowConj.numRows = π.numRows :=
  eq_of_forall_lt_iff fun i => by
    rw [lt_numRows_iff, lt_numRows_iff, ← Nat.pos_iff_ne_zero, ← Nat.pos_iff_ne_zero,
      lt_rowConj_apply]

/-- The number of columns of the row conjugate is the largest part. -/
@[simp]
theorem numCols_rowConj (π : PlanePartition) : π.rowConj.numCols = π.maxPart :=
  eq_of_forall_lt_iff fun k => by
    rw [lt_numCols_iff, ← Nat.pos_iff_ne_zero, lt_rowConj_apply, apply_zero_zero]

/-- The largest part of the row conjugate is the number of columns. -/
@[simp]
theorem maxPart_rowConj (π : PlanePartition) : π.rowConj.maxPart = π.numCols := by
  rw [← numCols_rowConj, rowConj_rowConj]

end PlanePartition

end TauCeti

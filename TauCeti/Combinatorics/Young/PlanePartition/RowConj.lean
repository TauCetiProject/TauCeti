/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Action
public import TauCeti.Combinatorics.Young.PlanePartition.Solid
import Mathlib.Order.Fin.Tuple
import TauCeti.Order.Pi

/-!
# Coordinate permutations and row conjugation of plane partitions

A permutation of the three coordinates of `ℕ × ℕ × ℕ` sends finite lower sets to finite lower
sets, so the group `Equiv.Perm (Fin 3)` acts on the solid diagrams of plane partitions, and hence
on plane partitions. The action preserves the size and the entrywise order. The transposition of
the first two coordinates acts as `TauCeti.PlanePartition.transpose`. The transposition of the
last two acts as row conjugation, which replaces every row of the plane partition, a partition
written in decreasing order, by its conjugate partition.

## Main definitions

* The instance `MulAction (Equiv.Perm (Fin 3)) TauCeti.PlanePartition`: the action by permutations
  of the coordinates of the solid diagram.
* `TauCeti.PlanePartition.rowConj`: row conjugation.

## Main results

* `TauCeti.PlanePartition.mem_solid_smul`: the solid diagram of `σ • π`.
* `TauCeti.PlanePartition.size_smul`, `TauCeti.PlanePartition.smul_le_smul_iff`: the action
  preserves the size and the entrywise order.
* `TauCeti.PlanePartition.swap_zero_one_smul`: the transpose as a coordinate permutation.
* `TauCeti.PlanePartition.rowConj_apply`: the entry of `rowConj π` at `(i, k)` is the number of
  entries of row `i` of `π` greater than `k`.
* `TauCeti.PlanePartition.rowConj_rowConj`: row conjugation is an involution.
* `TauCeti.PlanePartition.numCols_rowConj`, `TauCeti.PlanePartition.maxPart_rowConj`: row
  conjugation exchanges the number of columns with the largest part.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Section 7.21, pp. 371-372.
* D. M. Bressoud, *Proofs and Confirmations*, Chapter 3.
-/

public section

open Finset Equiv

namespace TauCeti

namespace PlanePartition

variable {π ρ : PlanePartition} {i j k : ℕ}

/-! ### Permutations of the three coordinates -/

/-- Functions on `Fin 3` as triples of natural numbers. -/
private def tripleIso : (Fin 3 → ℕ) ≃o ℕ × ℕ × ℕ :=
  (Fin.consOrderIso fun _ => ℕ).symm.trans <|
    (OrderIso.refl ℕ).prodCongr (OrderIso.finTwoArrowIso ℕ)

private theorem tripleIso_apply (x : Fin 3 → ℕ) : tripleIso x = (x 0, x 1, x 2) := rfl

/-- The permutation of `ℕ × ℕ × ℕ` moving coordinate `t` to coordinate `σ t`. -/
private def permCoords (σ : Perm (Fin 3)) : ℕ × ℕ × ℕ ≃o ℕ × ℕ × ℕ :=
  tripleIso.symm.trans <| (OrderIso.piCongrLeft' (fun _ => ℕ) σ).trans tripleIso

private theorem permCoords_symm_apply (σ : Perm (Fin 3)) (x : Fin 3 → ℕ) :
    (permCoords σ).symm (x 0, x 1, x 2) = (x (σ 0), x (σ 1), x (σ 2)) := by
  rw [OrderIso.symm_apply_eq, ← tripleIso_apply, ← tripleIso_apply (fun t => x (σ t))]
  suffices x = OrderIso.piCongrLeft' (fun _ => ℕ) σ fun t => x (σ t) by
    simpa [permCoords] using this
  ext t
  simp

/-- A permutation `σ` of `Fin 3` acts on plane partitions through their solid diagrams, by sending
the cube `x` to the cube whose coordinate `σ t` is the coordinate `t` of `x`. -/
@[no_expose]
noncomputable instance : SMul (Perm (Fin 3)) PlanePartition where
  smul σ π := ofSolid (π.solid.map (permCoords σ).toEquiv.toEmbedding) <| by
    simpa using π.isLowerSet_solid.image (permCoords σ)

private theorem solid_smul (σ : Perm (Fin 3)) (π : PlanePartition) :
    (σ • π).solid = π.solid.map (permCoords σ).toEquiv.toEmbedding :=
  solid_ofSolid _

/-- The cube with coordinates `x` belongs to the solid diagram of `σ • π` exactly when the cube
with coordinates `x ∘ σ` belongs to that of `π`. -/
theorem mem_solid_smul (σ : Perm (Fin 3)) (π : PlanePartition) (x : Fin 3 → ℕ) :
    (x 0, x 1, x 2) ∈ (σ • π).solid ↔ (x (σ 0), x (σ 1), x (σ 2)) ∈ π.solid := by
  rw [solid_smul, mem_map_equiv, ← permCoords_symm_apply, ← OrderIso.toEquiv_symm,
    OrderIso.coe_toEquiv]

/-- Permuting the coordinates preserves the size. -/
@[simp]
theorem size_smul (σ : Perm (Fin 3)) (π : PlanePartition) : (σ • π).size = π.size := by
  rw [← card_solid, solid_smul, card_map, card_solid]

/-- Two plane partitions are equal if their solid diagrams contain the same cubes, the cubes being
given as functions on `Fin 3`. -/
private theorem ext_solid (h : ∀ x : Fin 3 → ℕ, (x 0, x 1, x 2) ∈ π.solid ↔
    (x 0, x 1, x 2) ∈ ρ.solid) : π = ρ :=
  solid_injective <| Finset.ext fun a => h ![a.1, a.2.1, a.2.2]

/-- The group of permutations of the three coordinates acts on plane partitions. -/
noncomputable instance : MulAction (Perm (Fin 3)) PlanePartition where
  one_smul π := by
    refine ext_solid fun x => ?_
    rw [mem_solid_smul]
    simp only [Perm.one_apply]
  mul_smul σ τ π := by
    refine ext_solid fun x => ?_
    have h := mem_solid_smul τ π (x ∘ σ)
    simp only [Function.comp_apply] at h
    rw [mem_solid_smul, mem_solid_smul σ, h]
    simp only [Perm.mul_apply]

/-- Permuting the coordinates preserves the entrywise order. -/
instance : CovariantClass (Perm (Fin 3)) PlanePartition (· • ·) (· ≤ ·) where
  elim σ π ρ h := solid_subset_solid.1 <| by
    rw [solid_smul, solid_smul, map_subset_map, solid_subset_solid]
    exact h

/-- Two plane partitions are ordered entry by entry exactly when their images under a permutation of
the coordinates are. -/
@[simp]
theorem smul_le_smul_iff (σ : Perm (Fin 3)) : σ • π ≤ σ • ρ ↔ π ≤ ρ :=
  ⟨fun h => by simpa using smul_le_smul_left σ⁻¹ h, smul_le_smul_left σ⟩

@[simp]
theorem smul_sup (σ : Perm (Fin 3)) (π ρ : PlanePartition) : σ • (π ⊔ ρ) = σ • π ⊔ σ • ρ :=
  solid_injective <| by simp only [solid_smul, solid_sup, map_union]

@[simp]
theorem smul_inf (σ : Perm (Fin 3)) (π ρ : PlanePartition) : σ • (π ⊓ ρ) = σ • π ⊓ σ • ρ :=
  solid_injective <| by simp only [solid_smul, solid_inf, map_inter]

noncomputable instance : SMulZeroClass (Perm (Fin 3)) PlanePartition where
  smul_zero σ := by rw [← size_eq_zero, size_smul, size_zero]

/-- Exchanging the first two coordinates of the solid diagram is transposition. -/
@[simp]
theorem swap_zero_one_smul (π : PlanePartition) :
    swap (0 : Fin 3) 1 • π = π.transpose :=
  ext_solid fun x => by
    rw [mem_solid_smul]
    simp [swap_apply_of_ne_of_ne]

/-! ### Row conjugation -/

/-- **Row conjugation** of a plane partition exchanges the last two coordinates of the solid
diagram. It replaces every row, a partition, by its conjugate: see
`TauCeti.PlanePartition.rowConj_apply`. -/
noncomputable def rowConj (π : PlanePartition) : PlanePartition := swap (1 : Fin 3) 2 • π

/-- Exchanging the last two coordinates of the solid diagram is row conjugation. -/
@[simp]
theorem swap_one_two_smul (π : PlanePartition) : swap (1 : Fin 3) 2 • π = π.rowConj := (rfl)

/-- The entry at `(i, k)` of the row conjugate of `π` exceeds `j` exactly when the entry of `π` at
`(i, j)` exceeds `k`. -/
@[simp]
theorem lt_rowConj_apply_iff : j < π.rowConj (i, k) ↔ k < π (i, j) := by
  rw [← swap_one_two_smul, ← mem_solid, ← mem_solid]
  simpa [swap_apply_of_ne_of_ne] using mem_solid_smul (swap 1 2) π ![i, k, j]

/-- The entry at `(i, k)` of the row conjugate of `π` is the number of entries greater than `k` in
row `i` of `π`. -/
theorem rowConj_apply (π : PlanePartition) (i k : ℕ) :
    π.rowConj (i, k) = #{j ∈ range π.numCols | k < π (i, j)} := by
  have h : {j ∈ range π.numCols | k < π (i, j)} = range (π.rowConj (i, k)) := by
    ext j
    simp only [mem_filter, mem_range, lt_rowConj_apply_iff, and_iff_right_iff_imp, lt_numCols_iff]
    exact fun hk =>
      Nat.ne_zero_of_lt (hk.trans_le (π.antitone (Prod.mk_le_mk.2 ⟨i.zero_le, le_rfl⟩)))
  rw [h, card_range]

/-- Row conjugation is an involution. -/
@[simp]
theorem rowConj_rowConj (π : PlanePartition) : π.rowConj.rowConj = π := by
  simp only [rowConj, smul_smul, swap_mul_self, one_smul]

@[simp]
theorem rowConj_inj : π.rowConj = ρ.rowConj ↔ π = ρ :=
  (Function.Involutive.injective rowConj_rowConj).eq_iff

@[simp]
theorem rowConj_zero : (0 : PlanePartition).rowConj = 0 := smul_zero _

/-- Row conjugation preserves the entrywise order. -/
@[simp]
theorem rowConj_le_rowConj : π.rowConj ≤ ρ.rowConj ↔ π ≤ ρ := by
  simp only [← swap_one_two_smul, smul_le_smul_iff]

@[simp]
theorem rowConj_sup (π ρ : PlanePartition) : (π ⊔ ρ).rowConj = π.rowConj ⊔ ρ.rowConj :=
  smul_sup _ π ρ

@[simp]
theorem rowConj_inf (π ρ : PlanePartition) : (π ⊓ ρ).rowConj = π.rowConj ⊓ ρ.rowConj :=
  smul_inf _ π ρ

@[simp]
theorem size_rowConj (π : PlanePartition) : π.rowConj.size = π.size := size_smul _ π

@[simp]
theorem numRows_rowConj (π : PlanePartition) : π.rowConj.numRows = π.numRows :=
  eq_of_forall_lt_iff fun i => by simp [lt_numRows_iff, ← Nat.pos_iff_ne_zero]

/-- The number of columns of the row conjugate is the largest part. -/
@[simp]
theorem numCols_rowConj (π : PlanePartition) : π.rowConj.numCols = π.maxPart :=
  eq_of_forall_lt_iff fun k => by
    rw [lt_numCols_iff, ← Nat.pos_iff_ne_zero, lt_rowConj_apply_iff, apply_zero_zero]

/-- The largest part of the row conjugate is the number of columns. -/
@[simp]
theorem maxPart_rowConj (π : PlanePartition) : π.rowConj.maxPart = π.numCols := by
  rw [← numCols_rowConj, rowConj_rowConj]

end PlanePartition

end TauCeti

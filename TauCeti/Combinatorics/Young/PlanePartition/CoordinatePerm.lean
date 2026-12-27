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
# Coordinate permutations of plane partitions

A permutation of the three coordinates of `ℕ × ℕ × ℕ` sends finite lower sets to finite lower
sets, so the group `Equiv.Perm (Fin 3)` acts on the solid diagrams of plane partitions, and hence
on plane partitions. The action preserves the size and the entrywise order. The transposition of
the first two coordinates acts as `TauCeti.PlanePartition.transpose`. The transposition of the
last two acts as row conjugation, `TauCeti.PlanePartition.rowConj`, which therefore preserves the
entrywise order and the lattice operations.

## Main definitions

* The instance `MulAction (Equiv.Perm (Fin 3)) TauCeti.PlanePartition`: the action by permutations
  of the coordinates of the solid diagram.

## Main results

* `TauCeti.PlanePartition.mem_solid_smul`: the solid diagram of `σ • π`.
* `TauCeti.PlanePartition.size_smul`, `TauCeti.PlanePartition.smul_le_smul_iff`: the action
  preserves the size and the entrywise order.
* `TauCeti.PlanePartition.swap_zero_one_smul`, `TauCeti.PlanePartition.swap_one_two_smul`: the
  transpose and the row conjugate as coordinate permutations.
* `TauCeti.PlanePartition.rowConj_le_rowConj`: row conjugation preserves the entrywise order.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Section 7.21, pp. 371-372.
* D. M. Bressoud, *Proofs and Confirmations*, Chapter 3.
-/

public section

open Finset Equiv

namespace TauCeti

namespace PlanePartition

variable {π ρ : PlanePartition}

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
  solid_ofSolid _ _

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

/-- Exchanging the last two coordinates of the solid diagram is row conjugation. -/
@[simp]
theorem swap_one_two_smul (π : PlanePartition) :
    swap (1 : Fin 3) 2 • π = π.rowConj :=
  ext_solid fun x => by
    rw [mem_solid_smul]
    simp [swap_apply_of_ne_of_ne]

/-- Row conjugation preserves the entrywise order. -/
@[simp]
theorem rowConj_le_rowConj : π.rowConj ≤ ρ.rowConj ↔ π ≤ ρ := by
  simp only [← swap_one_two_smul, smul_le_smul_iff]

@[simp]
theorem rowConj_sup (π ρ : PlanePartition) : (π ⊔ ρ).rowConj = π.rowConj ⊔ ρ.rowConj := by
  simp only [← swap_one_two_smul, smul_sup]

@[simp]
theorem rowConj_inf (π ρ : PlanePartition) : (π ⊓ ρ).rowConj = π.rowConj ⊓ ρ.rowConj := by
  simp only [← swap_one_two_smul, smul_inf]

end PlanePartition

end TauCeti

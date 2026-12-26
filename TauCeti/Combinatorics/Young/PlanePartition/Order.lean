/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.PlanePartition.Basic

/-!
# The lattice of plane partitions

Plane partitions are ordered entry by entry. The entrywise maximum and minimum of two plane
partitions are again plane partitions, and with them the plane partitions form a distributive
lattice, whose least element is the empty plane partition. The size is strictly monotone and
transposition is an automorphism for this order.

## Main definitions

* The instances `DistribLattice TauCeti.PlanePartition` and `OrderBot TauCeti.PlanePartition`.

## Main results

* `TauCeti.PlanePartition.le_def`: the order is the entrywise one.
* `TauCeti.PlanePartition.size_strictMono`: the size is strictly monotone.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Section 7.21.
-/

public section

namespace TauCeti

namespace PlanePartition

variable {π ρ : PlanePartition}

instance : LE PlanePartition := ⟨fun π ρ => ⇑π ≤ ⇑ρ⟩

instance : LT PlanePartition := ⟨fun π ρ => ⇑π < ⇑ρ⟩

/-- The entrywise maximum of two plane partitions. -/
noncomputable instance : Max PlanePartition where
  max π ρ := ⟨π.entries ⊔ ρ.entries, fun _ _ h => sup_le_sup (π.antitone h) (ρ.antitone h)⟩

/-- The entrywise minimum of two plane partitions. -/
noncomputable instance : Min PlanePartition where
  min π ρ := ⟨π.entries ⊓ ρ.entries, fun _ _ h => inf_le_inf (π.antitone h) (ρ.antitone h)⟩

@[simp, norm_cast]
theorem coe_le_coe : ⇑π ≤ ⇑ρ ↔ π ≤ ρ := Iff.rfl

@[simp, norm_cast]
theorem coe_lt_coe : ⇑π < ⇑ρ ↔ π < ρ := Iff.rfl

@[simp, norm_cast]
theorem coe_sup (π ρ : PlanePartition) : ⇑(π ⊔ ρ) = ⇑π ⊔ ⇑ρ := (rfl)

@[simp, norm_cast]
theorem coe_inf (π ρ : PlanePartition) : ⇑(π ⊓ ρ) = ⇑π ⊓ ⇑ρ := (rfl)

/-- Plane partitions form a distributive lattice under the entrywise order. -/
noncomputable instance : DistribLattice PlanePartition :=
  DFunLike.coe_injective.distribLattice _ coe_le_coe coe_lt_coe coe_sup coe_inf

/-- The order on plane partitions is the entrywise one. -/
theorem le_def : π ≤ ρ ↔ ∀ i j, π (i, j) ≤ ρ (i, j) :=
  coe_le_coe.symm.trans Prod.forall

instance : IsBotZeroClass PlanePartition := ⟨fun _ => le_def.2 fun _ _ => Nat.zero_le _⟩

/-- The empty plane partition is the least one. -/
instance : OrderBot PlanePartition := IsBotZeroClass.toOrderBot _

/-- The size is strictly monotone for the entrywise order. -/
theorem size_strictMono : StrictMono size := fun _ _ h => by
  rw [size_def, size_def]
  exact Finsupp.degree_strictMono (Finsupp.coe_lt_coe.1 (coe_lt_coe.2 h))

/-- Transposition preserves the entrywise order. -/
@[simp]
theorem transpose_le_transpose : π.transpose ≤ ρ.transpose ↔ π ≤ ρ := by
  simp only [le_def, transpose_apply, Prod.swap_prod_mk]
  exact forall_comm

@[simp]
theorem transpose_sup (π ρ : PlanePartition) :
    (π ⊔ ρ).transpose = π.transpose ⊔ ρ.transpose := by
  ext
  simp

@[simp]
theorem transpose_inf (π ρ : PlanePartition) :
    (π ⊓ ρ).transpose = π.transpose ⊓ ρ.transpose := by
  ext
  simp

end PlanePartition

end TauCeti

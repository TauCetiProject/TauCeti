/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Partition.Finpartition
public import Mathlib.Order.Hom.Set

import TauCeti.Order.Hom.Set
import TauCeti.Order.Partition.Coarsen
import TauCeti.Order.Partition.Interval
import TauCeti.Order.Pi

/-!
# Intervals of partition lattices in terms of the lattices of partitions of `Fin n`

Let `Π_n` be the lattice of partitions of `Fin n`, ordered by refinement. The partitions coarser
than a partition `P` with `k` parts form a copy of `Π_k`, and the partitions finer than a partition
`P` of a finite set form a copy of the product of the `Π_{#B}`, one factor for each part `B` of `P`.
In these two statements the partition lattices are those of the standard finite sets, so that they
depend on the sizes alone. For partitions of a finite set, `Finpartition.iciOrderIso` and
`Finpartition.iicOrderIso` give explicit isomorphisms onto the partition lattices of the set of
parts and of the parts. The statement on coarser partitions here holds in every modular lattice.

If the elements above `ρ` in a preorder form a partition lattice, and `ρ ≤ π`, then the elements
between `ρ` and `π`, and those above `π`, are described in the same way by the partition
corresponding to `π`.

## Main results

* `Finpartition.nonempty_orderIso_fin`: `Finpartition s ≃o Π_n` for a set `s` with `n` elements.
* `Finpartition.nonempty_orderIso_Ici_fin`: `Set.Ici P ≃o Π_{#P.parts}`.
* `Finpartition.nonempty_orderIso_Iic_fin`: `Set.Iic P ≃o ∏_{B ∈ P} Π_{#B}`.
* `OrderIso.nonempty_orderIso_Icc_fin` and `OrderIso.nonempty_orderIso_Ici_fin`: for an isomorphism
  `e` from `Set.Ici ρ` onto a partition lattice and `σ = e π`, `Set.Icc ρ π ≃o ∏_{B ∈ σ} Π_{#B}` and
  `Set.Ici π ≃o Π_{#σ.parts}`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Example 3.10.4.
* `Finpartition.nonempty_orderIso_Iic_fin` is adapted from
  `SetPartitionLattice.nonempty_orderIso_Icc_bot` in
  `EnumerativeCombinatorics/ExponentialFormula/ExponentialStructure.lean` of
  https://github.com/AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, which treats partitions of `Fin n`.
-/

public section

open Finset

namespace Finpartition

/-- The partition lattice of a set with `n` elements is that of `Fin n`: pull partitions back along
an enumeration of the set. -/
theorem nonempty_orderIso_fin {α : Type*} [DecidableEq α] {s : Finset α} {n : ℕ}
    (h : #s = n) : Nonempty (Finpartition s ≃o Finpartition (univ : Finset (Fin n))) := by
  subst h
  obtain ⟨g, hg, hgs⟩ : ∃ g : Fin #s → α, Function.Injective g ∧ univ.image g = s :=
    ⟨_, Subtype.val_injective.comp s.equivFin.symm.injective, by
      rw [← image_image, image_univ_equiv, univ_eq_attach, attach_image_val]⟩
  generalize #s = n at g
  subst hgs
  exact ⟨.ofSurjective (.ofMapLEIff (comap g) fun _ _ => comap_le_comap_iff)
    (comap_bijective_of_injOn hg.injOn).surjective⟩

/-- The partitions coarser than `P` form a copy of the lattice of partitions of `Fin k`, where `k`
is the number of parts of `P`. -/
theorem nonempty_orderIso_Ici_fin {α : Type*} [Lattice α] [OrderBot α] [IsModularLattice α]
    {a : α} (P : Finpartition a) :
    Nonempty (Set.Ici P ≃o Finpartition (univ : Finset (Fin #P.parts))) := by
  classical
  obtain ⟨e⟩ := nonempty_orderIso_fin (rfl : #P.parts = _)
  let f : Finpartition P.parts ↪o Finpartition a :=
    .ofMapLEIff P.coarsen fun _ _ => coarsen_le_coarsen_iff
  have hf : Set.range f = Set.Ici P := Set.ext fun _ => exists_coarsen_eq_iff
  exact ⟨((Set.orderIsoOfEq _ _ hf).symm.trans f.orderIso.symm).trans e⟩

/-- The partitions finer than a partition `P` of a finite set form a copy of the product over the
parts `B` of `P` of the lattices of partitions of `Fin #B`. -/
theorem nonempty_orderIso_Iic_fin {α : Type*} [DecidableEq α] {s : Finset α}
    (P : Finpartition s) :
    Nonempty (Set.Iic P ≃o ((B : P.parts) → Finpartition (univ : Finset (Fin #B.val)))) :=
  ⟨P.iicOrderIso.trans (.piCongrRight fun _ => (nonempty_orderIso_fin rfl).some)⟩

end Finpartition

namespace OrderIso

variable {γ : Type*} [Preorder γ] {ρ π : γ}

/-- Let `e` be an isomorphism from the elements above `ρ` onto the lattice of partitions of a finite
set, and let `ρ ≤ π`. Then the interval `[ρ, π]` is the product over the parts `B` of the partition
`e π` of the lattices of partitions of `Fin #B`. -/
theorem nonempty_orderIso_Icc_fin {α : Type*} [DecidableEq α] {s : Finset α}
    (e : Set.Ici ρ ≃o Finpartition s) (h : ρ ≤ π) :
    Nonempty (Set.Icc ρ π ≃o
      ((B : (e ⟨π, h⟩).parts) → Finpartition (univ : Finset (Fin #B.val)))) := by
  obtain ⟨f⟩ := (e ⟨π, h⟩).nonempty_orderIso_Iic_fin
  exact ⟨((iicSubtypeIci ⟨π, h⟩).symm.trans
    (e.subtypeEquiv fun _ => e.le_iff_le.symm)).trans f⟩

/-- Let `e` be an isomorphism from the elements above `ρ` onto a lattice of finite partitions, and
let `ρ ≤ π`. Then the elements above `π` form the lattice of partitions of `Fin k`, where `k` is the
number of parts of the partition `e π`. -/
theorem nonempty_orderIso_Ici_fin {α : Type*} [Lattice α] [OrderBot α] [IsModularLattice α] {a : α}
    (e : Set.Ici ρ ≃o Finpartition a) (h : ρ ≤ π) :
    Nonempty (Set.Ici π ≃o Finpartition (univ : Finset (Fin #(e ⟨π, h⟩).parts))) := by
  obtain ⟨f⟩ := (e ⟨π, h⟩).nonempty_orderIso_Ici_fin
  exact ⟨((iciSubtype ⟨π, h⟩ fun _ => h.trans).symm.trans
    (e.subtypeEquiv fun _ => e.le_iff_le.symm)).trans f⟩

end OrderIso

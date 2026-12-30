/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.Flat.Geometric
public import TauCeti.Order.Atoms.Finset
public import TauCeti.Order.Partition.Atoms
public import TauCeti.Order.Setoid.Geometric

import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Data.Setoid.Finite
import TauCeti.Order.ModularLattice.Atomistic

/-!
# Examples of geometric lattices

A finite lattice is geometric when it is atomistic and upper semimodular. The subsets of a finite
set, the subspaces of a finite vector space and the equivalence relations on a finite type form
geometric lattices.

For the equivalence relations this gives relative complements, and an isomorphism with the lattice
of flats of the matroid on the atoms. In the lattice of equivalence relations on `{0, 1, 2}`, the
atoms `01|2` and `02|1` are complements of each other. The lattice of equivalence relations on
`{0, 1, 2, 3}` is upper semimodular but not modular.
-/

public section

open TauCeti

namespace TauCeti.Examples.GeometricLattice

/-! ### The standard examples -/

example (α : Type*) [DecidableEq α] : IsUpperModularLattice (Finset α) := inferInstance
example (α : Type*) : IsAtomistic (Finset α) := inferInstance

example (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V] :
    IsUpperModularLattice (Submodule K V) := inferInstance
example (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V] :
    IsAtomistic (Submodule K V) := inferInstance

example (α : Type*) : IsUpperModularLattice (Setoid α) := inferInstance
example (α : Type*) : IsAtomistic (Setoid α) := inferInstance

example {α : Type*} [DecidableEq α] (s : Finset α) : IsAtomistic (Finpartition s) := inferInstance

/-! ### Consequences for equivalence relations -/

/-- The lattice of equivalence relations on a finite type is relatively complemented. -/
example {α : Type*} [Finite α] {a x b : Setoid α} (hax : a ≤ x) (hxb : x ≤ b) :
    ∃ y, x ⊓ y = a ∧ x ⊔ y = b :=
  exists_inf_eq_and_sup_eq_of_isAtomistic hax hxb

/-- The lattice of equivalence relations on a finite type is the lattice of flats of the matroid on
its atoms. -/
example {α : Type*} [Finite α] : Nonempty (Setoid α ≃o (atomMatroid (Setoid α)).Flat) :=
  ⟨orderIsoFlatAtomMatroid (Setoid α)⟩

/-! ### Small cases -/

/-- On three points, `01|2` and `02|1` are complements of each other. -/
example : IsCompl (pairSetoid (0 : Fin 3) 1) (pairSetoid 0 2) := by
  refine IsCompl.of_eq (Setoid.ext fun u v ↦ ?_) (Setoid.ext fun u v ↦ ?_)
  · rw [Setoid.inf_iff_and, Setoid.bot_def]
    simp only [pairSetoid_rel]
    decide +revert
  · rw [Setoid.sup_pairSetoid_rel, Setoid.top_def]
    simp only [pairSetoid_rel, Pi.top_apply, Prop.top_eq_true]
    decide +revert

/-- The lattice of equivalence relations on four points is not modular: for `x = 01|2|3`,
`y = 02|13` and `z = 01|23` the join `x ⊔ y` relates all points, so `(x ⊔ y) ⊓ z = z`, while
`x ⊔ y ⊓ z = x`. -/
example : ¬IsModularLattice (Setoid (Fin 4)) := by
  intro h
  have hyz : (pairSetoid (0 : Fin 4) 2 ⊔ pairSetoid 1 3) ⊓ (pairSetoid 0 1 ⊔ pairSetoid 2 3) = ⊥ :=
    Setoid.ext fun u v ↦ by
      rw [Setoid.inf_iff_and, Setoid.bot_def, Setoid.sup_pairSetoid_rel, Setoid.sup_pairSetoid_rel]
      simp only [pairSetoid_rel]
      grind
  have hz : pairSetoid (0 : Fin 4) 1 ⊔ pairSetoid 2 3 ≤
      pairSetoid 0 1 ⊔ (pairSetoid 0 2 ⊔ pairSetoid 1 3) := by
    refine sup_le le_sup_left (pairSetoid_le_iff.2 ?_)
    rw [← sup_assoc]
    simp [Setoid.sup_pairSetoid_rel]
  have hle := IsModularLattice.sup_inf_le_assoc_of_le (pairSetoid (0 : Fin 4) 2 ⊔ pairSetoid 1 3)
    (le_sup_left : pairSetoid (0 : Fin 4) 1 ≤ pairSetoid 0 1 ⊔ pairSetoid 2 3)
  rw [hyz, sup_bot_eq, inf_eq_right.2 hz] at hle
  have h23 : pairSetoid (0 : Fin 4) 1 2 3 := pairSetoid_le_iff.1 (le_sup_right.trans hle)
  simp at h23

end TauCeti.Examples.GeometricLattice

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.RelationalConfiguration.Topology
import TauCeti.MeasureTheory.Constructions.Cylinder.Singleton
import TauCeti.Topology.GDelta.Pi
import Mathlib.Topology.Separation.GDelta

/-!
# Countability of the atoms of a configuration space

The product σ-algebra on relational configurations agrees with the Borel σ-algebra of the
product topology precisely when the type of atoms is countable. When there are uncountably many
atoms, each singleton is closed, but none is measurable for the product σ-algebra. The space is
then also nonmetrizable, since no singleton is a Gδ set.

Countability of the atoms is the relevant condition even on an empty carrier, where only
nullary symbols give coordinates, or in a purely nullary language on an uncountable carrier.
On a countable nonempty carrier it is equivalent to countability of the relation symbols.
-/

public section

open FirstOrder Set TopologicalSpace

namespace TauCeti.RelationalConfiguration

variable {L : Language} {V : Type*}

/-- On a countable nonempty carrier, the atoms are countable exactly when the relation symbols
of each arity are countable. -/
theorem countable_atom_iff [Nonempty V] [Countable V] :
    Countable (Atom L V) ↔ ∀ n, Countable (L.Relations n) := by
  refine ⟨fun h n => ?_, fun _ => inferInstance⟩
  obtain ⟨v⟩ := ‹Nonempty V›
  have hinj : Function.Injective (fun R : L.Relations n => atom R fun _ => v) :=
    fun _ _ h => by simpa using (atom_eq_atom_iff.1 h).1
  exact hinj.countable

/-- On an empty carrier, countability of atoms is equivalent to countability of the nullary
relation symbols. -/
theorem countable_atom_iff_of_isEmpty [IsEmpty V] :
    Countable (Atom L V) ↔ Countable (L.Relations 0) := by
  have hinj : Function.Injective (fun R : L.Relations 0 => atom (V := V) R Fin.elim0) :=
    fun _ _ h => by simpa using (atom_eq_atom_iff.1 h).1
  have hsurj : Function.Surjective (fun R : L.Relations 0 => atom (V := V) R Fin.elim0) :=
    fun a => by
      obtain ⟨R, hR⟩ := Atom.exists_eq_atom_of_isEmpty a
      exact ⟨R, hR.symm⟩
  exact ⟨fun _ => hinj.countable, fun _ => hsurj.countable⟩

/-- A singleton configuration is measurable for the product σ-algebra exactly when the atoms
are countable. -/
theorem measurableSet_singleton_iff_countable_atom (c : RelationalConfiguration L V) :
    MeasurableSet ({c} : Set (RelationalConfiguration L V)) ↔ Countable (Atom L V) := by
  refine ⟨fun h => h.countable_index_of_singleton_pi, fun _ => ?_⟩
  exact measurableSet_singleton (α := Atom L V → Bool) c

/-- A singleton configuration is a Gδ set exactly when the atoms are countable. -/
theorem isGδ_singleton_iff_countable_atom (c : RelationalConfiguration L V) :
    IsGδ ({c} : Set (RelationalConfiguration L V)) ↔ Countable (Atom L V) := by
  refine ⟨fun h => h.countable_index_of_singleton_pi, fun _ => ?_⟩
  exact IsGδ.singleton (X := Atom L V → Bool) c

/-- Metrizability of the configuration space is equivalent to countability of its atoms. -/
theorem metrizableSpace_iff_countable_atom :
    MetrizableSpace (RelationalConfiguration L V) ↔ Countable (Atom L V) := by
  refine ⟨fun _ => (isGδ_singleton_iff_countable_atom (mk fun _ => false)).1
    (IsGδ.singleton _), fun _ => ?_⟩
  exact inferInstanceAs (MetrizableSpace (Atom L V → Bool))

/-- The product σ-algebra equals the Borel σ-algebra of the configuration space exactly when
the atoms are countable. -/
theorem borelSpace_iff_countable_atom :
    BorelSpace (RelationalConfiguration L V) ↔ Countable (Atom L V) := by
  refine ⟨fun _ => (measurableSet_singleton_iff_countable_atom (mk fun _ => false)).1
    (measurableSet_singleton _), fun _ => ?_⟩
  exact inferInstanceAs (BorelSpace (Atom L V → Bool))

/-- For uncountably many atoms, the product σ-algebra is strictly coarser than the Borel
σ-algebra, as witnessed by any singleton configuration. -/
theorem measurableSpace_lt_borel_iff :
    (inferInstance : MeasurableSpace (RelationalConfiguration L V)) <
      borel (RelationalConfiguration L V) ↔ Uncountable (Atom L V) := by
  have hle : (inferInstance : MeasurableSpace (RelationalConfiguration L V)) ≤
      borel (RelationalConfiguration L V) := pi_le_borel_pi
  rw [lt_iff_le_and_ne, and_iff_right hle, ← not_countable_iff, ← borelSpace_iff_countable_atom]
  exact not_congr ⟨fun h => ⟨h⟩, fun h => h.measurable_eq⟩

end TauCeti.RelationalConfiguration

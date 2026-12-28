/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Symmetrizable

/-!
# Cartan data from directed adjacency relations

Natural-valued directed arrow counts determine a symmetric Cartan datum.
A directed adjacency relation is the specialization with at most one arrow in each direction.
Off-diagonal entries are minus the number of arrows between the vertices, and all symmetrizers
are one. Loops do not affect the datum.
-/

public section

namespace TauCeti

variable {I : Type*}

open Classical in
/-- The symmetric Cartan datum of a directed quiver recorded by its arrow counts.
Diagonal entries are two, so loop counts are ignored. -/
noncomputable def quiverDatumOfCounts (h : I → I → ℕ) : SymmetrizableDatum I where
  cartan := Matrix.of fun i j => if i = j then 2 else -((h i j + h j i : ℕ) : ℤ)
  isGeneralizedCartan := by
    refine ⟨fun i => by simp, fun i j hij => ?_, fun i j => ?_⟩
    · simp [hij]
    · simp [eq_comm (a := i) (b := j), add_comm]
  symmetrizer := fun _ => 1
  symmetrizer_pos := fun _ => Nat.one_pos
  symmetrizes := fun i j => by simp [eq_comm (a := i) (b := j), add_comm]

/-- Off-diagonal entries count all arrows between the vertices with a minus sign. -/
@[simp]
theorem quiverDatumOfCounts_cartan_of_ne (h : I → I → ℕ) {i j : I} (hij : i ≠ j) :
    (quiverDatumOfCounts h).cartan i j = -((h i j + h j i : ℕ) : ℤ) := by
  classical
  simp [quiverDatumOfCounts, hij]

@[simp]
theorem quiverDatumOfCounts_symmetrizer (h : I → I → ℕ) (i : I) :
    (quiverDatumOfCounts h).symmetrizer i = 1 := (rfl)

variable (arrow : I → I → Prop)

open Classical in
/-- The Cartan datum of a directed adjacency relation. For distinct vertices the entry is
minus the total number of arrows between them, and the symmetrizer is one. This abbreviation
keeps the specialized datum definitionally equal to the arrow-count datum in dependent APIs. -/
noncomputable abbrev quiverDatum : SymmetrizableDatum I :=
  quiverDatumOfCounts fun i j => if arrow i j then 1 else 0

end TauCeti

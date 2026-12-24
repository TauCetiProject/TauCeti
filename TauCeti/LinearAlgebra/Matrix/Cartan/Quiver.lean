/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Symmetrizable

/-!
# Cartan data from directed adjacency relations

A directed adjacency relation with at most one arrow in each direction determines a symmetric
Cartan datum. Off-diagonal entries are minus the number of arrows between the vertices, and
all symmetrizers are one. Loops do not affect the datum.
-/

public section

namespace TauCeti

variable {I : Type*} (arrow : I → I → Prop)

open Classical in
/-- The Cartan datum of a directed adjacency relation. For distinct vertices the entry is
minus the total number of arrows between them, and the symmetrizer is one. -/
noncomputable def quiverDatum : SymmetrizableDatum I where
  cartan := Matrix.of fun i j => if i = j then 2 else
    -((if arrow i j then 1 else 0) + (if arrow j i then 1 else 0))
  isGeneralizedCartan := by
    refine ⟨fun i => by simp, fun i j h => ?_, fun i j => ?_⟩
    · by_cases hij : arrow i j <;> by_cases hji : arrow j i <;> simp [h, hij, hji]
    · simp [eq_comm (a := i) (b := j), add_comm]
  symmetrizer := fun _ => 1
  symmetrizer_pos := fun _ => Nat.one_pos
  symmetrizes := fun i j => by simp [eq_comm (a := i) (b := j), add_comm]

open Classical in
/-- An off-diagonal Cartan entry counts arrows in both directions with a minus sign. -/
@[simp]
theorem quiverDatum_cartan_of_ne {i j : I} (h : i ≠ j) :
    (quiverDatum arrow).cartan i j =
      -((if arrow i j then 1 else 0) + (if arrow j i then 1 else 0)) := by
  simp [quiverDatum, h]

@[simp]
theorem quiverDatum_symmetrizer (i : I) : (quiverDatum arrow).symmetrizer i = 1 := (rfl)

end TauCeti

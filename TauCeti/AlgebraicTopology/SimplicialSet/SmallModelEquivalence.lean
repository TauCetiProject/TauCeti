/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.SmallModel
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence

/-!
# Small Kan models are invariant under weak homotopy equivalence

For Kan complexes one can lift a homotopy inverse to the comparison universe and
compose with a chosen small model. This does not require smallness of the sets of simplices.
-/

public section

open CategoryTheory SSet

universe w u

variable {X Y : SSet.{u}} [KanComplex X] [KanComplex Y]

/-- Universe lifts preserve weak homotopy equivalences between Kan complexes. -/
theorem SSet.IsWeakHomotopyEquivalence.ulift (f : X ⟶ Y) [IsWeakHomotopyEquivalence f] :
    IsWeakHomotopyEquivalence (uliftFunctor.{w, u}.map f) := by
  obtain ⟨g, ⟨H⟩, ⟨J⟩⟩ := (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse f).1 ‹_›
  apply IsWeakHomotopyEquivalence.of_homotopy _ (g := uliftFunctor.{w, u}.map g)
  · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact H.ulift
  · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact J.ulift

namespace TauCeti

/-- A Kan complex weakly equivalent to one admitting a small model admits one in
the same universe. -/
theorem HasSmallSpaceModel.of_isWeakHomotopyEquivalence (f : X ⟶ Y)
    [IsWeakHomotopyEquivalence f] (h : HasSmallSpaceModel.{w} Y) :
    HasSmallSpaceModel.{w} X := by
  obtain ⟨M⟩ := (hasSmallSpaceModel_iff_nonempty _).1 h
  have := IsWeakHomotopyEquivalence.ulift.{w, u} f
  have := IsWeakHomotopyEquivalence.of_homotopy M.inv M.homotopyInvHomId M.homotopyHomInvId
  obtain ⟨g, ⟨H⟩, ⟨J⟩⟩ := (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse
    (uliftFunctor.{w, u}.map f ≫ M.inv)).1 inferInstance
  exact (hasSmallSpaceModel_iff_nonempty _).2 ⟨⟨M.model, M.kanComplex, g, _, J, H⟩⟩

/-- Invariance of existence of a small Kan model under weak equivalence of Kan complexes. -/
theorem hasSmallSpaceModel_iff_of_isWeakHomotopyEquivalence (f : X ⟶ Y)
    [IsWeakHomotopyEquivalence f] : HasSmallSpaceModel.{w} X ↔ HasSmallSpaceModel.{w} Y := by
  obtain ⟨g, ⟨H⟩, ⟨J⟩⟩ := (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse f).1 ‹_›
  have := IsWeakHomotopyEquivalence.of_homotopy g J H
  exact ⟨HasSmallSpaceModel.of_isWeakHomotopyEquivalence g,
    HasSmallSpaceModel.of_isWeakHomotopyEquivalence f⟩

end TauCeti

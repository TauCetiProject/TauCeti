/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.SimplexFamily.Path
import TauCeti.AlgebraicTopology.SimplicialSet.MappingCylinder.Diagram

/-!
# Detecting paths after a weak equivalence of families

Maps out of a family over the simplices are homotopic if their restrictions
along an objectwise weak homotopy equivalence are. The mapping cylinder
replaces the equivalence by a monomorphism and lets us prescribe endpoints.
-/

open CategoryTheory MonoidalCategory Simplicial

universe u

namespace SSet

open mappingCylinder

variable {K : SSet.{u}} {N M : K.Elements ⥤ SSet.{u}} {A : SimplicialObject SSet.{u}}

/-- A path between two maps after restriction gives a path between the original maps. -/
public theorem exists_path_of_restriction_simplexFamily (ha : A.HasMatchingLifts) (p : N ⟶ M)
    (hp : ∀ x, IsWeakHomotopyEquivalence (p.app x))
    (g g' : M ⟶ Functor.Elements.π K ⋙ A)
    (H : N ⋙ tensorRight Δ[1] ⟶ Functor.Elements.π K ⋙ A)
    (h₀ : ∀ x, ι₀ ≫ H.app x = p.app x ≫ g.app x)
    (h₁ : ∀ x, ι₁ ≫ H.app x = p.app x ≫ g'.app x) :
    ∃ G : M ⋙ tensorRight Δ[1] ⟶ Functor.Elements.π K ⋙ A,
      (∀ x, ι₀ ≫ G.app x = g.app x) ∧ ∀ x, ι₁ ≫ G.app x = g'.app x := by
  have h (x : K.Elements) : IsWeakHomotopyEquivalence ((diagramSource p).app x) := by
    have := hp x
    infer_instance
  obtain ⟨G, e₀, e₁, -⟩ := exists_path_simplexFamily ha (diagramSource p) h
    (diagramRetraction p ≫ g) (diagramRetraction p ≫ g') H
    (fun x ↦ (h₀ x).trans (NatTrans.congr_app (diagramSource_retraction_assoc p g).symm x))
    (fun x ↦ (h₁ x).trans (NatTrans.congr_app (diagramSource_retraction_assoc p g').symm x))
  refine ⟨Functor.whiskerRight (diagramTarget p) (tensorRight Δ[1]) ≫ G, fun x ↦ ?_, fun x ↦ ?_⟩
  · change ι₀ ≫ (diagramTarget p).app x ▷ Δ[1] ≫ G.app x = _
    rw [ι₀_comp_assoc, e₀]
    exact NatTrans.congr_app (by simp : diagramTarget p ≫ diagramRetraction p ≫ g = g) x
  · change ι₁ ≫ (diagramTarget p).app x ▷ Δ[1] ≫ G.app x = _
    rw [ι₁_comp_assoc, e₁]
    exact NatTrans.congr_app (by simp : diagramTarget p ≫ diagramRetraction p ≫ g' = g') x

end SSet

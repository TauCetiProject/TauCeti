/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.LooseArrow.Basic
public import TauCeti.CategoryTheory.FiberedCategory.Isofibration.Basic

/-!
# Lifting endpoint isomorphisms of loose arrows

When the source–target functor is an isofibration, a loose arrow can be replaced by an
isomorphic one with prescribed isomorphic endpoints. This lets constructions in the category
of loose arrows use specified choices of objects in the tight category.
-/

public section

universe u v w x

namespace TauCeti.LooseArrow

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- Lift a pair of endpoint isomorphisms to an isomorphism with exactly those frames. -/
theorem exists_iso_of_isIsofibration [(srcTgt D).IsIsofibration] (X : LooseArrow D)
    {a b : D} (i : a ≅ X.src) (j : b ≅ X.tgt) :
    ∃ (m : Loose a b) (e : (⟨a, b, m⟩ : LooseArrow D) ≅ X),
      e.hom.left = i.hom ∧ e.hom.right = j.hom := by
  obtain ⟨Y, e, he⟩ := Functor.IsIsofibration.exists_iso_lift
    (srcTgt D) (a := X) rfl (i.prod j)
  have : (srcTgt D).IsHomLift (i.prod j).hom e.hom := he
  have h : (Y.src, Y.tgt) = (a, b) := IsHomLift.domain_eq (srcTgt D) (i.prod j).hom e.hom
  rcases Y with ⟨c, d, m⟩
  obtain ⟨rfl, rfl⟩ := _root_.Prod.mk.inj h
  exact ⟨m, e, (isHomLift_srcTgt_iff _ _ e.hom).mp he⟩

end TauCeti.LooseArrow

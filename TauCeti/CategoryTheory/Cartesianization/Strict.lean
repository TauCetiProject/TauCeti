/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Cartesianization.Existence
import TauCeti.CategoryTheory.Cartesianization.Iso
import TauCeti.CategoryTheory.Functor.StrictExtension

/-!
# Cartesianizations with prescribed restriction

The inclusion of the principal upper sets is injective on objects. Thus the
isomorphism between the restriction of a cartesianization and the original
diagram can be made into an equality by transporting the cartesianization.
-/

open CategoryTheory Limits

universe u v w

namespace CategoryTheory.Cartesianization

variable {P : Type u} [PartialOrder P] [OrderTop P] {C : Type v} [Category.{w} C]

/-- Every diagram on a finite poset with a greatest element admits a
cartesianization restricting to that diagram on the principal upper sets. -/
public theorem exists_isCartesianization [Finite P] [HasPullbacks C] (F : P ⥤ C) :
    ∃ G : Shape P ⥤ C, IsCartesianization G ∧ inclusion P ⋙ G = F := by
  obtain ⟨G, hG, ⟨e⟩⟩ := exists_isCartesianization_iso F
  have hj : Function.Injective (inclusion P).obj := (Shape.principal P).injective
  obtain ⟨H, u, h⟩ := Functor.exists_strictExtension hj e
  exact ⟨H, hG.of_iso u, h⟩

end CategoryTheory.Cartesianization

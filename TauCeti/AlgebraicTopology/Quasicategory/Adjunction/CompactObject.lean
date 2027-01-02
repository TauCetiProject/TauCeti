/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalArrow
public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.UniversalArrow
public import TauCeti.AlgebraicTopology.Quasicategory.SmallColimit

/-!
# Preservation of compact objects by left adjoints

A right adjoint preserving small `κ`-filtered colimits has a left adjoint preserving
`κ`-compact objects. For an accessible right adjoint we can enlarge the cardinal.
-/

public section

open SSet CategoryTheory Simplicial

universe w u

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)



include adj in
/-- A left adjoint preserves compactness at any cardinal for which its right adjoint
preserves filtered colimits and the target has them. -/
theorem isCardinalCompact_obj (x : C.obj _⦋0⦌) (κ : Cardinal.{w})
    [IsCardinalCompact x κ] [SSet.HasCardinalFilteredColimits D.obj κ]
    [SSet.PreservesCardinalFilteredColimits G.hom κ] : IsCardinalCompact (F.hom.app _ x) κ := by
  obtain ⟨z, hz, he⟩ := adj.exists_isInitialVertex_comma x
  rw [← he]
  exact hz.isCardinalCompact_of_comma

/-- With an accessible right adjoint and cocomplete target, a left adjoint sends
a compact object to a compact object, possibly at a larger regular cardinal. -/
theorem exists_isCardinalCompact_obj {C D : QCat.{max w u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Bicategory.Adjunction F G) [SSet.HasColimitsOfSize.{w, u} D.obj]
    [SSet.IsAccessibleFunctor.{w} G.hom] (x : C.obj _⦋0⦌) (κ : Cardinal.{w})
    [IsCardinalCompact x κ] :
    ∃ μ : Cardinal.{w}, κ < μ ∧ μ.IsRegular ∧ IsCardinalCompact (F.hom.app _ x) μ := by
  obtain ⟨μ, h, hr, _⟩ := SSet.IsAccessibleFunctor.exists_isRegular_gt G.hom κ
  have := IsCardinalCompact.of_le x h.le
  have := SSet.HasColimitsOfSize.hasCardinalFilteredColimits.{w, u} D.obj μ
  exact ⟨μ, h, hr, adj.isCardinalCompact_obj x μ⟩

end CategoryTheory.Bicategory.Adjunction

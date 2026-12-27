/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Sites.Hypercover.Zero
import TauCeti.CategoryTheory.Monoidal.Grp.Basic
import TauCeti.CategoryTheory.Monoidal.Grp.OfMap

/-!
# Checking monoid and group homomorphisms on a zero hypercover

For monoid objects in a slice category, the unit and multiplication equations can both be
checked after pulling back to the members of a zero hypercover for a precoverage
generating a subcanonical topology. These pullbacks also detect equality of group
homomorphisms. When the precoverage is stable under base change
and isomorphisms are local at the target, the same pullbacks detect invertibility
of morphisms of group objects.
-/

open CategoryTheory
open scoped CategoryTheory.Obj

attribute [local instance] Over.cartesianMonoidalCategory

namespace CategoryTheory.Precoverage.ZeroHypercover

/-- A morphism between monoid objects over `S` is a homomorphism if the pullback to
each member of a zero hypercover is one and the generated topology is subcanonical. -/
public theorem isMonHom_of_pullback {C : Type*} [Category* C] [Limits.HasPullbacks C]
    {J : Precoverage C} [J.toGrothendieck.Subcanonical] {S : C} (E : J.ZeroHypercover S)
    {G H : Over S} [MonObj G] [MonObj H] (f : G ⟶ H)
    (h : ∀ i, IsMonHom ((Over.pullback (E.f i)).map f)) : IsMonHom f := by
  have e (i : E.I₀) := ((Over.pullback (E.f i)).isMonHom_map_iff_map_eq f).mp (h i)
  exact ⟨E.over_hom_ext fun i ↦ (e i).1, E.over_hom_ext fun i ↦ (e i).2⟩

/-- Group homomorphisms in a slice agree if they agree after pullback to each
member of a zero hypercover for a precoverage generating a subcanonical topology. -/
public theorem grp_hom_ext {C : Type*} [Category* C] [Limits.HasPullbacks C]
    {J : Precoverage C} [J.toGrothendieck.Subcanonical] {X : C} (𝒰 : J.ZeroHypercover X)
    {G H : Grp (Over X)} {a b : G ⟶ H}
    (h : ∀ i, (Over.pullback (𝒰.f i)).mapGrp.map a = (Over.pullback (𝒰.f i)).mapGrp.map b) :
    a = b :=
  Grp.hom_ext _ _ (𝒰.over_hom_ext fun i ↦ congrArg (·.hom.hom) (h i))

/-- Pullbacks to a zero hypercover detect invertibility of group homomorphisms if
the precoverage is stable under base change and isomorphisms are local at the target. -/
public theorem isIso_of_mapGrp_pullback {C : Type*} [Category* C] [Limits.HasPullbacks C]
    {J : Precoverage C} [J.IsStableUnderBaseChange]
    [(MorphismProperty.isomorphisms C).IsLocalAtTarget J] {X : C} (𝒰 : J.ZeroHypercover X)
    {G H : Grp (Over X)} (a : G ⟶ H)
    (h : ∀ i, IsIso ((Over.pullback (𝒰.f i)).mapGrp.map a)) : IsIso a := by
  have (i : 𝒰.I₀) : IsIso ((Over.pullback (𝒰.f i)).map a.hom.hom) := by
    rw [← Functor.mapGrp_map_hom_hom]
    exact (Grp.forget _).map_isIso ((Over.pullback (𝒰.f i)).mapGrp.map a)
  exact (isIso_iff_of_reflects_iso a (Grp.forget _)).mp
    (𝒰.jointlyReflectIsomorphisms_overPullback.isIso a.hom.hom)

end CategoryTheory.Precoverage.ZeroHypercover

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
public import TauCeti.CategoryTheory.Sites.Continuous
public import TauCeti.CategoryTheory.Sites.Over.Pullback

/-!
# Derived restriction to a slice site

For abelian coefficients, restriction along a map of slices induces a functor
`overMapPullbackDerived` on derived categories. The comparison `overMapPullbackDerivedComp`
identifies successive restrictions with restriction along the composite.
The lemma `essImage_overMapPullbackDerived` shows
that testing membership in chosen essential images on all maps from test objects is stable
under restriction.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.GrothendieckTopology

universe wX wY wZ wT

variable {C : Type*} [Category* C] (J : GrothendieckTopology C)
  (A : Type*) [Category* A] [Abelian A] {X Y Z : C}
  [HasSheafify (J.over X) A] [HasSheafify (J.over Y) A] [HasSheafify (J.over Z) A]
  [HasDerivedCategory.{wX} (Sheaf (J.over X) A)]
  [HasDerivedCategory.{wY} (Sheaf (J.over Y) A)]
  [HasDerivedCategory.{wZ} (Sheaf (J.over Z) A)]

/-- Derived restriction along a map of slices. -/
-- An abbreviation lets instance search use the instances for `mapDerivedCategory`.
noncomputable abbrev overMapPullbackDerived (f : X ⟶ Y) [HasPullbacksAlong f] :
    DerivedCategory (Sheaf (J.over Y) A) ⥤ DerivedCategory (Sheaf (J.over X) A) :=
  (J.overMapPullback A f).mapDerivedCategory

/-- Successive derived restrictions identify with restriction along the composite. -/
noncomputable def overMapPullbackDerivedComp (f : X ⟶ Y) (g : Y ⟶ Z)
    [HasPullbacksAlong f] [HasPullbacksAlong g] [HasPullbacksAlong (f ≫ g)] :
    J.overMapPullbackDerived A g ⋙ J.overMapPullbackDerived A f ≅
      J.overMapPullbackDerived A (f ≫ g) :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫
    NatIso.mapDerivedCategory (J.overMapPullbackComp A f g)

/-- The comparison first composes derived functors, then applies the slice comparison. -/
lemma overMapPullbackDerivedComp_def (f : X ⟶ Y) (g : Y ⟶ Z)
    [HasPullbacksAlong f] [HasPullbacksAlong g] [HasPullbacksAlong (f ≫ g)] :
    J.overMapPullbackDerivedComp A f g =
      Functor.mapDerivedCategoryCompIso _ _ ≪≫
        NatIso.mapDerivedCategory (J.overMapPullbackComp A f g) := by
  rw [overMapPullbackDerivedComp]

/-- If every restriction of `K` to a test object belongs to the corresponding essential image,
the same holds after restricting along `g`. -/
theorem essImage_overMapPullbackDerived {ι : Type*} (T : ι → C)
    [∀ t, HasSheafify (J.over (T t)) A]
    [∀ t, HasDerivedCategory.{wT} (Sheaf (J.over (T t)) A)]
    {D : ι → Type*} [∀ t, Category* (D t)]
    (i : ∀ t, D t ⥤ DerivedCategory (Sheaf (J.over (T t)) A))
    (g : Y ⟶ Z) [HasPullbacksAlong g]
    [∀ t (h : T t ⟶ Y), HasPullbacksAlong h]
    [∀ t (h : T t ⟶ Z), HasPullbacksAlong h]
    {K : DerivedCategory (Sheaf (J.over Z) A)}
    (hK : ∀ t (h : T t ⟶ Z), (i t).essImage ((J.overMapPullbackDerived A h).obj K))
    (t : ι) (h : T t ⟶ Y) :
    (i t).essImage ((J.overMapPullbackDerived A h).obj ((J.overMapPullbackDerived A g).obj K)) :=
  Functor.essImage.ofIso ((J.overMapPullbackDerivedComp A h g).app K).symm (hK t (h ≫ g))

end CategoryTheory.GrothendieckTopology

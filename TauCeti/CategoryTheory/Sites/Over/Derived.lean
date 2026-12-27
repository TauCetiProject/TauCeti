/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Over
public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
public import TauCeti.CategoryTheory.Sites.Continuous

/-!
# Derived restriction to a slice site

For a site with pullbacks, restriction along a map of slices preserves finite colimits by
adjunction. For abelian coefficients with sheafification it preserves homology, in particular
for modules over a ring (`overMapPullback_preservesHomology`). The induced derived functor
`overMapPullbackDerived` respects identity and composition up to natural isomorphism
(`overMapPullbackDerivedId` and `overMapPullbackDerivedComp`).
The lemma `essImage_overMapPullbackDerived` shows
that testing membership in chosen essential images on all maps from test objects is stable
under restriction.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.GrothendieckTopology

variable {C : Type*} [Category* C] [HasPullbacks C] (J : GrothendieckTopology C)
  (A : Type*) [Category* A] {X Y Z : C}

/-- Restriction is left adjoint to restriction along base change on the slice categories. -/
instance (priority := 100) preservesFiniteColimits_overMapPullback (f : X ⟶ Y) :
    PreservesFiniteColimits (J.overMapPullback A f) := by
  let : (J.overMapPullback A f).IsLeftAdjoint :=
    ((Over.mapPullbackAdj f).sheafPushforwardContinuous (E := A)
      (J.over X) (J.over Y)).isLeftAdjoint
  infer_instance

variable [Abelian A] [∀ U : C, HasSheafify (J.over U) A]

/-- Restriction preserves homology since it preserves finite limits and finite colimits. -/
theorem overMapPullback_preservesHomology (f : X ⟶ Y) :
    (J.overMapPullback A f).PreservesHomology :=
  Functor.preservesHomology_of_preservesMonos_and_cokernels (J.overMapPullback A f)

variable [∀ U : C, HasDerivedCategory (Sheaf (J.over U) A)]

/-- Derived restriction along a map of slices. This is an abbreviation so the instances
for `mapDerivedCategory` apply directly. -/
noncomputable abbrev overMapPullbackDerived (f : X ⟶ Y) :
    DerivedCategory (Sheaf (J.over Y) A) ⥤ DerivedCategory (Sheaf (J.over X) A) :=
  (J.overMapPullback A f).mapDerivedCategory

/-- Derived restriction along the identity is naturally isomorphic to the identity. -/
noncomputable def overMapPullbackDerivedId (X : C) :
    J.overMapPullbackDerived A (𝟙 X) ≅ 𝟭 _ :=
  NatIso.mapDerivedCategoryToId (J.overMapPullbackId A X)

/-- Successive derived restrictions identify with restriction along the composite. -/
noncomputable def overMapPullbackDerivedComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    J.overMapPullbackDerived A g ⋙ J.overMapPullbackDerived A f ≅
      J.overMapPullbackDerived A (f ≫ g) :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫
    NatIso.mapDerivedCategory (J.overMapPullbackComp A f g)

/-- If every restriction of `K` to a test object belongs to the corresponding essential image,
the same holds after restricting along `g`. -/
theorem essImage_overMapPullbackDerived {ι : Type*} (T : ι → C)
    {D : ι → Type*} [∀ t, Category* (D t)]
    (i : ∀ t, D t ⥤ DerivedCategory (Sheaf (J.over (T t)) A))
    (g : Y ⟶ Z) {K : DerivedCategory (Sheaf (J.over Z) A)}
    (hK : ∀ t (h : T t ⟶ Z), (i t).essImage ((J.overMapPullbackDerived A h).obj K))
    (t : ι) (h : T t ⟶ Y) :
    (i t).essImage ((J.overMapPullbackDerived A h).obj ((J.overMapPullbackDerived A g).obj K)) :=
  Functor.essImage.ofIso ((J.overMapPullbackDerivedComp A h g).app K).symm (hK t (h ≫ g))

end CategoryTheory.GrothendieckTopology

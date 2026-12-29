/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import TauCeti.Algebra.Category.ModuleCat.ULift
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.LocallyBijective
public import TauCeti.CategoryTheory.Sites.ShortExact
import TauCeti.Algebra.Category.ModuleCat.FilteredColimits

/-!
# Lifting the universe of abelian group or module coefficients preserves sheafification

On a small site `(C, J)`, the universe lift `AddCommGrpCat.uliftFunctor : AddCommGrpCat.{u} ⥤
AddCommGrpCat.{max u w}` preserves sheafification, for any target universe `w`
(`CategoryTheory.GrothendieckTopology.preservesSheafification_addCommGrpCat_uliftFunctor`): the
plus construction is built from filtered colimits over the opposite categories of covering sieves
and from multiequalizers, all `u`-small, and the universe lift preserves both. Through Mathlib's
`CategoryTheory.GrothendieckTopology.PreservesSheafification.transport`, this extends to sites
that are dense subsites of essentially small ones, such as the small étale site of a scheme.
The same holds for modules over a ring `R : Type u`, with the universe lift
`ModuleCat.uliftFunctor R`
(`CategoryTheory.GrothendieckTopology.preservesSheafification_moduleCat_uliftFunctor`), which
preserves small colimits (`ModuleCat.uliftFunctor_preservesColimitsOfSize`) and small limits.

On any site, lifting the universe of abelian group coefficients does not change whether a morphism
is locally surjective
(`CategoryTheory.Presheaf.isLocallySurjective_whiskerRight_addCommGrpCat_uliftFunctor_iff`).
Hence it carries a complex of abelian sheaves `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0`, whose first map is a kernel
of the second and whose second map is locally surjective, to a short exact sequence
(`CategoryTheory.ShortComplex.shortExact_map_sheafCompose_addCommGrpCat_uliftFunctor`). No
sheafification is needed for this, so it applies on large sites such as the big fppf site of a
scheme, where abelian sheaves in the universe of the morphisms are not known to form an abelian
category but their universe lifts do.

When both sheafifications exist and the universe lift commutes with them, the universe lift of
abelian sheaves preserves small colimits
(`TauCeti.CategoryTheory.preservesColimitsOfSize_sheafCompose_addCommGrpCat_uliftFunctor`), in
particular finite colimits
(`TauCeti.CategoryTheory.preservesFiniteColimits_sheafCompose_addCommGrpCat_uliftFunctor`), and
carries the constant sheaf `ℤ` to the constant sheaf `ℤ`
(`TauCeti.CategoryTheory.sheafComposeAddCommGrpCatUliftFunctorConstantSheafIso`).
-/

public section

open CategoryTheory Limits

universe w' w v u

namespace CategoryTheory.Sheaf

/-- Lifting the universe of a group sheaf preserves sectionwise commutativity. -/
instance isMulCommutative_ulift {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {G : Sheaf J GrpCat.{w}} [hG : ∀ U, IsMulCommutative (G.obj.obj U)] (U : Cᵒᵖ) :
    IsMulCommutative (((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj G).obj.obj U) :=
  (MulEquiv.ulift : ULift.{w'} (G.obj.obj U) ≃* G.obj.obj U).isMulCommutative.mpr (hG U)

end CategoryTheory.Sheaf

namespace CategoryTheory.GrothendieckTopology

/-- On a small site, the universe lift of abelian groups preserves sheafification: it preserves
the `u`-small filtered colimits and multiequalizers of the plus construction. -/
instance preservesSheafification_addCommGrpCat_uliftFunctor {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) :
    J.PreservesSheafification AddCommGrpCat.uliftFunctor.{w, u} :=
  have (X : C) : PreservesColimitsOfShape (J.Cover X)ᵒᵖ (forget AddCommGrpCat.{u}) :=
    PreservesFilteredColimitsOfSize.preserves_filtered_colimits _
  have : PreservesFilteredColimitsOfSize.{u, u} (forget AddCommGrpCat.{max u w}) :=
    preservesFilteredColimitsOfSize_shrink.{u, max u w, u, max u w} _
  have (X : C) : PreservesColimitsOfShape (J.Cover X)ᵒᵖ (forget AddCommGrpCat.{max u w}) :=
    PreservesFilteredColimitsOfSize.preserves_filtered_colimits _
  instPreservesSheafification J AddCommGrpCat.uliftFunctor.{w, u}

/-- On a small site, the universe lift of modules over a ring `R : Type u` preserves
sheafification: it preserves the `u`-small filtered colimits and multiequalizers of the plus
construction. -/
instance preservesSheafification_moduleCat_uliftFunctor {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (R : Type u) [Ring R] :
    J.PreservesSheafification (ModuleCat.uliftFunctor.{w, u} R) :=
  have : PreservesFilteredColimitsOfSize.{u, u} (forget (ModuleCat.{max u w} R)) :=
    preservesFilteredColimitsOfSize_shrink.{u, max u w, u, max u w} _
  have (X : C) : PreservesColimitsOfShape (J.Cover X)ᵒᵖ (forget (ModuleCat.{max u w} R)) :=
    PreservesFilteredColimitsOfSize.preserves_filtered_colimits _
  have (X : C) : PreservesColimitsOfShape (J.Cover X)ᵒᵖ (forget (ModuleCat.{u} R)) :=
    PreservesFilteredColimitsOfSize.preserves_filtered_colimits _
  have (X : C) : PreservesColimitsOfShape (J.Cover X)ᵒᵖ (ModuleCat.uliftFunctor.{w, u} R) :=
    PreservesFilteredColimitsOfSize.preserves_filtered_colimits _
  instPreservesSheafification J (ModuleCat.uliftFunctor.{w, u} R)

end CategoryTheory.GrothendieckTopology

namespace CategoryTheory.Presheaf

variable {C : Type*} [Category* C] (J : GrothendieckTopology C)

/-- Lifting the universe of a presheaf of abelian groups does not change whether a morphism is
locally surjective. -/
@[simp]
theorem isLocallySurjective_whiskerRight_addCommGrpCat_uliftFunctor_iff
    {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (f : P ⟶ Q) :
    IsLocallySurjective J (Functor.whiskerRight f AddCommGrpCat.uliftFunctor.{w}) ↔
      IsLocallySurjective J f := by
  rw [isLocallySurjective_iff_whisker_forget J f,
    isLocallySurjective_iff_whisker_forget J
      (Functor.whiskerRight f AddCommGrpCat.uliftFunctor.{w})]
  exact isLocallySurjective_whiskerRight_uliftFunctor_iff J
    (Functor.whiskerRight f (forget AddCommGrpCat))

end CategoryTheory.Presheaf

namespace CategoryTheory.Sheaf

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}

/-- Lifting the universe of abelian sheaves preserves locally surjective morphisms. -/
instance isLocallySurjective_sheafCompose_addCommGrpCat_uliftFunctor_map
    {F G : Sheaf J AddCommGrpCat.{u}} (φ : F ⟶ G) [IsLocallySurjective φ] :
    IsLocallySurjective ((sheafCompose J AddCommGrpCat.uliftFunctor.{w}).map φ) :=
  (Presheaf.isLocallySurjective_whiskerRight_addCommGrpCat_uliftFunctor_iff J φ.hom).2 ‹_›

end CategoryTheory.Sheaf

namespace CategoryTheory.ShortComplex

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}

/-- **Lifting the universe preserves short exact sequences of abelian sheaves.** If
`0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` is a complex of abelian sheaves whose first map is a kernel of the second
and whose second map is locally surjective, then its universe lift is short exact. No
sheafification is needed. -/
theorem shortExact_map_sheafCompose_addCommGrpCat_uliftFunctor
    {S : ShortComplex (Sheaf J AddCommGrpCat.{u})} (hS : IsLimit (KernelFork.ofι S.f S.zero))
    [Sheaf.IsLocallySurjective S.g] :
    (S.map (sheafCompose J AddCommGrpCat.uliftFunctor.{w})).ShortExact :=
  have : Sheaf.IsLocallySurjective (S.map (sheafCompose J AddCommGrpCat.uliftFunctor.{w})).g :=
    Sheaf.isLocallySurjective_sheafCompose_addCommGrpCat_uliftFunctor_map S.g
  shortExact_of_isLocallySurjective
    (KernelFork.mapIsLimit _ hS (sheafCompose J AddCommGrpCat.uliftFunctor.{w}))

end CategoryTheory.ShortComplex

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{v}] [HasSheafify J AddCommGrpCat.{max v w}]
  [J.HasSheafCompose AddCommGrpCat.uliftFunctor.{w, v}]
  [J.PreservesSheafification AddCommGrpCat.uliftFunctor.{w, v}]

/-- The universe lift of abelian sheaves preserves small colimits, since it commutes with
sheafification. -/
instance preservesColimitsOfSize_sheafCompose_addCommGrpCat_uliftFunctor :
    PreservesColimitsOfSize.{v, v} (sheafCompose J AddCommGrpCat.uliftFunctor.{w, v}) :=
  ⟨fun {K} _ ↦ Functor.preservesColimitsOfShape_sheafCompose_of_preservesSheafification _ K⟩

/-- The universe lift of abelian sheaves is right exact. This does not follow from
`TauCeti.CategoryTheory.preservesColimitsOfSize_sheafCompose_addCommGrpCat_uliftFunctor` by
instance search, because the morphisms of sheaves live in a larger universe than `v`. -/
instance preservesFiniteColimits_sheafCompose_addCommGrpCat_uliftFunctor :
    PreservesFiniteColimits (sheafCompose J AddCommGrpCat.uliftFunctor.{w, v}) :=
  PreservesColimitsOfSize.preservesFiniteColimits.{v, v} _

/-- The universe lift of the constant sheaf `ℤ` is the constant sheaf `ℤ`. -/
noncomputable def sheafComposeAddCommGrpCatUliftFunctorConstantSheafIso :
    (sheafCompose J AddCommGrpCat.uliftFunctor.{w, v}).obj
        ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift.{v} ℤ))) ≅
      (constantSheaf J AddCommGrpCat.{max v w}).obj (AddCommGrpCat.of (ULift.{max v w} ℤ)) :=
  (constantCommuteCompose J AddCommGrpCat.uliftFunctor.{w, v}).app _ ≪≫
    (constantSheaf J _).mapIso
      (AddEquiv.ulift.trans (AddEquiv.ulift.trans AddEquiv.ulift.symm)).toAddCommGrpIso

end TauCeti.CategoryTheory

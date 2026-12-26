/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# The abelian sheaf underlying a sheaf of modules, on any site

On any site, composing a sheaf of `R`-modules with `forget₂ (ModuleCat R) AddCommGrpCat` gives a
sheaf of abelian groups. This includes sites on large categories, such as the small étale site of a
scheme, on which the forgetful functor is not known to preserve the limits that the sheaf condition
involves.

If a functor `F : A ⥤ B` preserves sheafification, then `sheafCompose J F` is computed by
sheafifying, so it preserves the colimits which `F` preserves. The functor
`forget₂ (ModuleCat R) AddCommGrpCat` preserves sheafification because it is a left adjoint, so
forgetting the module structures of sheaves of modules is right exact on every site.

## Main declarations

* `CategoryTheory.GrothendieckTopology.hasSheafCompose_forget₂_moduleCat`: sheaves of modules have
  underlying abelian sheaves.
* `CategoryTheory.preservesColimitsOfShape_sheafCompose_of_preservesSheafification`,
  `CategoryTheory.preservesFiniteColimits_sheafCompose_of_preservesSheafification`: colimits and
  composition with a functor which preserves sheafification.
* `CategoryTheory.isLeftAdjoint_forget₂_moduleCat`: `forget₂ (ModuleCat R) AddCommGrpCat` is a left
  adjoint.
* `CategoryTheory.preservesFiniteColimits_sheafCompose_forget₂_of_hasWeakSheafify`: forgetting the
  module structures of sheaves of modules preserves finite colimits.
-/

public section

open CategoryTheory Limits

universe w

/-- Sheaves of `R`-modules are sheaves of abelian groups, on any site. This includes sites on large
categories, on which `forget₂ (ModuleCat R) AddCommGrpCat` is not known to preserve the limits that
the sheaf condition involves. The priority is high because on such sites the search through
`CategoryTheory.hasSheafCompose_of_preservesLimitsOfSize` stops with a universe error. -/
instance (priority := high) CategoryTheory.GrothendieckTopology.hasSheafCompose_forget₂_moduleCat
    {C : Type*} [Category* C] (J : GrothendieckTopology C) (R : Type w) [Ring R] :
    J.HasSheafCompose (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}) where
  isSheaf P hP := by
    rw [Presheaf.isSheaf_iff_isLimit] at hP ⊢
    refine fun X S hS ↦ (hP S hS).map fun hc ↦ ?_
    -- The limit in `ModuleCat R` is preserved by the forgetful functor to types, so its underlying
    -- sections form a small type, and then `forget₂ (ModuleCat R) AddCommGrpCat` preserves it.
    have : PreservesLimit (S.arrows.diagram.op ⋙ P) (forget (ModuleCat.{w} R)) :=
      (ModuleCat.adj.{w} R).rightAdjoint_preservesLimits.preservesLimitsOfShape.preservesLimit
    have hc' := isLimitOfPreserves (forget (ModuleCat.{w} R)) hc
    have : Small.{w} ((S.arrows.diagram.op ⋙ P) ⋙ forget (ModuleCat.{w} R)).sections :=
      ⟨_, ⟨(Types.isLimitEquivSections hc').symm⟩⟩
    exact isLimitOfPreserves (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}) hc

namespace CategoryTheory

variable {C : Type*} [Category* C] (J : GrothendieckTopology C) {A B : Type*} [Category* A]
  [Category* B] (F : A ⥤ B) [J.HasSheafCompose F] [J.PreservesSheafification F]
  [HasWeakSheafify J A] [HasWeakSheafify J B]

/-- If `F` preserves sheafification and colimits of shape `K`, then composition of sheaves with `F`
preserves colimits of shape `K`. -/
lemma preservesColimitsOfShape_sheafCompose_of_preservesSheafification (K : Type*) [Category* K]
    [HasColimitsOfShape K A] [PreservesColimitsOfShape K F] :
    PreservesColimitsOfShape K (sheafCompose J F) :=
  ((sheafificationAdjunction J A).preservesColimitsOfShape_iff _ K).2 <|
    preservesColimitsOfShape_of_natIso (sheafComposeNatIso J F (sheafificationAdjunction J A)
      (sheafificationAdjunction J B))

/-- If `F` preserves sheafification and finite colimits, then composition of sheaves with `F`
preserves finite colimits. -/
lemma preservesFiniteColimits_sheafCompose_of_preservesSheafification [HasFiniteColimits A]
    [PreservesFiniteColimits F] : PreservesFiniteColimits (sheafCompose J F) :=
  ⟨fun K _ _ ↦ preservesColimitsOfShape_sheafCompose_of_preservesSheafification J F K⟩

/-- The functor forgetting the module structure is a left adjoint: its right adjoint is
`M ↦ Hom(R, M)`. -/
instance isLeftAdjoint_forget₂_moduleCat (R : Type w) [Ring R] :
    (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}).IsLeftAdjoint :=
  ((ModuleCat.restrictCoextendScalarsAdj.{w} (Int.castRingHom R)).comp
    (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).asEquivalence.toAdjunction).ofNatIsoLeft
      (NatIso.ofComponents fun _ ↦ Iso.refl _) |>.isLeftAdjoint

/-- Forgetting the module structure of sheaves of `R`-modules preserves finite colimits, on any site
on which sheaves of modules and abelian groups can be sheafified. This includes sites on large
categories. On a small site it is
`CategoryTheory.Sheaf.preservesFiniteColimits_sheafCompose_forget₂_moduleCat`. -/
instance (priority := low) preservesFiniteColimits_sheafCompose_forget₂_of_hasWeakSheafify
    (R : Type w) [Ring R] [HasWeakSheafify J (ModuleCat.{w} R)]
    [HasWeakSheafify J AddCommGrpCat.{w}] :
    PreservesFiniteColimits (sheafCompose J (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})) :=
  preservesFiniteColimits_sheafCompose_of_preservesSheafification J _

end CategoryTheory

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Sections.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence

/-!
# Surjectivity of restriction to a closed subscheme

If ambient sections commute with base change, vanishing of the first cohomology of the
twisted ideal gives surjectivity of the restriction on global sections.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Scheme.Modules MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {S T P P' : Scheme.{u}} {p : P ⟶ S} {g : T ⟶ S} {p' : P' ⟶ T} {g' : P' ⟶ P}
  (H : IsPullback g' p' p g) (I : P'.IdealSheafData) (L : FiniteLocallyFreeSheaf P)

/-- If ambient sections commute with base change and the first cohomology of the twisted ideal
vanishes, the restriction map is surjective on global sections. -/
theorem surjective_closedFamilySectionRestriction_app_top
    [IsIso ((pushforwardBaseChange H.toCommSq).app L.obj)]
    (h : Subsingleton (Cohomology (((Scheme.Modules.pullback g').obj L.obj) ⊗ I.sheaf) 1)) :
    Function.Surjective ((I.closedFamilySectionRestriction H L.obj).app ⊤) := by
  let L' := (FiniteLocallyFreeSheaf.pullback g').obj L
  let M := (Scheme.Modules.pullback g').obj L.obj
  have hM : L'.obj = M := FiniteLocallyFreeSheaf.pullback_obj_obj g' L
  have h₁ : Subsingleton (Cohomology (L'.obj ⊗ I.sheaf) 1) := hM.symm ▸ h
  let η := (pullbackPushforwardAdjunction I.subschemeι).unit
  have hL : Function.Surjective ((η.app L'.obj).app ⊤) := by
    intro s
    obtain ⟨t, ht⟩ := I.surjective_pullbackSectionsLE_of_subsingleton_cohomology_one L' h₁ s
    rw [Scheme.Hom.pullbackSectionsLE_top, Scheme.Hom.pullbackSections_apply] at ht
    exact ⟨t, ht⟩
  have hη : Function.Surjective ((η.app M).app ⊤) :=
    (congrArg (fun A : P'.Modules ↦ Function.Surjective ((η.app A).app ⊤)) hM).mp hL
  rw [closedFamilySectionRestriction_def, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app]
  exact ((ConcreteCategory.bijective_of_isIso
    (((pushforwardComp I.subschemeι p').hom.app _).app ⊤)).surjective.comp
      (surjective_pushforward_map_app_top p' (η.app M) hη)).comp
      (ConcreteCategory.bijective_of_isIso
        (((pushforwardBaseChange H.toCommSq).app L.obj).app ⊤)).surjective

end AlgebraicGeometry.Scheme.IdealSheafData

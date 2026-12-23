/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Modules

/-!
# Sections of modules over the basic opens of a formal spectrum

Let `A` be an adic ring. The ring of functions on the basic open `D(f)` of `Spf A` is the completed
localisation `A_{f}`. This file regards the sections over `D(f)` of an `𝒪`-module on `Spf A` as a
module over `A_{f}`, and so over `A`, naturally in the module and compatibly with restriction.

## Main definitions

* `TauCeti.FormalScheme.Spf.basicOpenSectionsFunctor A f`: the sections over `D(f)`, as a functor
  to modules over `A_{f}`. It is left exact.
* `TauCeti.FormalScheme.Spf.basicOpenRes`: the restriction maps, semilinear along `A_{f} → A_{g}`.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. I, 10.1 and 10.10.
-/

public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace TauCeti.FormalScheme.Spf

open AdicRing

variable (A : Type u) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]

/-- The sections over the basic open `D(f)` of `Spf A`, as a functor from `𝒪`-modules to modules
over the completed localisation `A_{f}`, which is the ring of functions on `D(f)`
(`TauCeti.FormalScheme.Spf.basicOpenSectionsIso`). -/
@[expose] noncomputable def basicOpenSectionsFunctor (f : A) :
    (ofSpf A).Modules ⥤ ModuleCat.{u} (CompletedAway A f) :=
  Modules.sectionsFunctor (ofSpf A) (basicOpen f) ⋙ ModuleCat.restrictScalars
    (basicOpenSectionsIso (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1 f).inv.hom

variable {A}

/-! The underlying abelian group of `(basicOpenSectionsFunctor A f).obj F` is that of the sections
of `F` over `D(f)`, by definition of restriction of scalars. In the statements below,
`show ... from s` regards a section `s` as an element of the former, so that `A_{f}` acts on it. -/

/-- An element `r` of `A_{f}` acts on the sections over `D(f)` as the function `r'` on `D(f)` which
corresponds to it. -/
theorem basicOpenSectionsFunctor_smul (F : (ofSpf A).Modules) {f : A} {r : CompletedAway A f}
    {r' : (ofSpf A).presheaf.obj (op (basicOpen f))}
    (h : (basicOpenSectionsIso (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1 f).inv r =
      r') (s : (Modules.sectionsFunctor (ofSpf A) (basicOpen f)).obj F) :
    r • (show (basicOpenSectionsFunctor A f).obj F from s) = r' • s :=
  (ModuleCat.restrictScalars.smul_def' _ r s).trans (congrArg (· • s) h)

/-- An element `a` of `A` acts on the sections over `D(f)` as the restriction to `D(f)` of the
global function `a`. -/
theorem basicOpenSectionsFunctor_algebraMap_smul (F : (ofSpf A).Modules) (f a : A)
    (s : (Modules.sectionsFunctor (ofSpf A) (basicOpen f)).obj F) :
    algebraMap A (CompletedAway A f) a • (show (basicOpenSectionsFunctor A f).obj F from s) =
      ((ofSpf A).presheaf.map (homOfLE le_top).op ((topSectionsIso A).inv a) :
        (ofSpf A).presheaf.obj (op (basicOpen f))) • s :=
  basicOpenSectionsFunctor_smul F
    (ConcreteCategory.congr_hom (algebraMap_comp_basicOpenSectionsIso_inv f) a) s

/-- `A` acts on the sections over `D(f)` through `A → A_{f}`. -/
noncomputable instance moduleBasicOpenSections (F : (ofSpf A).Modules) (f : A) :
    Module A ((basicOpenSectionsFunctor A f).obj F) :=
  Module.compHom _ (algebraMap A (CompletedAway A f))

instance isScalarTower_basicOpenSections (F : (ofSpf A).Modules) (f : A) :
    IsScalarTower A (CompletedAway A f) ((basicOpenSectionsFunctor A f).obj F) :=
  .of_algebraMap_smul fun _ _ ↦ rfl

/-- On sections over `D(f)`, `basicOpenSectionsFunctor` is given by the same maps as
`TauCeti.FormalScheme.Modules.sectionsFunctor`. -/
theorem basicOpenSectionsFunctor_map_apply {F G : (ofSpf A).Modules} (φ : F ⟶ G) (f : A)
    (s : (basicOpenSectionsFunctor A f).obj F) :
    (basicOpenSectionsFunctor A f).map φ s =
      (Modules.sectionsFunctor (ofSpf A) (basicOpen f)).map φ s :=
  ModuleCat.restrictScalars.map_apply _ ((Modules.sectionsFunctor (ofSpf A) (basicOpen f)).map φ) s

/-- Taking sections over a basic open is left exact. -/
instance preservesFiniteLimits_basicOpenSectionsFunctor (f : A) :
    PreservesFiniteLimits (basicOpenSectionsFunctor A f) :=
  have : PreservesFiniteLimits (Modules.sectionsFunctor (ofSpf A) (basicOpen f)) :=
    Modules.preservesFiniteLimits_sectionsFunctor _
  -- instance search finds the limits preserved by restriction of scalars for a variable functor
  -- `F`, but not for `sectionsFunctor`, whose target it does not see as modules over a `CommRing`
  have h {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S)
      (F : (ofSpf A).Modules ⥤ ModuleCat.{u} S) [PreservesFiniteLimits F] :
      PreservesFiniteLimits (F ⋙ ModuleCat.restrictScalars.{u} g) := comp_preservesFiniteLimits _ _
  h _ (Modules.sectionsFunctor (ofSpf A) (basicOpen f))

/-- The restriction of the sections of an `𝒪`-module on `Spf A` from `D(f)` to `D(g) ⊆ D(f)`, as a
semilinear map along the restriction map `A_{f} → A_{g}` of completed localisations. -/
noncomputable def basicOpenRes (F : (ofSpf A).Modules) {f g : A} (h : basicOpen g ≤ basicOpen f) :
    (basicOpenSectionsFunctor A f).obj F →ₛₗ[(CompletedAway.restrict
      ((basicOpen_le_basicOpen_iff (IsAdicRing.ideal_spec A).2.1).mp h) :
        CompletedAway A f →+* CompletedAway A g)] (basicOpenSectionsFunctor A g).obj F where
  -- restriction of scalars does not change the underlying groups, so this is `res`
  toFun s := SheafOfModules.res F (U := basicOpen g) (V := basicOpen f) h s
  map_add' := map_add _
  map_smul' r s := by
    let e (f : A) :=
      basicOpenSectionsIso (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1 f
    have he : (e f).inv ≫ (Spf A).presheaf.map (homOfLE h).op =
        CommRingCat.ofHom (CompletedAway.restrict ((basicOpen_le_basicOpen_iff
          (IsAdicRing.ideal_spec A).2.1).mp h) : CompletedAway A f →+* CompletedAway A g) ≫
            (e g).inv :=
      (Iso.inv_comp_eq _).mpr <| ((Iso.eq_comp_inv _).mpr <| map_comp_basicOpenSectionsIso_hom
        (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1 h).trans (Category.assoc _ _ _)
    exact (congrArg (SheafOfModules.res F h) (basicOpenSectionsFunctor_smul F rfl s)).trans
      ((map_smulₛₗ (SheafOfModules.res F h) ((e f).inv r) s).trans (basicOpenSectionsFunctor_smul F
        (ConcreteCategory.congr_hom he r).symm (SheafOfModules.res F h s)).symm)

/-- The semilinear map `basicOpenRes` is the restriction of sections. -/
theorem basicOpenRes_apply (F : (ofSpf A).Modules) {f g : A} (h : basicOpen g ≤ basicOpen f)
    (s : (basicOpenSectionsFunctor A f).obj F) :
    basicOpenRes F h s = SheafOfModules.res F (U := basicOpen g) (V := basicOpen f) h s := (rfl)

end TauCeti.FormalScheme.Spf

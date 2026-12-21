/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Lifting comparisons of module-valued functors from semimodules

The equivalence from modules to semimodules lifts natural isomorphisms of the underlying
semimodule-valued functors. The lift acts by the same linear maps and preserves monoidality.
-/

public section

namespace CategoryTheory.Iso

universe w v u t

section Ring

variable {K : Type u} [Ring K] {C : Type v} [Category.{w} C]
  {F ω : C ⥤ ModuleCat.{t} K}
  (ι : F ⋙ ModuleCat.equivalenceSemimoduleCat.functor ≅
    ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor)

/-- The comparison `ι` of module-valued functors read in `ModuleCat K`: the isomorphism whose
image under the equivalence `ModuleCat.equivalenceSemimoduleCat` is `ι`
(`isoWhiskerRight_moduleFiberIsoOfIso`). Its components are those of `ι` on underlying linear
maps. -/
noncomputable def moduleFiberIsoOfIso :
    F ≅ ω :=
  (ModuleCat.equivalenceSemimoduleCat.fullyFaithfulFunctor.whiskeringRight C).preimageIso ι

/-- Read in `SemimoduleCat K`, `moduleFiberIsoOfIso ι` is `ι`. -/
theorem isoWhiskerRight_moduleFiberIsoOfIso :
    Functor.isoWhiskerRight (moduleFiberIsoOfIso ι) ModuleCat.equivalenceSemimoduleCat.functor =
      ι :=
  Iso.ext <|
    (ModuleCat.equivalenceSemimoduleCat.fullyFaithfulFunctor.whiskeringRight C).map_preimage
      (X := F) (Y := ω) ι.hom

/-- The components of `moduleFiberIsoOfIso ι` are those of `ι` on underlying linear maps. -/
@[simp]
theorem moduleFiberIsoOfIso_hom_app_hom (X : C) :
    ((moduleFiberIsoOfIso ι).hom.app X).hom = (ι.hom.app X).hom :=
  congrArg (fun α ↦ (α.hom.app X).hom) (isoWhiskerRight_moduleFiberIsoOfIso ι)

/-- The components of the inverse of `moduleFiberIsoOfIso ι` are those of the inverse of `ι` on
underlying linear maps. -/
@[simp]
theorem moduleFiberIsoOfIso_inv_app_hom (X : C) :
    ((moduleFiberIsoOfIso ι).inv.app X).hom = (ι.inv.app X).hom :=
  congrArg (fun α ↦ (α.inv.app X).hom) (isoWhiskerRight_moduleFiberIsoOfIso ι)

end Ring

section Monoidal

variable {K : Type u} [CommRing K] {C : Type v} [Category.{w} C]
  {F ω : C ⥤ ModuleCat.{u} K}
  (ι : F ⋙ ModuleCat.equivalenceSemimoduleCat.functor ≅
    ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor)
variable [MonoidalCategory C] [F.LaxMonoidal] [ω.LaxMonoidal]
  [hι : NatTrans.IsMonoidal ι.hom]

/-- The comparison of fibre functors read in `ModuleCat K` is monoidal, since `ι` is and the
equivalence `ModuleCat.equivalenceSemimoduleCat` is faithful and strong monoidal. -/
instance moduleFiberIsoOfIso_isMonoidal : NatTrans.IsMonoidal (moduleFiberIsoOfIso ι).hom := by
  have : NatTrans.IsMonoidal
      (Functor.whiskerRight (moduleFiberIsoOfIso ι).hom
        ModuleCat.equivalenceSemimoduleCat.functor) := by
    rw [← Functor.isoWhiskerRight_hom, isoWhiskerRight_moduleFiberIsoOfIso]
    exact hι
  exact NatTrans.IsMonoidal.of_whiskerRight _ ModuleCat.equivalenceSemimoduleCat.functor

end Monoidal

end CategoryTheory.Iso

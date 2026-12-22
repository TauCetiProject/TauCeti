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
(`isoWhiskerRight_preimageEquivalenceSemimoduleCat`). Its components are those of `ι` on
underlying linear maps. -/
noncomputable def preimageEquivalenceSemimoduleCat :
    F ≅ ω :=
  (ModuleCat.equivalenceSemimoduleCat.fullyFaithfulFunctor.whiskeringRight C).preimageIso ι

/-- Read in `SemimoduleCat K`, `preimageEquivalenceSemimoduleCat ι` is `ι`. -/
@[simp]
theorem isoWhiskerRight_preimageEquivalenceSemimoduleCat :
    Functor.isoWhiskerRight (preimageEquivalenceSemimoduleCat ι)
      ModuleCat.equivalenceSemimoduleCat.functor = ι :=
  Iso.ext <|
    (ModuleCat.equivalenceSemimoduleCat.fullyFaithfulFunctor.whiskeringRight C).map_preimage
      (X := F) (Y := ω) ι.hom

/-- `preimageEquivalenceSemimoduleCat` recovers an isomorphism of module-valued functors from its
image in `SemimoduleCat K`. -/
@[simp]
theorem preimageEquivalenceSemimoduleCat_isoWhiskerRight (β : F ≅ ω) :
    preimageEquivalenceSemimoduleCat
      (Functor.isoWhiskerRight β ModuleCat.equivalenceSemimoduleCat.functor) = β :=
  Iso.ext <|
    (ModuleCat.equivalenceSemimoduleCat.fullyFaithfulFunctor.whiskeringRight C).preimage_map
      (X := F) (Y := ω) β.hom

/-- The components of `preimageEquivalenceSemimoduleCat ι` are those of `ι` on underlying
linear maps. -/
@[simp]
theorem preimageEquivalenceSemimoduleCat_hom_app_hom (X : C) :
    ((preimageEquivalenceSemimoduleCat ι).hom.app X).hom = (ι.hom.app X).hom :=
  -- `ModuleCat.equivalenceSemimoduleCat.functor.map f` is `SemimoduleCat.ofHom f.hom` by
  -- definition, so whiskering keeps the linear maps of the components.
  congrArg (fun α ↦ (α.hom.app X).hom) (isoWhiskerRight_preimageEquivalenceSemimoduleCat ι)

/-- The components of the inverse of `preimageEquivalenceSemimoduleCat ι` are those of the
inverse of `ι` on underlying linear maps. -/
@[simp]
theorem preimageEquivalenceSemimoduleCat_inv_app_hom (X : C) :
    ((preimageEquivalenceSemimoduleCat ι).inv.app X).hom = (ι.inv.app X).hom :=
  -- As above, `ModuleCat.equivalenceSemimoduleCat.functor` keeps the underlying linear maps by
  -- definition.
  congrArg (fun α ↦ (α.inv.app X).hom) (isoWhiskerRight_preimageEquivalenceSemimoduleCat ι)

end Ring

section Monoidal

variable {K : Type u} [CommRing K] {C : Type v} [Category.{w} C]
  {F ω : C ⥤ ModuleCat.{u} K}
  (ι : F ⋙ ModuleCat.equivalenceSemimoduleCat.functor ≅
    ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor)
variable [MonoidalCategory C] [F.LaxMonoidal] [ω.LaxMonoidal]
  [hι : NatTrans.IsMonoidal ι.hom]

/-- The comparison `ι` read in `ModuleCat K` is monoidal, since `ι` is and the
equivalence `ModuleCat.equivalenceSemimoduleCat` is faithful and strong monoidal. -/
instance preimageEquivalenceSemimoduleCat_isMonoidal :
    NatTrans.IsMonoidal (preimageEquivalenceSemimoduleCat ι).hom := by
  have : NatTrans.IsMonoidal
      (Functor.whiskerRight (preimageEquivalenceSemimoduleCat ι).hom
        ModuleCat.equivalenceSemimoduleCat.functor) := by
    rw [← Functor.isoWhiskerRight_hom, isoWhiskerRight_preimageEquivalenceSemimoduleCat]
    exact hι
  exact NatTrans.IsMonoidal.of_whiskerRight _ ModuleCat.equivalenceSemimoduleCat.functor

end Monoidal

end CategoryTheory.Iso

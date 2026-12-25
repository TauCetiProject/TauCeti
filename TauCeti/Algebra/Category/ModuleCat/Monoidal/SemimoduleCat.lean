/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import TauCeti.Algebra.Category.ModuleCat.Basic
public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidality of comparisons lifted from semimodules

The equivalence from modules to semimodules lifts natural isomorphisms of the underlying
semimodule-valued functors (`CategoryTheory.Iso.preimageEquivalenceSemimoduleCat`). The lift of a
monoidal isomorphism is monoidal.
-/

public section

namespace CategoryTheory.Iso

universe w v u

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

end CategoryTheory.Iso

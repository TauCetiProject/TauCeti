/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.DerivedFunctor
import TauCeti.CategoryTheory.Functor.Derived.LeftDerived.Unique
import TauCeti.CategoryTheory.Functor.Derived.RightDerived.Unique

/-!
# Independence of derived functors from the model structure

Let `C` be a model category, and let `W` be another class of morphisms with the same localization
`L : C ⥤ H` as the weak equivalences, for instance the weak equivalences of a second model structure
on `C` with the same weak equivalences. The left derived functors of `G : C ⥤ H'` for `W` and for
the weak equivalences are then the same
(`CategoryTheory.Functor.isLeftDerivedFunctor_iff_of_isLocalization`), and any two of them are
isomorphic by a unique isomorphism compatible with the counits
(`CategoryTheory.Functor.existsUnique_iso_of_isLeftDerivedFunctor`). This file shows that the counit
of a left derived functor of `G` for `W` is invertible on the cofibrant objects of `C`, if `G`
inverts the weak equivalences between these. So a left derived functor for one model structure can
be computed with the cofibrant resolutions of another one with the same weak equivalences, if `G`
satisfies this hypothesis for the other one. The dual statements are about right derived functors
and fibrant objects.

## Main results

* `CategoryTheory.LocalizerMorphism.Derives.isIso_app_of_isLeftDerivedFunctor_of_isCofibrant`,
  `CategoryTheory.LocalizerMorphism.Derives.isIso_app_of_isRightDerivedFunctor_of_isFibrant`.
-/

public section

open HomotopicalAlgebra

namespace CategoryTheory.LocalizerMorphism.Derives

variable {C H H' : Type*} [Category* C] [Category* H] [Category* H'] [ModelCategory C]
  {L : C ⥤ H} {G : C ⥤ H'} [L.IsLocalization (weakEquivalences C)]

/-- Let `L` be a localization of the model category `C` both for a class of morphisms `W` and for
the weak equivalences, and let `G` invert the weak equivalences between cofibrant objects. If
`(LG, α)` is a left derived functor of `G` for `W`, then `α` is invertible on the cofibrant
objects. The class `W` can be the weak equivalences of another model structure on `C`. -/
theorem isIso_app_of_isLeftDerivedFunctor_of_isCofibrant
    (hG : (CofibrantObject.localizerMorphism C).Derives G) (W : MorphismProperty C)
    [L.IsLocalization W] {LG : H ⥤ H'} (α : L ⋙ LG ⟶ G)
    [LG.IsLeftDerivedFunctor α W] (X : C) [IsCofibrant X] : IsIso (α.app X) :=
  (hG.isLeftDerivedFunctor_iff_isIso_of_isCofibrant α).1
    ((Functor.isLeftDerivedFunctor_iff_of_isLocalization W _ α).1 ‹_›) X

/-- Let `L` be a localization of the model category `C` both for a class of morphisms `W` and for
the weak equivalences, and let `G` invert the weak equivalences between fibrant objects. If
`(RG, α)` is a right derived functor of `G` for `W`, then `α` is invertible on the fibrant
objects. The class `W` can be the weak equivalences of another model structure on `C`. -/
theorem isIso_app_of_isRightDerivedFunctor_of_isFibrant
    (hG : (FibrantObject.localizerMorphism C).Derives G) (W : MorphismProperty C)
    [L.IsLocalization W] {RG : H ⥤ H'} (α : G ⟶ L ⋙ RG)
    [RG.IsRightDerivedFunctor α W] (X : C) [IsFibrant X] : IsIso (α.app X) :=
  (hG.isRightDerivedFunctor_iff_isIso_of_isFibrant α).1
    ((Functor.isRightDerivedFunctor_iff_of_isLocalization W _ α).1 ‹_›) X

end CategoryTheory.LocalizerMorphism.Derives

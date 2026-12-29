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

Let `M₁` and `M₂` be two model structures on a category `C` with the same weak equivalences. The
left derived functors of `G : C ⥤ H'` for `M₁` and for `M₂` are then the same
(`CategoryTheory.Functor.isLeftDerivedFunctor_iff_of_isLocalization`), and any two of them are
isomorphic by a unique isomorphism compatible with the counits
(`CategoryTheory.Functor.existsUnique_iso_of_isLeftDerivedFunctor`). The two model structures have
different cofibrant objects in general. This file shows that the counit of a left derived functor
for `M₁` is invertible also on the cofibrant objects of `M₂`, if `G` inverts the weak equivalences
between these. So a derived functor can be computed with the resolutions of either model structure.
The dual statements are about right derived functors and fibrant objects.

## Main results

* `HomotopicalAlgebra.ModelCategory.isIso_app_of_isLeftDerivedFunctor_of_isCofibrant`,
  `HomotopicalAlgebra.ModelCategory.isIso_app_of_isRightDerivedFunctor_of_isFibrant`.
-/

public section

open CategoryTheory

namespace HomotopicalAlgebra.ModelCategory

variable {C H H' : Type*} [Category* C] [Category* H] [Category* H'] {L : C ⥤ H} {G : C ⥤ H'}

/-- Let `M₁` and `M₂` be model structures on `C` with the same weak equivalences, and let `G` invert
the weak equivalences between cofibrant objects of `M₂`. If `(LG, α)` is a left derived functor of
`G` for `M₁`, then `α` is invertible on the cofibrant objects of `M₂`. -/
theorem isIso_app_of_isLeftDerivedFunctor_of_isCofibrant (M₁ M₂ : ModelCategory C)
    (hW : (letI := M₁; weakEquivalences C) = (letI := M₂; weakEquivalences C))
    [L.IsLocalization (letI := M₁; weakEquivalences C)]
    (hG : letI := M₂; (CofibrantObject.localizerMorphism C).Derives G)
    {LG : H ⥤ H'} (α : L ⋙ LG ⟶ G) [LG.IsLeftDerivedFunctor α (letI := M₁; weakEquivalences C)]
    {X : C} (hX : letI := M₂; IsCofibrant X) : IsIso (α.app X) := by
  have hL : L.IsLocalization (letI := M₂; weakEquivalences C) := hW ▸ inferInstance
  have hα : LG.IsLeftDerivedFunctor α (letI := M₂; weakEquivalences C) :=
    (Functor.isLeftDerivedFunctor_iff_of_isLocalization _ _ α).1 ‹_›
  let _ := M₂
  exact (hG.isLeftDerivedFunctor_iff_isIso_of_isCofibrant α).1 hα X

/-- Let `M₁` and `M₂` be model structures on `C` with the same weak equivalences, and let `G` invert
the weak equivalences between fibrant objects of `M₂`. If `(RG, α)` is a right derived functor of
`G` for `M₁`, then `α` is invertible on the fibrant objects of `M₂`. -/
theorem isIso_app_of_isRightDerivedFunctor_of_isFibrant (M₁ M₂ : ModelCategory C)
    (hW : (letI := M₁; weakEquivalences C) = (letI := M₂; weakEquivalences C))
    [L.IsLocalization (letI := M₁; weakEquivalences C)]
    (hG : letI := M₂; (FibrantObject.localizerMorphism C).Derives G)
    {RG : H ⥤ H'} (α : G ⟶ L ⋙ RG) [RG.IsRightDerivedFunctor α (letI := M₁; weakEquivalences C)]
    {X : C} (hX : letI := M₂; IsFibrant X) : IsIso (α.app X) := by
  have hL : L.IsLocalization (letI := M₂; weakEquivalences C) := hW ▸ inferInstance
  have hα : RG.IsRightDerivedFunctor α (letI := M₂; weakEquivalences C) :=
    (Functor.isRightDerivedFunctor_iff_of_isLocalization _ _ α).1 ‹_›
  let _ := M₂
  exact (hG.isRightDerivedFunctor_iff_isIso_of_isFibrant α).1 hα X

end HomotopicalAlgebra.ModelCategory

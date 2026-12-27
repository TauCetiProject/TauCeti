/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.TotalDirectImage
public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic
import TauCeti.AlgebraicGeometry.Modules.Derived.BaseChange

/-!
# Extension of perfect objects from an open subscheme

Let `U` and `V` be opens covering a scheme `X`, and let `K` be an object of `D(𝒪_V)` that vanishes
on `V ⊓ U`. Its total direct image to `X` is `K` on `V` and zero on `U`. So it is perfect if and
only if `K` is (`AlgebraicGeometry.Scheme.Modules.isPerfect_totalDirectImage_obj_iff`). No
finiteness of `X` or of the two opens is needed.

In the construction of a perfect generator on a quasi-compact quasi-separated scheme, this extends
to `X` a perfect object on an affine open `V` that is supported on the complement of `U`.

## References

* [Stacks Project, Theorem 36.15.3](https://stacks.math.columbia.edu/tag/09IS)
-/

public section

open CategoryTheory Limits DerivedCategory
open scoped ZeroObject

universe w₁ w₂ w₃ u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w₁} X.Modules] {U V : X.Opens}
  [HasDerivedCategory.{w₂} V.toScheme.Modules] [HasDerivedCategory.{w₃} (V ⊓ U).toScheme.Modules]

/-- Let `U` and `V` cover `X`, and let `K ∈ D(𝒪_V)` vanish on `V ⊓ U`. Then the total direct image
of `K` to `X` is perfect if and only if `K` is perfect. -/
theorem isPerfect_totalDirectImage_obj_iff (hUV : U ⊔ V = ⊤)
    {K : DerivedCategory V.toScheme.Modules}
    (hK : IsZero ((X.homOfLE (inf_le_left : V ⊓ U ≤ V)).derivedRestrict.obj K)) :
    isPerfect X (V.ι.totalDirectImage.obj K) ↔ isPerfect V K := by
  let e := V.ι.totalDirectImageCompDerivedRestrictIso.app K
  let := HasDerivedCategory.standard U.toScheme.Modules
  refine ⟨fun h ↦ (isPerfect V).prop_of_iso e (isPerfect_derivedRestrict V.ι h), fun h ↦
    (isPerfect_iff_of_sup_eq_top hUV _).2 ⟨?_, ?_⟩⟩
  · exact (isPerfect U).prop_of_isZero
      ((V.isZero_derivedRestrict_totalDirectImage_obj_iff U K).2 hK)
  · exact (isPerfect V).prop_of_iso e.symm h

end AlgebraicGeometry.Scheme.Modules

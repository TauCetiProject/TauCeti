/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Basic
public import TauCeti.AlgebraicGeometry.Modules.Derived.ExtensionByZero.Basic
public import TauCeti.CategoryTheory.Triangulated.Compact.Basic
import TauCeti.AlgebraicGeometry.Modules.Derived.OpenImmersion
import TauCeti.CategoryTheory.Adjunction.Additive

/-!
# Extension by zero of objects compact relative to `D_QCoh`

Let `U` be an open of a scheme `X`, with derived categories whose morphisms lie in the universe
of `X`. If `G ∈ D(𝒪_U)` is such that, for every integer `n`, morphisms from `G⟦n⟧` into
`D_QCoh(𝒪_U)` commute with the coproducts of `D_QCoh(𝒪_U)`, then its extension by zero `j_! G` has
the same property relative to `D_QCoh(𝒪_X)`
(`AlgebraicGeometry.Scheme.Opens.compactAlong_derivedExtendByZero_obj`). The extension by zero
need not lie in `D_QCoh(𝒪_X)`; only its morphisms into `D_QCoh(𝒪_X)` are used. By the adjunction
`j_! ⊣ j^*`, these are the morphisms from `G` to the restriction, and restriction sends
`D_QCoh(𝒪_X)` into `D_QCoh(𝒪_U)` and preserves coproducts, being left adjoint to the total direct
image.

It is applied in `TauCeti.AlgebraicGeometry.Modules.Perfect.Compact` to prove that perfect objects
on a quasi-compact quasi-separated scheme are compact in `D_QCoh`.

## References

* [Stacks Project, Lemma 20.32.8](https://stacks.math.columbia.edu/tag/08BT), the derived
  adjunction between extension by zero and restriction.
-/

public section

open CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry.Coherent

universe u

namespace AlgebraicGeometry.Scheme.Opens

open Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{u} X.Modules] (U : X.Opens)
  [HasDerivedCategory.{u} U.toScheme.Modules]

/-- If, for every integer `n`, morphisms from `G⟦n⟧` into `D_QCoh(𝒪_U)` commute with coproducts,
the same holds for the extension by zero `j_! G` relative to `D_QCoh(𝒪_X)`. -/
theorem compactAlong_derivedExtendByZero_obj {G : DerivedCategory U.toScheme.Modules}
    (hG : compactAlong (DQCoh U).ι G) :
    compactAlong (DQCoh X).ι ((derivedExtendByZero U).obj G) := by
  -- Restriction to `U`, as a functor `D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_U)`, preserves coproducts.
  let R : (DQCoh X).FullSubcategory ⥤ (DQCoh U).FullSubcategory :=
    (DQCoh U).lift ((DQCoh X).ι ⋙ U.ι.derivedRestrict) fun K ↦ DQCoh.restrict U.ι K.property
  refine (compactAlong_iff _ _).2 fun n J ↦ ?_
  have : PreservesColimitsOfShape (Discrete J) U.ι.derivedRestrict :=
    U.ι.derivedRestrictAdjunction.leftAdjoint_preservesColimits.preservesColimitsOfShape
  -- By definition of `ObjectProperty.lift`, `R ⋙ (DQCoh U).ι` is `(DQCoh X).ι ⋙ j^*`.
  have : PreservesColimitsOfShape (Discrete J) (R ⋙ (DQCoh U).ι) :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete J) ((DQCoh X).ι ⋙ U.ι.derivedRestrict))
  have : PreservesColimitsOfShape (Discrete J) R :=
    preservesColimitsOfShape_of_reflects_of_preserves R (DQCoh U).ι
  have := (hG.shift n).preservesColimitsOfShape J
  have : PreservesColimitsOfShape (Discrete J)
      ((DQCoh X).ι ⋙ U.ι.derivedRestrict ⋙ preadditiveCoyoneda.obj (op (G⟦n⟧))) :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete J)
      (R ⋙ (DQCoh U).ι ⋙ preadditiveCoyoneda.obj (op (G⟦n⟧))))
  -- Morphisms from `(j_! G)⟦n⟧ ≅ j_! (G⟦n⟧)` to `M` are morphisms from `G⟦n⟧` to `M|_U`.
  exact preservesColimitsOfShape_of_natIso (Functor.isoWhiskerLeft (DQCoh X).ι
    ((derivedExtendByZeroAdjunction U).compPreadditiveCoyonedaObjIso (G⟦n⟧) ≪≫
      preadditiveCoyoneda.mapIso (((derivedExtendByZero U).commShiftIso n).app G).symm.op))

end AlgebraicGeometry.Scheme.Opens

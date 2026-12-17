/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic

/-!
# The augmentation of a quotient of a monoid algebra

Let `J` be a two-sided ideal of the monoid algebra `k[G]` contained in the augmentation ideal
`I_G`, the kernel of the coefficient sum `MonoidAlgebra.augmentation : k[G] → k`. The coefficient
sum then descends to an augmentation `k[G] ⧸ J → k`, which makes `k` a module over `k[G] ⧸ J`, and
its kernel `I_G ⧸ J` gives the presentation `0 → I_G ⧸ J → k[G] ⧸ J → k → 0` of that module.

## Main definitions

* `MonoidAlgebra.quotientAugmentation`: the augmentation `k[G] ⧸ J → k`.
* `MonoidAlgebra.quotientTrivial`: the trivial module `k` over `k[G] ⧸ J`.
* `MonoidAlgebra.quotientPresentation`: the short complex `0 → I_G ⧸ J → k[G] ⧸ J → k → 0`.

## Main results

* `MonoidAlgebra.quotientPresentation_shortExact`: the presentation is short exact.
-/

public section

open CategoryTheory

universe u

namespace MonoidAlgebra

variable {k G : Type u} [CommRing k] [Monoid G] (J : Ideal (MonoidAlgebra k G)) [J.IsTwoSided]

/-- The augmentation `k[G] ⧸ J → k` of the quotient by a two-sided ideal `J` contained in the
augmentation ideal, induced by the coefficient sum. -/
noncomputable def quotientAugmentation (hJ : J ≤ RingHom.ker (augmentation k G)) :
    MonoidAlgebra k G ⧸ J →+* k :=
  Ideal.Quotient.lift J (augmentation k G) fun _ ha ↦ hJ ha

variable (hJ : J ≤ RingHom.ker (augmentation k G))

/-- The augmentation of `k[G] ⧸ J` sends the class of `a` to the coefficient sum of `a`. -/
@[simp]
theorem quotientAugmentation_mk (a : MonoidAlgebra k G) :
    quotientAugmentation J hJ (Ideal.Quotient.mk J a) = augmentation k G a :=
  Ideal.Quotient.lift_mk _ _ _

/-- The augmentation of `k[G] ⧸ J` is surjective: `r` is the image of the class of `r • [1]`. -/
theorem quotientAugmentation_surjective : Function.Surjective (quotientAugmentation J hJ) :=
  fun r ↦ ⟨Ideal.Quotient.mk J (single 1 r),
    (quotientAugmentation_mk J hJ _).trans (augmentation_single _ _ _)⟩

/-- The trivial module `k` over `k[G] ⧸ J`, on which the class of `a` acts by its coefficient sum.
-/
noncomputable abbrev quotientTrivial : ModuleCat.{u} (MonoidAlgebra k G ⧸ J) :=
  (ModuleCat.restrictScalars (quotientAugmentation J hJ)).obj (ModuleCat.of k k)

/-- The augmentation `k[G] ⧸ J → k`, as a map of modules over `k[G] ⧸ J`. -/
noncomputable def quotientAugmentationLinearMap :
    (MonoidAlgebra k G ⧸ J) →ₗ[MonoidAlgebra k G ⧸ J] quotientTrivial J hJ where
  toFun := quotientAugmentation J hJ
  map_add' := map_add _
  map_smul' a b := by
    rw [smul_eq_mul, map_mul, RingHom.id_apply]
    exact (ModuleCat.restrictScalars.smul_def' (M := ModuleCat.of k k) _ a _).symm

/-- The augmentation of `k[G] ⧸ J`, as a linear map, is `MonoidAlgebra.quotientAugmentation`. -/
@[simp]
theorem quotientAugmentationLinearMap_apply (a : MonoidAlgebra k G ⧸ J) :
    quotientAugmentationLinearMap J hJ a = quotientAugmentation J hJ a :=
  (rfl)

/-- The presentation `0 → I_G ⧸ J → k[G] ⧸ J → k → 0` of the trivial module over `k[G] ⧸ J`; its
first term is the kernel of the augmentation. -/
noncomputable abbrev quotientPresentation : ShortComplex (ModuleCat.{u} (MonoidAlgebra k G ⧸ J)) :=
  (quotientAugmentationLinearMap J hJ).shortComplexKer

/-- The presentation `0 → I_G ⧸ J → k[G] ⧸ J → k → 0` is short exact. -/
theorem quotientPresentation_shortExact : (quotientPresentation J hJ).ShortExact :=
  LinearMap.shortExact_shortComplexKer (f := quotientAugmentationLinearMap J hJ)
    (quotientAugmentation_surjective J hJ)

end MonoidAlgebra

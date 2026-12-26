/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Immersion
public import TauCeti.AlgebraicGeometry.Stack.Representable.Descent
import TauCeti.AlgebraicGeometry.Descent.Immersion

/-!
# Fppf descent of immersions of stacks

Let `g : Y' ⟶ Y` be a morphism of stacks in groupoids over schemes which is fppf-locally essentially
surjective: every object of `Y` lifts to `Y'` after pullback along the arrows of an fppf covering.
A morphism `f : X ⟶ Y` is an immersion, an open immersion or a closed immersion exactly when its
base change `Y' ×_Y X ⟶ Y'` is. In other words these properties are fppf-local on the target.

This is the descent of representable properties of fully faithful morphisms
(`twoFiberProduct.representableProperty_presheaf_of_fst`), applied to the three kinds of immersions
of schemes, which satisfy fppf descent.

## Main results

In the namespace `TauCeti.AlgebraicGeometry.StackInGroupoids`:

* `twoFiberProduct.isImmersion_fst_iff`, `twoFiberProduct.isOpenImmersion_fst_iff`,
  `twoFiberProduct.isClosedImmersion_fst_iff`: fppf locality on the target of the three kinds of
  immersions.

## References

* [Stacks Project, Section 100.9](https://stacks.math.columbia.edu/tag/04YK)
-/

public section

open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct

open _root_.AlgebraicGeometry

universe u

variable {X Y Y' : StackInGroupoids.{u}} (g : Hom Y' Y) (f : Hom X Y)
  [g.IsLocallyEssSurj Scheme.fppfTopology]

/-- **Being an immersion is fppf-local on the target.** If `g : Y' ⟶ Y` is fppf-locally essentially
surjective, then `f : X ⟶ Y` is an immersion exactly when `Y' ×_Y X ⟶ Y'` is. -/
theorem isImmersion_fst_iff :
    Hom.IsImmersion (X := twoFiberProduct g f) (Stack.twoFiberProduct.fst.{u + 1, u} g f) ↔
      f.IsImmersion :=
  ⟨fun h ↦ (Hom.isImmersion_iff_representableProperty f).2 <|
    representableProperty_presheaf_of_fst g (Q := @IsImmersion)
      (fun _ _ _ (_ : IsImmersion _) ↦ ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩)
      h.isFiberwiseFullyFaithful ((Hom.isImmersion_iff_representableProperty _).1 h),
    isImmersion_fst g f⟩

/-- **Being an open immersion is fppf-local on the target.** If `g : Y' ⟶ Y` is fppf-locally
essentially surjective, then `f : X ⟶ Y` is an open immersion exactly when `Y' ×_Y X ⟶ Y'` is. -/
theorem isOpenImmersion_fst_iff :
    Hom.IsOpenImmersion (X := twoFiberProduct g f) (Stack.twoFiberProduct.fst.{u + 1, u} g f) ↔
      f.IsOpenImmersion :=
  ⟨fun h ↦ (Hom.isOpenImmersion_iff_representableProperty f).2 <|
    representableProperty_presheaf_of_fst g (Q := @IsOpenImmersion)
      (fun _ _ _ (_ : IsOpenImmersion _) ↦ ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩)
      h.isImmersion.isFiberwiseFullyFaithful
        ((Hom.isOpenImmersion_iff_representableProperty _).1 h),
    isOpenImmersion_fst g f⟩

/-- **Being a closed immersion is fppf-local on the target.** If `g : Y' ⟶ Y` is fppf-locally
essentially surjective, then `f : X ⟶ Y` is a closed immersion exactly when `Y' ×_Y X ⟶ Y'` is. -/
theorem isClosedImmersion_fst_iff :
    Hom.IsClosedImmersion (X := twoFiberProduct g f) (Stack.twoFiberProduct.fst.{u + 1, u} g f) ↔
      f.IsClosedImmersion :=
  ⟨fun h ↦ (Hom.isClosedImmersion_iff_representableProperty f).2 <|
    representableProperty_presheaf_of_fst g (Q := @IsClosedImmersion)
      (fun _ _ _ (_ : IsClosedImmersion _) ↦ ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩)
      h.isImmersion.isFiberwiseFullyFaithful
        ((Hom.isClosedImmersion_iff_representableProperty _).1 h),
    isClosedImmersion_fst g f⟩

end TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct

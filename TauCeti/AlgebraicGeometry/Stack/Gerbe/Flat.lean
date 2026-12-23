/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Gerbe.Over
public import TauCeti.AlgebraicGeometry.Stack.LocallyEssSurj

/-!
# Descent of gerbes along flat surjections of stacks

Let `g : Y' ⟶ Y` be a morphism of stacks in groupoids over schemes which is representable by
algebraic spaces, flat and locally of finite presentation, and surjective on points. Then a morphism
`f : X ⟶ Y` is a gerbe exactly when its base change along `g` is. This is the case of Stacks,
Lemma 101.28.5 where `g` is representable by algebraic spaces.

Such a `g` is fppf-locally essentially surjective
(`TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isLocallyEssSurj_of_flat_of_surjective`), and
gerbes descend along locally essentially surjective morphisms.

## Main results

* `TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct.isGerbeOver_fst_iff_of_flat`,
  `TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct.isGerbeOver_snd_iff_of_flat`: for
  such a `g`, a morphism `f : X ⟶ Y` is a gerbe exactly when `Y' ×_Y X ⟶ Y'`, respectively
  `X ×_Y Y' ⟶ Y'`, is.

## References

* Stacks Project, Morphisms of Stacks, Lemma 101.28.5, and Lemma 101.27.13 for the lifts
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

open _root_.AlgebraicGeometry SchPseudofunctor

universe u

variable {X Y Y' : StackInGroupoids.{u}}

namespace twoFiberProduct

/-- **Descent of gerbes along flat surjections** (the case of Stacks, Lemma 101.28.5 where `g` is
representable by algebraic spaces). Let `g : Y' ⟶ Y` be representable by algebraic spaces, flat and
locally of finite presentation, and surjective on points. Then `f : X ⟶ Y` is a gerbe exactly when
its base change `Y' ×_Y X ⟶ Y'` is. -/
theorem isGerbeOver_fst_iff_of_flat (g : Hom Y' Y)
    (hg : RepresentableProperty (Spaces.EtaleLocal (@Flat ⊓ @LocallyOfFinitePresentation)) g)
    (hs : Function.Surjective (pointSetMap g)) (f : Hom X Y) :
    Hom.IsGerbeOver (X := twoFiberProduct g f) (Stack.twoFiberProduct.fst.{u + 1, u} g f) ↔
      f.IsGerbeOver :=
  have := g.isLocallyEssSurj_of_flat_of_surjective hg hs
  ⟨isGerbeOver_of_fst g f, isGerbeOver_fst g f⟩

/-- **Descent of gerbes along flat surjections** (the case of Stacks, Lemma 101.28.5 where `g` is
representable by algebraic spaces), stated for the second projection. Let `g : Y' ⟶ Y` be
representable by algebraic spaces, flat and locally of finite presentation, and surjective on
points. Then `f : X ⟶ Y` is a gerbe exactly when its base change `X ×_Y Y' ⟶ Y'` is. -/
theorem isGerbeOver_snd_iff_of_flat (g : Hom Y' Y)
    (hg : RepresentableProperty (Spaces.EtaleLocal (@Flat ⊓ @LocallyOfFinitePresentation)) g)
    (hs : Function.Surjective (pointSetMap g)) (f : Hom X Y) :
    Hom.IsGerbeOver (X := twoFiberProduct f g) (Stack.twoFiberProduct.snd.{u + 1, u} f g) ↔
      f.IsGerbeOver :=
  have := g.isLocallyEssSurj_of_flat_of_surjective hg hs
  ⟨isGerbeOver_of_snd f g, isGerbeOver_snd f g⟩

end twoFiberProduct

end TauCeti.AlgebraicGeometry.StackInGroupoids

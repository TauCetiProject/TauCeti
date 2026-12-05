/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.LocalIsomorphisms
public import TauCeti.CategoryTheory.Sites.Descent.Stackification.OfPseudofunctor.Universal

/-!
# The Isom sheaves of the associated stack

For objects `M` and `N` of the fibre over `U` of a pseudofunctor `F`, the sheaf of isomorphisms
between their images in the associated stack of `F` is the sheafification, on the slice site, of the
presheaf of isomorphisms `Isom(M, N)`. This is the analogue for isomorphisms of
`stackificationOfPseudofunctorPresheafHomIso`.

## Main declarations

* `TauCeti.Stack.stackificationOfPseudofunctorIsomIso`: the comparison isomorphism.

## References

* [Stacks Project, Lemma 02ZN](https://stacks.math.columbia.edu/tag/02ZN)
* [Stacks Project, Lemma 04W9](https://stacks.math.columbia.edu/tag/04W9)
-/

public section

noncomputable section

universe w v' u' v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor

namespace TauCeti.Stack

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [HasPullbacks C]
  [∀ U : C, HasSheafify (J.over U) (Type (max w v'))]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type (max w v'))]
  (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max w v', max (w + 1) u v v' u'}) {U : C}
  (M N : F.obj (.mk (op U)))

/-- The presheaf of isomorphisms between the images of two objects in the associated stack is the
sheafification, on the slice site, of their original presheaf of isomorphisms. -/
def stackificationOfPseudofunctorIsomIso :
    sheafify (J.over U) (F.isomSubfunctor M N).toFunctor ≅
      ((stackificationOfPseudofunctor.{w} J F).isomSubfunctor
        (((toStackificationOfPseudofunctor.{w, v', u'} J F).app (.mk (op U))).toFunctor.obj M)
        (((toStackificationOfPseudofunctor.{w, v', u'} J F).app
          (.mk (op U))).toFunctor.obj N)).toFunctor :=
  (toStackificationOfPseudofunctor.{w, v', u'} J F).sheafifyIsomIso M N J

/-- The comparison of Isom presheaves sends the sheafification of a local isomorphism to its image
under the unit of the associated stack. -/
@[reassoc (attr := simp)]
lemma toSheafify_stackificationOfPseudofunctorIsomIso_hom :
    toSheafify (J.over U) (F.isomSubfunctor M N).toFunctor ≫
      (stackificationOfPseudofunctorIsomIso.{w, v', u'} J F M N).hom =
        (toStackificationOfPseudofunctor.{w, v', u'} J F).isomMap M N :=
  (toStackificationOfPseudofunctor.{w, v', u'} J F).toSheafify_sheafifyIsomIso_hom M N J

end TauCeti.Stack

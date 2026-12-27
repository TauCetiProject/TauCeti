/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Evaluation
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Cocone.Representable
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Isom

import TauCeti.CategoryTheory.Bicategory.Adjunction.Precomp

/-!
# Morphisms from a stack with a presentation

Let `J` be a Grothendieck topology on a category `C` with pullbacks, `G = (P, R, s, t, e, c, i)` a
groupoid object in presheaves of sets on `C` whose pseudofunctor is a prestack, and
`p : [P/R] ⟶ X` a strong transformation from the quotient stack which is an equivalence on fibres,
that is, a presentation of `X`. By the universal property of the quotient stack, strong
transformations from `X` to a stack `H` are the same as cocones under `G` with values in `H`. If `P`
and `R` are represented by objects `U` and `V` of `C`, they are the same as descent data: objects
`M` of `H(U)` with an isomorphism `s^* M ≅ t^* M` in `H(V)` which satisfies the cocycle condition.
The object `M` is the value of the strong transformation at the object of `X(U)` given by
`U ⟶ [U/V] ⟶ X`.

This applies to a stack in groupoids `X` and a strong transformation `h : P ⟶ X` through which every
object of `X` factors locally, with `R = P ×_X P`: strong transformations `X ⟶ H` satisfy descent
along `h`.

For the stack `H` of quasi-coherent modules, these are Stacks, Proposition 96.14.3 (06WT), and
descent of quasi-coherent modules along a covering of a stack.

## Main declarations

* `TauCeti.Stack.quotient.presentationCoconeEquivalence J p H`: strong transformations `X ⟶ H` are
  cocones under `G`.
* `TauCeti.Stack.quotient.presentationDescentDatumEquivalence J p hP hR H`: strong transformations
  `X ⟶ H` are objects of `H(U)` with descent data. The underlying object is identified by
  `TauCeti.Stack.quotient.presentationDescentDatumEquivalence_functor_comp_forget`.
* `TauCeti.Stack.quotient.isomCoconeEquivalence J h H` and
  `TauCeti.Stack.quotient.isomDescentDatumEquivalence J h hP hR H`: the same for the groupoid
  `P ×_X P ⇉ P` of a locally essentially surjective `h : P ⟶ X`.

## References

* [Stacks Project, Lemma 78.23.2](https://stacks.math.columbia.edu/tag/044U)
* [Stacks Project, Lemma 94.16.2](https://stacks.math.columbia.edu/tag/04T5)
* [Stacks Project, Proposition 96.14.3](https://stacks.math.columbia.edu/tag/06WT)
-/

public noncomputable section

universe w v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans
open TauCeti.CategoryTheory TauCeti.CategoryTheory.GroupoidObject

namespace TauCeti.Stack.quotient

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [HasPullbacks C]

section Presentation

section Cocone

variable {G : GroupoidObject.{w} C} [(toPseudofunctor.{max (w + 1) u v} G).IsPrestack J]
  {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max (w + 1) u v}} (p : quotient J G ⟶ X)
  [∀ T, (p.app T).toFunctor.IsEquivalence]
  (H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max (w + 1) u v}) [H.IsStack J]

/-- **Strong transformations from a stack with a presentation** `X ≃ [P/R]` to a stack `H` are
cocones under the groupoid `(P, R)` with values in `H`. -/
def presentationCoconeEquivalence : (X ⟶ H) ≌ Cocone.{max (w + 1) u v} G H :=
  (p.equivalenceOfIsEquivalence.precompEquivalence H).trans (coconeEquivalence J G H)

/-- The functor of `presentationCoconeEquivalence` sends a strong transformation `X ⟶ H` to the
cocone of its restriction to the prestack of `G`. -/
@[simp]
lemma presentationCoconeEquivalence_functor :
    (presentationCoconeEquivalence J p H).functor =
      precomp H p ⋙ precomp H (unit J G) ⋙ Cocone.ofStrongTransFunctor G H :=
  congrArg (precomp H p ⋙ ·) (coconeEquivalence_functor J)

end Cocone

section DescentDatum

variable {G : GroupoidObject.{v} C} [(toPseudofunctor.{max (v + 1) u} G).IsPrestack J]
  {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max (v + 1) u}} (p : quotient J G ⟶ X)
  [∀ T, (p.app T).toFunctor.IsEquivalence] {U V : C}
  (hP : G.X.RepresentableBy U) (hR : G.R.RepresentableBy V)
  (H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max (v + 1) u}) [H.IsStack J]

/-- **Strong transformations from a stack with a presentation are descent data**: if the groupoid
`(P, R)` is represented by objects `U` and `V`, strong transformations from `X ≃ [P/R]` to a stack
`H` are objects of `H(U)` with descent data. -/
def presentationDescentDatumEquivalence : (X ⟶ H) ≌ DescentDatum hP hR H :=
  (presentationCoconeEquivalence J p H).trans
    (Cocone.toDescentDatum.{max (v + 1) u} hP hR H).asEquivalence

/-- The functor of `presentationDescentDatumEquivalence` sends a strong transformation to the
descent datum of its cocone. -/
lemma presentationDescentDatumEquivalence_functor :
    (presentationDescentDatumEquivalence J p hP hR H).functor =
      (presentationCoconeEquivalence J p H).functor ⋙
        Cocone.toDescentDatum.{max (v + 1) u} hP hR H :=
  (rfl)

/-- The object of `H(U)` underlying the descent datum of a strong transformation `η : X ⟶ H` is the
value of `η` at the object of `X(U)` given by `U ⟶ [U/V] ≃ X`, and the morphism underlying the image
of a modification is its component at this object. -/
lemma presentationDescentDatumEquivalence_functor_comp_forget :
    (presentationDescentDatumEquivalence J p hP hR H).functor ⋙ DescentDatum.forget hP hR H =
      StrongTrans.evaluation H (((π J G ≫ p).app (.mk (op U))).toFunctor.obj
        ((ofPresheaf.objEquiv.{max (v + 1) u} (op U)).symm (hP.homEquiv (𝟙 U)))) := by
  rw [presentationDescentDatumEquivalence_functor, presentationCoconeEquivalence_functor, π_def]
  -- The cocone of `h` has the underlying strong transformation `ofObjects G ≫ h`, and the descent
  -- datum of a cocone has its value at the universal section as underlying object, by definition.
  have h : Cocone.ofStrongTransFunctor G H ⋙ Cocone.toDescentDatum.{max (v + 1) u} hP hR H ⋙
      DescentDatum.forget hP hR H =
        StrongTrans.evaluation H (((ofObjects.{max (v + 1) u} G).app (.mk (op U))).toFunctor.obj
          ((ofPresheaf.objEquiv.{max (v + 1) u} (op U)).symm (hP.homEquiv (𝟙 U)))) :=
    rfl
  -- Precomposition with `unit` and then with `p` applies them to the object of the evaluation. The
  -- components of `(ofObjects G ≫ unit) ≫ p` are the composites of the components by definition.
  exact (congrArg (precomp H p ⋙ precomp H (unit J G) ⋙ ·) h).trans <|
    (congrArg (precomp H p ⋙ ·) (StrongTrans.precomp_comp_evaluation _ _ _)).trans <|
      StrongTrans.precomp_comp_evaluation _ p _

end DescentDatum

end Presentation

section Isom

section Cocone

variable {P : Cᵒᵖ ⥤ Type w} {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max (w + 1) u v}} [X.IsStack J]
  [∀ U : LocallyDiscrete Cᵒᵖ, IsGroupoid (X.obj U)] (h : ofPresheaf.{max (w + 1) u v} P ⟶ X)
  [(quotient J (isom h)).IsStack J] [h.IsLocallyEssSurj J]
  (H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max (w + 1) u v}) [H.IsStack J]

/-- **Descent of strong transformations along a covering of a stack**: if every object of `X` comes
locally from a section of `P` along `h : P ⟶ X`, strong transformations from `X` to a stack `H` are
cocones under the groupoid `P ×_X P ⇉ P` with values in `H`. -/
def isomCoconeEquivalence : (X ⟶ H) ≌ Cocone.{max (w + 1) u v} (isom h) H :=
  presentationCoconeEquivalence J (isomDesc J h) H

/-- The functor of `isomCoconeEquivalence` sends a strong transformation `X ⟶ H` to the cocone of
its restriction to the prestack of `P ×_X P ⇉ P`. -/
@[simp]
lemma isomCoconeEquivalence_functor :
    (isomCoconeEquivalence J h H).functor =
      precomp H (isomDesc J h) ⋙ precomp H (unit J (isom h)) ⋙
        Cocone.ofStrongTransFunctor (isom h) H :=
  presentationCoconeEquivalence_functor J (isomDesc J h) H

end Cocone

section DescentDatum

variable {P : Cᵒᵖ ⥤ Type v} {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max (v + 1) u}} [X.IsStack J]
  [∀ U : LocallyDiscrete Cᵒᵖ, IsGroupoid (X.obj U)] (h : ofPresheaf.{max (v + 1) u} P ⟶ X)
  [(quotient J (isom h)).IsStack J] [h.IsLocallyEssSurj J] {U V : C}
  (hP : (isom h).X.RepresentableBy U) (hR : (isom h).R.RepresentableBy V)
  (H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max (v + 1) u}) [H.IsStack J]

/-- If every object of `X` comes locally from a section of `P` along `h : P ⟶ X`, and `P` and
`P ×_X P` are represented by objects `U` and `V`, strong transformations from `X` to a stack `H` are
objects of `H(U)` with descent data. -/
def isomDescentDatumEquivalence : (X ⟶ H) ≌ DescentDatum hP hR H :=
  presentationDescentDatumEquivalence J (isomDesc J h) hP hR H

/-- The functor of `isomDescentDatumEquivalence` sends a strong transformation to the descent datum
of its cocone. -/
lemma isomDescentDatumEquivalence_functor :
    (isomDescentDatumEquivalence J h hP hR H).functor =
      (isomCoconeEquivalence J h H).functor ⋙
        Cocone.toDescentDatum.{max (v + 1) u} hP hR H :=
  presentationDescentDatumEquivalence_functor J (isomDesc J h) hP hR H

/-- The object of `H(U)` underlying the descent datum of a strong transformation `η : X ⟶ H` is the
value of `η` at the image of the universal section of `P` under `P ⟶ [P/R] ⟶ X`, where `R` is
`P ×_X P`. -/
lemma isomDescentDatumEquivalence_functor_comp_forget :
    (isomDescentDatumEquivalence J h hP hR H).functor ⋙ DescentDatum.forget hP hR H =
      StrongTrans.evaluation H (((π J (isom h) ≫ isomDesc J h).app (.mk (op U))).toFunctor.obj
        ((ofPresheaf.objEquiv.{max (v + 1) u} (op U)).symm (hP.homEquiv (𝟙 U)))) :=
  presentationDescentDatumEquivalence_functor_comp_forget J (isomDesc J h) hP hR H

end DescentDatum

end Isom

end TauCeti.Stack.quotient

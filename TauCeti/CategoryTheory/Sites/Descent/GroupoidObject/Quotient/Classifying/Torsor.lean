/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Classifying
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Torsor

/-!
# The classifying stack is the stack of torsors

Let `G` be a sheaf of groups on a site `(C, J)` with pullbacks, where `C : Type u` has morphisms in
`Type v` and `G` has values in `Type (max u v w)`. The classifying stack `BG = [pt/G]`
(`TauCeti.Stack.classifying J G`) is equivalent to the stack of `G`-torsors
`CategoryTheory.Sheaf.torsorPseudofunctor G`. This is the case of the trivial action on the terminal
sheaf of the comparison of quotient stacks with torsors with an equivariant map
(`TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Torsor`), because a torsor has a
unique equivariant map to the terminal sheaf.

## Main declarations

* `TauCeti.Stack.classifying.toTorsor J G`: the comparison of `BG` with `G`-torsors.
* `TauCeti.Stack.classifying.unitCompToTorsorIso J G`: its restriction to the action groupoid, and
  `TauCeti.Stack.classifying.toTorsorObjTrivialIso J G U`: it sends the trivial torsor over `U` to
  the trivial torsor under `G.over U`.
* `TauCeti.Stack.classifying.torsorEquivalence J G`: the equivalence of `BG` with `G`-torsors.

## References

* [Stacks Project, Lemma 95.15.4](https://stacks.math.columbia.edu/tag/0CQJ)
-/

public noncomputable section

universe w v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.Stack.classifying

open CategoryTheory.Sheaf CategoryTheory.Sheaf.MulActionSheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [HasPullbacks C]
  (G : Sheaf J GrpCat.{max u v w})

/-- The comparison of the classifying stack `BG = [pt/G]` with the stack of `G`-torsors: the
comparison of the quotient stack with torsors with a map to the point, followed by forgetting
the map. -/
def toTorsor : classifying J G ⟶ torsorPseudofunctor G :=
  quotient.toTorsorWithMap J (point G) ≫ torsorWithMapForget (point G)

/-- The comparison `toTorsor` is the comparison of the quotient stack with torsors with a map to the
point, followed by forgetting the map. Its values on the image of the action groupoid are given by
`unitCompToTorsorIso`. -/
lemma toTorsor_def : toTorsor J G =
    quotient.toTorsorWithMap J (point G) ≫ torsorWithMapForget (point G) :=
  (rfl)

/-- The comparison of `BG` with torsors restricts, on the prestack of the action groupoid of the
point, to `MulActionSheaf.toTorsorWithMap` followed by forgetting the map. -/
def unitCompToTorsorIso : quotient.unit J (point G).actionGroupoid ≫ toTorsor J G ≅
    MulActionSheaf.toTorsorWithMap (point G) ≫ torsorWithMapForget (point G) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (quotient.unitCompToTorsorWithMapIso J (point G)) _

/-- The comparison of `BG` with torsors sends the trivial torsor `classifying.trivial J G U`, the
image of the point over `U`, to the trivial torsor under `G.over U`. -/
def toTorsorObjTrivialIso (U : C) :
    ((toTorsor J G).app (.mk (op U))).toFunctor.obj (trivial J G U) ≅ Torsor.trivial (G.over U) :=
  (Cat.Hom.toNatIso (StrongTrans.isoApp (unitCompToTorsorIso J G) (.mk (op U)))).app
    (pointObj J G U)

/-- The comparison of `BG` with torsors is an equivalence on fibres, for sheaves with values in
`Type (max u v w)`. -/
instance isEquivalence_toTorsor_app (a : LocallyDiscrete Cᵒᵖ) :
    ((toTorsor J G).app a).toFunctor.IsEquivalence :=
  have : ((torsorWithMapForget (point G)).app a).toFunctor.IsEquivalence :=
    inferInstanceAs (TorsorWithMap.toTorsor (point G) a.as.unop).IsEquivalence
  StrongTrans.isEquivalence_comp_app _ _ a

/-- **The classifying stack is the stack of torsors**: for a sheaf of groups `G` with values in
`Type (max u v w)`, the classifying stack `BG = [pt/G]` is equivalent to the stack of `G`-torsors
`CategoryTheory.Sheaf.torsorPseudofunctor G`. This is the site-theoretic analogue of Stacks, Lemma
95.15.4 (0CQJ), which is for group algebraic spaces. -/
def torsorEquivalence : Bicategory.Equivalence (classifying J G) (torsorPseudofunctor G) :=
  (toTorsor J G).equivalenceOfIsEquivalence

/-- The equivalence `torsorEquivalence` is given by `toTorsor`. -/
@[simp]
lemma torsorEquivalence_hom : (torsorEquivalence J G).hom = toTorsor J G :=
  (rfl)

end TauCeti.Stack.classifying

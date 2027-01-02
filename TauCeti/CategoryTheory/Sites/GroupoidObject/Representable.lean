/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.GroupoidObject
public import TauCeti.CategoryTheory.Yoneda

/-!
# Groupoid objects represented by objects of the category

Let `G = (X, R, s, t, e, c, i)` be a groupoid object in presheaves of sets on a category `C`, and
suppose that `X` and `R` are represented by objects `U` and `V` of `C`. By the Yoneda lemma the
source and the target are then morphisms `s t : V ⟶ U`, and composition is a law on the pairs of
morphisms `f g : T ⟶ V` with `t ∘ f = s ∘ g`. For schemes this is the description of a groupoid
scheme by its structure morphisms (Stacks, Definition 39.13.1 (0231)).

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.sourceHom` and
  `TauCeti.CategoryTheory.GroupoidObject.targetHom`: the source and the target, as morphisms
  `V ⟶ U`.
* `TauCeti.CategoryTheory.GroupoidObject.compHom`: the composition, on composable morphisms to `V`.

## References

* [Stacks Project, Definition 39.13.1](https://stacks.math.columbia.edu/tag/0231)
-/

public section

universe w v u

open CategoryTheory

namespace TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C] {G : GroupoidObject.{w} C} {U V : C}
  (hX : G.X.RepresentableBy U) (hR : G.R.RepresentableBy V)

/-- The source, as a morphism between the objects representing the arrows and the objects of `G`. -/
def sourceHom : V ⟶ U :=
  hR.homOfNatTrans hX G.s

/-- The target, as a morphism between the objects representing the arrows and the objects of `G`. -/
def targetHom : V ⟶ U :=
  hR.homOfNatTrans hX G.t

/-- Composition with `sourceHom` gives the source of an arrow. -/
@[simp]
lemma homEquiv_comp_sourceHom {T : C} (f : T ⟶ V) :
    hX.homEquiv (f ≫ sourceHom hX hR) = G.s.app _ (hR.homEquiv f) :=
  hR.homEquiv_comp_homOfNatTrans hX G.s f

/-- Composition with `targetHom` gives the target of an arrow. -/
@[simp]
lemma homEquiv_comp_targetHom {T : C} (f : T ⟶ V) :
    hX.homEquiv (f ≫ targetHom hX hR) = G.t.app _ (hR.homEquiv f) :=
  hR.homEquiv_comp_homOfNatTrans hX G.t f

/-- `sourceHom` classifies the source of the universal arrow. -/
@[simp]
lemma homEquiv_sourceHom : hX.homEquiv (sourceHom hX hR) = G.s.app _ (hR.homEquiv (𝟙 V)) :=
  hR.homEquiv_homOfNatTrans hX G.s

/-- `targetHom` classifies the target of the universal arrow. -/
@[simp]
lemma homEquiv_targetHom : hX.homEquiv (targetHom hX hR) = G.t.app _ (hR.homEquiv (𝟙 V)) :=
  hR.homEquiv_homOfNatTrans hX G.t

/-- Morphisms `f g : T ⟶ V` are composable if and only if the arrows which they classify are. -/
lemma comp_targetHom_eq_comp_sourceHom_iff {T : C} (f g : T ⟶ V) :
    f ≫ targetHom hX hR = g ≫ sourceHom hX hR ↔
      G.t.app _ (hR.homEquiv f) = G.s.app _ (hR.homEquiv g) := by
  rw [← homEquiv_comp_targetHom hX hR, ← homEquiv_comp_sourceHom hX hR,
    hX.homEquiv.injective.eq_iff]

/-- The composition of `G`, on morphisms to the object representing the arrows. -/
def compHom {T : C} (f g : T ⟶ V) (h : f ≫ targetHom hX hR = g ≫ sourceHom hX hR) : T ⟶ V :=
  hR.homEquiv.symm (G.c (hR.homEquiv f) (hR.homEquiv g)
    ((comp_targetHom_eq_comp_sourceHom_iff hX hR f g).1 h))

/-- `compHom` classifies the composite of arrows. -/
@[simp]
lemma homEquiv_compHom {T : C} (f g : T ⟶ V) (h : f ≫ targetHom hX hR = g ≫ sourceHom hX hR) :
    hR.homEquiv (compHom hX hR f g h) = G.c (hR.homEquiv f) (hR.homEquiv g)
      ((comp_targetHom_eq_comp_sourceHom_iff hX hR f g).1 h) := by
  rw [compHom, Equiv.apply_symm_apply]

/-- `compHom` commutes with precomposition: it is natural in the test object. -/
@[reassoc]
lemma comp_compHom {T T' : C} (k : T' ⟶ T) (f g : T ⟶ V)
    (h : f ≫ targetHom hX hR = g ≫ sourceHom hX hR) :
    k ≫ compHom hX hR f g h =
      compHom hX hR (k ≫ f) (k ≫ g) (by simp only [Category.assoc, h]) :=
  hR.homEquiv.injective (by simp only [hR.homEquiv_comp, homEquiv_compHom, G.map_c])

/-- The source of a composite is the source of its first arrow. -/
@[reassoc (attr := simp)]
lemma compHom_sourceHom {T : C} (f g : T ⟶ V) (h : f ≫ targetHom hX hR = g ≫ sourceHom hX hR) :
    compHom hX hR f g h ≫ sourceHom hX hR = f ≫ sourceHom hX hR :=
  hX.homEquiv.injective (by simp)

/-- The target of a composite is the target of its second arrow. -/
@[reassoc (attr := simp)]
lemma compHom_targetHom {T : C} (f g : T ⟶ V) (h : f ≫ targetHom hX hR = g ≫ sourceHom hX hR) :
    compHom hX hR f g h ≫ targetHom hX hR = g ≫ targetHom hX hR :=
  hX.homEquiv.injective (by simp)

end TauCeti.CategoryTheory.GroupoidObject

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.CategoryWithCofibrations
public import Mathlib.CategoryTheory.MorphismProperty.Retract
public import TauCeti.AlgebraicTopology.Reedy.LatchingMatching

/-!
# The Reedy pair of classes of morphisms of diagrams

Let `J` be a category with classes of morphisms `W₁` and `W₂`, to be thought of as the
degree-decreasing and the degree-increasing maps of a Reedy category, and let `L` and `R` be classes
of morphisms of a category `A`. The *Reedy pair* consists of the class `reedyLeft W₂ L` of the
morphisms of diagrams `J ⥤ A` whose relative latching maps are in `L`, and the class
`reedyRight W₁ R` of those whose relative matching maps are in `R`. For the cofibrations and the
fibrations of a model category these are the Reedy cofibrations and the Reedy fibrations. The
levelwise weak equivalences are Mathlib's `(weakEquivalences A).functorCategory J`.

Latching objects are used in the form of a colimit over the non-invertible degree-increasing maps
into an object, see `TauCeti.AlgebraicTopology.Reedy.LatchingMatching`, and dually for matching
objects. No Reedy structure is needed for the definitions.

## Main definitions

* `HomotopicalAlgebra.reedyLeft`, `HomotopicalAlgebra.reedyRight`: the Reedy pair.
* `HomotopicalAlgebra.reedyCofibrations`, `HomotopicalAlgebra.reedyFibrations`: the case of the
  cofibrations and fibrations of `A`.

## Main results

* Both classes are monotone in the given class, contain the isomorphisms and respect isomorphisms
  if the given class does, and are stable under retracts if the given class is.
* `HomotopicalAlgebra.reedyLeft_eq_functorCategory`,
  `HomotopicalAlgebra.reedyRight_eq_functorCategory`: if all indexing categories are empty, for
  instance if `J` is a groupoid, membership is a levelwise condition.

## References

* E. Riehl, *Inductive presentations of generalized Reedy categories*, Definition 5.1.
* J. Lurie, *Higher Topos Theory*, Proposition A.2.9.19.
-/

@[expose] public section

open CategoryTheory Limits

namespace HomotopicalAlgebra

variable {J : Type*} [Category* J] {A : Type*} [Category* A] (W : MorphismProperty J)

/-! ### The left class -/

section Left

variable [HasPushouts A] [∀ j, HasColimitsOfShape (latchingIndex W j).FullSubcategory A]
  (L : MorphismProperty A) {X Y : J ⥤ A}

/-- The left class of the Reedy pair: the morphisms of diagrams whose relative latching maps,
formed with the class `W` of maps of `J`, are in `L`. -/
def reedyLeft : MorphismProperty (J ⥤ A) :=
  fun _ _ f ↦ ∀ j, L (relativeLatchingMap W j f)

/-- A morphism is in the left class if and only if its relative latching maps are in `L`. -/
lemma reedyLeft_iff (f : X ⟶ Y) : reedyLeft W L f ↔ ∀ j, L (relativeLatchingMap W j f) := Iff.rfl

/-- Membership in the left class, with the relative latching map replaced by any morphism with the
same composites with the two legs of the pushout. -/
lemma reedyLeft_iff_forall (f : X ⟶ Y) :
    reedyLeft W L f ↔ ∀ (j : J) (g : relativeLatchingObj W j f ⟶ Y.obj j),
      pushout.inl _ _ ≫ g = f.app j → pushout.inr _ _ ≫ g = latchingMap W Y j → L g :=
  ⟨fun hf j _ h₁ h₂ ↦ eq_relativeLatchingMap h₁ h₂ ▸ hf j, fun hf j ↦ hf j _ (by simp) (by simp)⟩

/-- A larger class `L` gives a larger left class. -/
lemma reedyLeft_monotone : Monotone (reedyLeft W (A := A)) :=
  fun _ _ h _ _ _ hf j ↦ h _ (hf j)

/-- The left class respects isomorphisms if `L` does. -/
instance [L.RespectsIso] : (reedyLeft W L).RespectsIso :=
  .of_respects_arrow_iso _ fun _ _ e hf j ↦
    (L.arrow_mk_iso_iff ((relativeLatchingFunctor A W j).mapIso e)).1 (hf j)

/-- The left class contains the identities if `L` contains the isomorphisms. -/
instance [L.ContainsIdentities] [L.RespectsIso] : (reedyLeft W L).ContainsIdentities where
  id_mem X j := (L.arrow_mk_iso_iff (arrowIsoRelativeLatchingMap W j (𝟙 X))).1 (L.id_mem (X.obj j))

/-- The left class is stable under retracts if `L` is. -/
instance [L.IsStableUnderRetracts] : (reedyLeft W L).IsStableUnderRetracts where
  of_retract h hg j := L.of_retract (Retract.map h (relativeLatchingFunctor A W j)) (hg j)

/-- If every map of `W` is invertible, for instance if `J` is a groupoid, the left class of the
Reedy pair consists of the morphisms which are levelwise in `L`. -/
lemma reedyLeft_eq_functorCategory [L.RespectsIso]
    [∀ j, IsEmpty (latchingIndex W j).FullSubcategory] :
    reedyLeft W L = L.functorCategory J := by
  ext X Y f
  exact forall_congr' fun j ↦ (L.arrow_mk_iso_iff (arrowIsoRelativeLatchingMap W j f)).symm

/-- The Reedy cofibrations: the morphisms of diagrams whose relative latching maps are cofibrations.
Here `W` is the class of degree-increasing maps. -/
abbrev reedyCofibrations [CategoryWithCofibrations A] : MorphismProperty (J ⥤ A) :=
  reedyLeft W (cofibrations A)

end Left

/-! ### The right class -/

section Right

variable [HasPullbacks A] [∀ j, HasLimitsOfShape (matchingIndex W j).FullSubcategory A]
  (R : MorphismProperty A) {X Y : J ⥤ A}

/-- The right class of the Reedy pair: the morphisms of diagrams whose relative matching maps,
formed with the class `W` of maps of `J`, are in `R`. -/
def reedyRight : MorphismProperty (J ⥤ A) :=
  fun _ _ f ↦ ∀ j, R (relativeMatchingMap W j f)

/-- A morphism is in the right class if and only if its relative matching maps are in `R`. -/
lemma reedyRight_iff (f : X ⟶ Y) : reedyRight W R f ↔ ∀ j, R (relativeMatchingMap W j f) := Iff.rfl

/-- Membership in the right class, with the relative matching map replaced by any morphism with the
same composites with the two legs of the pullback. -/
lemma reedyRight_iff_forall (f : X ⟶ Y) :
    reedyRight W R f ↔ ∀ (j : J) (g : X.obj j ⟶ relativeMatchingObj W j f),
      g ≫ pullback.fst _ _ = f.app j → g ≫ pullback.snd _ _ = matchingMap W X j → R g :=
  ⟨fun hf j _ h₁ h₂ ↦ eq_relativeMatchingMap h₁ h₂ ▸ hf j, fun hf j ↦ hf j _ (by simp) (by simp)⟩

/-- A larger class `R` gives a larger right class. -/
lemma reedyRight_monotone : Monotone (reedyRight W (A := A)) :=
  fun _ _ h _ _ _ hf j ↦ h _ (hf j)

/-- The right class respects isomorphisms if `R` does. -/
instance [R.RespectsIso] : (reedyRight W R).RespectsIso :=
  .of_respects_arrow_iso _ fun _ _ e hf j ↦
    (R.arrow_mk_iso_iff ((relativeMatchingFunctor A W j).mapIso e)).1 (hf j)

/-- The right class contains the identities if `R` contains the isomorphisms. -/
instance [R.ContainsIdentities] [R.RespectsIso] : (reedyRight W R).ContainsIdentities where
  id_mem X j := (R.arrow_mk_iso_iff (arrowIsoRelativeMatchingMap W j (𝟙 X))).2 (R.id_mem (X.obj j))

/-- The right class is stable under retracts if `R` is. -/
instance [R.IsStableUnderRetracts] : (reedyRight W R).IsStableUnderRetracts where
  of_retract h hg j := R.of_retract (Retract.map h (relativeMatchingFunctor A W j)) (hg j)

/-- If every map of `W` is invertible, for instance if `J` is a groupoid, the right class of the
Reedy pair consists of the morphisms which are levelwise in `R`. -/
lemma reedyRight_eq_functorCategory [R.RespectsIso]
    [∀ j, IsEmpty (matchingIndex W j).FullSubcategory] :
    reedyRight W R = R.functorCategory J := by
  ext X Y f
  exact forall_congr' fun j ↦ R.arrow_mk_iso_iff (arrowIsoRelativeMatchingMap W j f)

/-- The Reedy fibrations: the morphisms of diagrams whose relative matching maps are fibrations.
Here `W` is the class of degree-decreasing maps. -/
abbrev reedyFibrations [CategoryWithFibrations A] : MorphismProperty (J ⥤ A) :=
  reedyRight W (fibrations A)

end Right

end HomotopicalAlgebra

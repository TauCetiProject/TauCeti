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

* `CategoryTheory.MorphismProperty.reedyLeft`, `CategoryTheory.MorphismProperty.reedyRight`: the
  Reedy pair.
* `CategoryTheory.MorphismProperty.reedyCofibrations`,
  `CategoryTheory.MorphismProperty.reedyFibrations`: the case of the cofibrations and fibrations
  of `A`.

## Main results

* Both classes are monotone in the given class and inherit stability under retracts and
  invariance under isomorphisms. They contain identities when the given class contains
  identities and respects isomorphisms on the left for `reedyLeft` or on the right for
  `reedyRight`.
* `CategoryTheory.MorphismProperty.reedyLeft_eq_functorCategory`,
  `CategoryTheory.MorphismProperty.reedyRight_eq_functorCategory`: if all indexing categories are
  empty, for instance if `J` is a groupoid, membership is levelwise when the underlying class
  respects isomorphisms on the relevant side.

## References

* E. Riehl, *Inductive presentations of generalized Reedy categories*, Definition 5.1.
* J. Lurie, *Higher Topos Theory*, Proposition A.2.9.19.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra

namespace CategoryTheory.MorphismProperty

variable {J : Type*} [Category* J] {A : Type*} [Category* A] (W : MorphismProperty J)

/-! ### The left class -/

attribute [local instance] hasPushout_of_right_iso in
/-- If `L` respects isomorphisms on the left and the map on latching objects at `j` is
invertible, the relative latching map at `j` is in `L` if and only if `f.app j` is. -/
lemma relativeLatchingMap_mem_iff (L : MorphismProperty A)
    [L.RespectsLeft (isomorphisms A)] {X Y : J ⥤ A} (f : X ⟶ Y) (j : J)
    [HasColimit (latchingDiagram W j ⋙ X)] [HasColimit (latchingDiagram W j ⋙ Y)]
    [IsIso (latchingObjMap W j f)] :
    L (relativeLatchingMap W j f) ↔ L (f.app j) := by
  let e := arrowIsoRelativeLatchingMap W j f
  constructor
  · intro h
    simpa [e] using RespectsLeft.precomp (P := L) (Q := isomorphisms A)
      e.hom.left (by change IsIso _; infer_instance) _ h
  · intro h
    have hcomp := RespectsLeft.precomp (P := L) (Q := isomorphisms A)
      e.inv.left (by change IsIso _; infer_instance) _ h
    have w := e.inv.w
    simp only [Arrow.mk_hom] at w
    rw [w] at hcomp
    simpa [e] using hcomp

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
    by
      have u := (relativeLatchingFunctor A W j).mapIso e
      rw [relativeLatchingFunctor_obj, relativeLatchingFunctor_obj] at u
      exact (L.arrow_mk_iso_iff u).1 (hf j)

/-- The left class contains the identities if `L` contains identities
and respects isomorphisms on the left. -/
instance [L.ContainsIdentities] [L.RespectsLeft (isomorphisms A)] :
    (reedyLeft W L).ContainsIdentities where
  id_mem X j := (relativeLatchingMap_mem_iff W L (𝟙 X) j).2 (L.id_mem (X.obj j))

/-- The left class is stable under retracts if `L` is. -/
instance [L.IsStableUnderRetracts] : (reedyLeft W L).IsStableUnderRetracts where
  of_retract h hg j := by
    have u := Retract.map h (relativeLatchingFunctor A W j)
    rw [relativeLatchingFunctor_obj, relativeLatchingFunctor_obj] at u
    exact L.of_retract u (hg j)

/-- If every map of `W` is invertible, for instance if `J` is a groupoid, and `L` respects
isomorphisms on the left, the left class consists of the levelwise maps in `L`. -/
lemma reedyLeft_eq_functorCategory [L.RespectsLeft (isomorphisms A)]
    [∀ j, IsEmpty (latchingIndex W j).FullSubcategory] :
    reedyLeft W L = L.functorCategory J := by
  ext X Y f
  exact forall_congr' fun j ↦ relativeLatchingMap_mem_iff W L f j

/-- The Reedy cofibrations: the morphisms of diagrams whose relative latching maps are cofibrations.
Here `W` is the class of degree-increasing maps. -/
abbrev reedyCofibrations [CategoryWithCofibrations A] : MorphismProperty (J ⥤ A) :=
  reedyLeft W (cofibrations A)

end Left

/-! ### The right class -/

attribute [local instance] hasPullback_of_right_iso in
/-- If `R` respects isomorphisms on the right and the map on matching objects at `j` is
invertible, the relative matching map at `j` is in `R` if and only if `f.app j` is. -/
lemma relativeMatchingMap_mem_iff (R : MorphismProperty A)
    [R.RespectsRight (isomorphisms A)] {X Y : J ⥤ A} (f : X ⟶ Y) (j : J)
    [HasLimit (matchingDiagram W j ⋙ X)] [HasLimit (matchingDiagram W j ⋙ Y)]
    [IsIso (matchingObjMap W j f)] :
    R (relativeMatchingMap W j f) ↔ R (f.app j) := by
  let e := arrowIsoRelativeMatchingMap W j f
  constructor
  · intro h
    simpa [e] using RespectsRight.postcomp (P := R) (Q := isomorphisms A)
      e.hom.right (by change IsIso _; infer_instance) _ h
  · intro h
    have hcomp := RespectsRight.postcomp (P := R) (Q := isomorphisms A)
      e.inv.right (by change IsIso _; infer_instance) _ h
    have w := e.inv.w.symm
    simp only [Arrow.mk_hom] at w
    rw [w] at hcomp
    simpa [e] using hcomp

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
    by
      have u := (relativeMatchingFunctor A W j).mapIso e
      rw [relativeMatchingFunctor_obj, relativeMatchingFunctor_obj] at u
      exact (R.arrow_mk_iso_iff u).1 (hf j)

/-- The right class contains the identities if `R` contains identities
and respects isomorphisms on the right. -/
instance [R.ContainsIdentities] [R.RespectsRight (isomorphisms A)] :
    (reedyRight W R).ContainsIdentities where
  id_mem X j := (relativeMatchingMap_mem_iff W R (𝟙 X) j).2 (R.id_mem (X.obj j))

/-- The right class is stable under retracts if `R` is. -/
instance [R.IsStableUnderRetracts] : (reedyRight W R).IsStableUnderRetracts where
  of_retract h hg j := by
    have u := Retract.map h (relativeMatchingFunctor A W j)
    rw [relativeMatchingFunctor_obj, relativeMatchingFunctor_obj] at u
    exact R.of_retract u (hg j)

/-- If every map of `W` is invertible, for instance if `J` is a groupoid, and `R` respects
isomorphisms on the right, the right class consists of the levelwise maps in `R`. -/
lemma reedyRight_eq_functorCategory [R.RespectsRight (isomorphisms A)]
    [∀ j, IsEmpty (matchingIndex W j).FullSubcategory] :
    reedyRight W R = R.functorCategory J := by
  ext X Y f
  exact forall_congr' fun j ↦ relativeMatchingMap_mem_iff W R f j

/-- The Reedy fibrations: the morphisms of diagrams whose relative matching maps are fibrations.
Here `W` is the class of degree-decreasing maps. -/
abbrev reedyFibrations [CategoryWithFibrations A] : MorphismProperty (J ⥤ A) :=
  reedyRight W (fibrations A)

end Right

end CategoryTheory.MorphismProperty

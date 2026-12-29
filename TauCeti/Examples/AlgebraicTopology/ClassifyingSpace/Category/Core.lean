/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FintypeCat
public import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.SetTheory.Cardinal.NatCard
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Core
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Homotopy

/-!
# Checks for the path components of the classifying space of a core

* For finite sets under disjoint union, the path components of the classifying space of the core
  are counted by `ℕ`: the component of the vertex `[X]` corresponds to the number of elements of
  `X`, and disjoint union of finite sets induces addition.
* Retaining the non-invertible arrows would collapse these components: the category of finite sets
  and all maps has the empty set as an initial object, so its classifying space is contractible
  and has a single path component.
-/

public section

open CategoryTheory Limits MonoidalCategory TauCeti.CategoryTheory
open TauCeti.CategoryTheory.classifyingSpace

namespace TauCeti.Examples.ClassifyingSpaceCore

/-- The number of elements of a finite set, as a function of its isomorphism class. -/
lemma natCard_fromSkeleton_obj_toSkeleton (X : FintypeCat.{0}) :
    Nat.card ((fromSkeleton FintypeCat).obj (toSkeleton X)) = Nat.card X :=
  Nat.card_congr (FintypeCat.equivEquivIso.symm (fromSkeletonToSkeletonIso X))

/-- The isomorphism classes of finite sets are counted by their numbers of elements. -/
noncomputable def skeletonCardEquiv : Skeleton FintypeCat.{0} ≃ ℕ :=
  Equiv.ofBijective (fun s ↦ Nat.card ((fromSkeleton FintypeCat).obj s))
    ⟨fun s t h ↦ by
      obtain ⟨e⟩ := Finite.card_eq.1 h
      rw [← toSkeleton_fromSkeleton_obj s, ← toSkeleton_fromSkeleton_obj t]
      exact congr_toSkeleton_of_iso (FintypeCat.equivEquivIso e),
    fun n ↦ ⟨toSkeleton (FintypeCat.of (Fin n)),
      (natCard_fromSkeleton_obj_toSkeleton _).trans (Nat.card_fin n)⟩⟩

/-- The isomorphism class of a finite set corresponds to its number of elements. -/
lemma skeletonCardEquiv_toSkeleton (X : FintypeCat.{0}) :
    skeletonCardEquiv (toSkeleton X) = Nat.card X :=
  natCard_fromSkeleton_obj_toSkeleton X

/-- A binary coproduct of finite sets has as many elements as its two summands together. -/
lemma natCard_coprod (X Y : FintypeCat.{0}) : Nat.card ↑(X ⨿ Y) = Nat.card X + Nat.card Y := by
  rw [← Nat.card_sum]
  exact Nat.card_congr ((PreservesColimitPair.iso FintypeCat.incl X Y).symm ≪≫
    Types.binaryCoproductIso X Y).toEquiv

attribute [local instance] monoidalOfHasFiniteCoproducts in
/-- For finite sets under disjoint union, the path components of the classifying space of the core
are counted by `ℕ`, with the component of `[X]` going to the number of elements of `X`, and
disjoint union of finite sets inducing addition. -/
example : ∃ e : ZerothHomotopy (classifyingSpace (Core FintypeCat.{0})) ≃ ℕ,
    (∀ X : Core FintypeCat.{0}, e (.mk (vertex X)) = Nat.card X.of) ∧
      ∀ X Y : Core FintypeCat.{0},
        e (.mk (vertex (X ⊗ Y))) = e (.mk (vertex X)) + e (.mk (vertex Y)) := by
  refine ⟨(zerothHomotopyCoreEquiv _).trans skeletonCardEquiv, fun X ↦ ?_, fun X Y ↦ ?_⟩ <;>
    simp only [Equiv.trans_apply, zerothHomotopyCoreEquiv_mk_vertex, skeletonCardEquiv_toSkeleton]
  rw [Core.tensorObj_of, monoidalOfHasFiniteCoproducts.tensorObj]
  exact natCard_coprod X.of Y.of

/-- The category of finite sets and all maps has the empty set as an initial object, so its
classifying space is contractible and has a single path component. -/
example : Subsingleton (ZerothHomotopy (classifyingSpace FintypeCat.{0})) :=
  inferInstance

end TauCeti.Examples.ClassifyingSpaceCore

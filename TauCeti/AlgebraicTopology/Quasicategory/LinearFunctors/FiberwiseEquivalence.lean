/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.LinearFunctors
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberwiseEquivalence

/-!
# Detection of fibrewise equivalences of linear functors

A linear functor between two left-tensored quasicategories over the same monoidal quasicategory
induces categorical equivalences on every fibre over `LM` exactly when its underlying functor
on the module fibre is a categorical equivalence. The two algebra restrictions are exhibited by
pullback squares. The algebra fibre map is then an isomorphism, while the Segal condition
reduces all other fibres to products of the algebra and module fibres.

## References

* J. Lurie, *Higher Algebra*, §4.2.1 (left-tensored ∞-categories).
-/

public section

universe u

open CategoryTheory Limits Simplicial TauCeti

namespace SSet

variable {A X Y : SSet.{u}} {p : X ⟶ nerve LM.{u}} {q : Y ⟶ nerve LM.{u}}
  [LeftTensoredQuasicategory p] [LeftTensoredQuasicategory q]

/-- For a coCartesian functor of left-tensored quasicategories, categorical equivalences on
the two colour fibres imply categorical equivalences on all the fibres over `LM`. -/
theorem CoCartesianFunctor.isCategoricalEquivalence_fiberMap_of_colors
    (F : CoCartesianFunctor p q)
    (h : ∀ c : LM.Color, QCat.IsCategoricalEquivalence
      (X := ⟨fiber p c.vertex, inferInstance⟩) (Y := ⟨fiber q c.vertex, inferInstance⟩)
      (ObjectProperty.homMk (F.fiberMap c.vertex))) (b : (nerve LM.{u}) _⦋0⦌) :
    QCat.IsCategoricalEquivalence (X := ⟨fiber p b, inferInstance⟩)
      (Y := ⟨fiber q b, inferInstance⟩) (ObjectProperty.homMk (F.fiberMap b)) := by
  obtain ⟨w, rfl⟩ := nerveEquiv.symm.surjective b
  exact F.isCategoricalEquivalence_fiberMap_of_isSegalAlong
    ((leftTensoredQuasicategory_iff p).1 inferInstance w)
    ((leftTensoredQuasicategory_iff q).1 inferInstance w) (fun i ↦ h (w.color i))

namespace linearFunctors

open LeftTensoredQuasicategory
open ihomOver.fixedRestriction.coCartesianFunctors (obj₀EquivCoCartesianFunctor)

/-- A linear functor induces categorical equivalences on every fibre over `LM` if and only if
its underlying functor of module quasicategories is a categorical equivalence. Here `sqX` and
`sqY` exhibit the two restrictions to the algebra colour as the common monoidal quasicategory. -/
theorem forall_isCategoricalEquivalence_fiberMap_iff {pA : A ⟶ nerve Assoc.{u}}
    {i : A ⟶ X} {j : A ⟶ Y}
    (sqX : IsPullback i pA p (nerveMap Assoc.toLM.{u}))
    (sqY : IsPullback j pA q (nerveMap Assoc.toLM.{u}))
    (F : (linearFunctors i j (sqY.w.trans sqX.w.symm) : SSet) _⦋0⦌) :
    (∀ b : (nerve LM.{u}) _⦋0⦌, QCat.IsCategoricalEquivalence
      (X := ⟨fiber p b, inferInstance⟩) (Y := ⟨fiber q b, inferInstance⟩)
      (ObjectProperty.homMk ((obj₀EquivCoCartesianFunctor i ⟨j, _⟩ F).val.fiberMap b))) ↔
    QCat.IsCategoricalEquivalence (X := ⟨moduleFiber p, inferInstance⟩)
      (Y := ⟨moduleFiber q, inferInstance⟩) (ObjectProperty.homMk
        (ihomObj₀Equiv _ _ ((underlying i j (sqY.w.trans sqX.w.symm)).app _ F))) := by
  rw [ihomObj₀Equiv_underlying_app]
  refine ⟨fun h ↦ h LM.Color.m.vertex, fun h ↦ ?_⟩
  apply (obj₀EquivCoCartesianFunctor i ⟨j, _⟩ F).val.isCategoricalEquivalence_fiberMap_of_colors
  intro c
  cases c with
  | m => exact h
  | a =>
    rw [fiberMap_color_a sqX sqY F]
    let e : (⟨algebraFiber p, inferInstance⟩ : QCat) ≅ ⟨algebraFiber q, inferInstance⟩ :=
      ObjectProperty.isoMk _ ((algebraFiberIsoOfIsPullback sqX).symm ≪≫
        algebraFiberIsoOfIsPullback sqY)
    exact QCat.IsCategoricalEquivalence.of_isIso e.hom

end linearFunctors

end SSet

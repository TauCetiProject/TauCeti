/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import TauCeti.AlgebraicTopology.ModelCategory.Quillen.Basic
import Mathlib.AlgebraicTopology.ModelCategory.CofibrantObjectHomotopy
import Mathlib.AlgebraicTopology.ModelCategory.FibrantObjectHomotopy

/-!
# Quillen adjunctions detected on fibrant or cofibrant objects

An adjunction `F ⊣ G` between model categories is a Quillen adjunction as soon as `F` preserves
cofibrations and `G` preserves fibrations between fibrant objects. Dually, it is enough that `F`
preserves cofibrations between cofibrant objects and `G` preserves fibrations.

The proof rests on a statement about one model category: a morphism with the left lifting property
against the fibrations between fibrant objects is a weak equivalence. To see this, compose the
morphism with a fibrant replacement of its target, factor the composite as a trivial cofibration
followed by a fibration, and use the retract argument.

## Main results

* `HomotopicalAlgebra.weakEquivalence_of_hasLiftingProperty_of_isFibrant`,
  `HomotopicalAlgebra.weakEquivalence_of_hasLiftingProperty_of_isCofibrant`: detection of weak
  equivalences by lifting against fibrations between fibrant objects, or cofibrations between
  cofibrant objects.
* `CategoryTheory.Adjunction.isQuillen_iff_of_isFibrant`,
  `CategoryTheory.Adjunction.isQuillen_iff_of_isCofibrant`: the characterizations of Quillen
  adjunctions.

## References

* P. S. Hirschhorn, *Model Categories and Their Localizations*, Proposition 8.5.4.
* A. Joyal and M. Tierney, *Quasi-categories vs Segal spaces*, Proposition 7.15.
-/

public section

open CategoryTheory MorphismProperty

universe v v' u u'

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- In a model category, a morphism with the left lifting property against every fibration between
fibrant objects is a weak equivalence. -/
theorem weakEquivalence_of_hasLiftingProperty_of_isFibrant {A B : C} (f : A ⟶ B)
    (h : ∀ ⦃X Y : C⦄ (p : X ⟶ Y) [IsFibrant X] [IsFibrant Y] [Fibration p],
      HasLiftingProperty f p) : WeakEquivalence f := by
  let j := FibrantObject.HoCat.iResolutionObj B
  let d := factorizationData (trivialCofibrations C) (fibrations C) (f ≫ j)
  have : Fibration d.p := ⟨d.hp⟩
  have : IsFibrant d.Z := isFibrant_of_fibration d.p
  have := h d.p
  have : HasLiftingProperty j d.p := hasLiftingProperty_of_wfs _ _ (mem_trivialCofibrations j) d.hp
  have : WeakEquivalence (f ≫ j) :=
    (weakEquivalence_iff _).2 (of_retract (RetractArrow.ofLeftLiftingProperty d.fac) d.hi.2)
  exact weakEquivalence_of_postcomp f j

/-- In a model category, a morphism with the right lifting property against every cofibration
between cofibrant objects is a weak equivalence. -/
theorem weakEquivalence_of_hasLiftingProperty_of_isCofibrant {X Y : C} (p : X ⟶ Y)
    (h : ∀ ⦃A B : C⦄ (i : A ⟶ B) [IsCofibrant A] [IsCofibrant B] [Cofibration i],
      HasLiftingProperty i p) : WeakEquivalence p := by
  let q := CofibrantObject.HoCat.pResolutionObj X
  let d := factorizationData (cofibrations C) (trivialFibrations C) (q ≫ p)
  have : Cofibration d.i := ⟨d.hi⟩
  have : IsCofibrant d.Z := isCofibrant_of_cofibration d.i
  have := h d.i
  have : HasLiftingProperty d.i q := hasLiftingProperty_of_wfs _ _ d.hi (mem_trivialFibrations q)
  have : WeakEquivalence (q ≫ p) :=
    (weakEquivalence_iff _).2 (of_retract (RetractArrow.ofRightLiftingProperty d.fac) d.hp.2)
  exact weakEquivalence_of_precomp q p

end HomotopicalAlgebra

namespace CategoryTheory.Adjunction

open HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {F : C ⥤ D} {G : D ⥤ C}

/-- An adjunction `F ⊣ G` with values in a model category is Quillen exactly when `F` preserves
cofibrations and `G` preserves fibrations between fibrant objects. On the source it is enough that
trivial cofibrations and fibrations form a weak factorization system, as in a model category. -/
theorem isQuillen_iff_of_isFibrant [CategoryWithCofibrations C] [CategoryWithFibrations C]
    [CategoryWithWeakEquivalences C]
    [IsWeakFactorizationSystem (trivialCofibrations C) (fibrations C)] [ModelCategory D]
    (adj : F ⊣ G) :
    adj.IsQuillen ↔ cofibrations C ≤ (cofibrations D).inverseImage F ∧
      ∀ ⦃X Y : D⦄ (p : X ⟶ Y) [IsFibrant X] [IsFibrant Y] [Fibration p], Fibration (G.map p) := by
  refine ⟨fun h ↦ ?_, fun ⟨hF, hG⟩ ↦ ⟨hF, fun A B i hi ↦ ⟨hF _ hi.1, ?_⟩⟩⟩
  · obtain ⟨hF, hG⟩ := adj.isQuillen_iff_cofibrations_le_and_fibrations_le.1 h
    exact ⟨hF, fun X Y p _ _ _ ↦ (fibration_iff _).2 (hG _ (mem_fibrations p))⟩
  · refine (weakEquivalence_iff _).1 (weakEquivalence_of_hasLiftingProperty_of_isFibrant _
      fun X Y p _ _ _ ↦ (adj.hasLiftingProperty_iff i p).2 ?_)
    have := hG p
    exact hasLiftingProperty_of_wfs _ _ hi (mem_fibrations _)

/-- An adjunction `F ⊣ G` from a model category is Quillen exactly when `F` preserves cofibrations
between cofibrant objects and `G` preserves fibrations. On the target it is enough that there are
the two weak factorization systems of a model category. -/
theorem isQuillen_iff_of_isCofibrant [ModelCategory C] [CategoryWithCofibrations D]
    [CategoryWithFibrations D] [CategoryWithWeakEquivalences D]
    [IsWeakFactorizationSystem (cofibrations D) (trivialFibrations D)]
    [IsWeakFactorizationSystem (trivialCofibrations D) (fibrations D)] (adj : F ⊣ G) :
    adj.IsQuillen ↔
      (∀ ⦃A B : C⦄ (i : A ⟶ B) [IsCofibrant A] [IsCofibrant B] [Cofibration i],
        Cofibration (F.map i)) ∧ fibrations D ≤ (fibrations C).inverseImage G := by
  refine ⟨fun h ↦ ?_, fun ⟨hF, hG⟩ ↦ adj.isQuillen_iff_isRightQuillen.2
    ⟨hG, fun X Y p hp ↦ ⟨hG _ hp.1, ?_⟩⟩⟩
  · obtain ⟨hF, hG⟩ := adj.isQuillen_iff_cofibrations_le_and_fibrations_le.1 h
    exact ⟨fun A B i _ _ _ ↦ (cofibration_iff _).2 (hF _ (mem_cofibrations i)), hG⟩
  · refine (weakEquivalence_iff _).1 (weakEquivalence_of_hasLiftingProperty_of_isCofibrant _
      fun A B i _ _ _ ↦ (adj.hasLiftingProperty_iff i p).1 ?_)
    have := hF i
    exact hasLiftingProperty_of_wfs _ _ (mem_cofibrations _) hp

end CategoryTheory.Adjunction

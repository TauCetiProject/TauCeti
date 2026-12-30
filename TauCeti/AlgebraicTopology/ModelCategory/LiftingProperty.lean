/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.AlgebraicTopology.ModelCategory.CofibrantObjectHomotopy
import Mathlib.AlgebraicTopology.ModelCategory.FibrantObjectHomotopy

/-!
# Weak equivalences detected by lifting against fibrant or cofibrant objects

In a model category, a morphism with the left lifting property against the fibrations between
fibrant objects is a weak equivalence. To see this, compose the morphism with a fibrant replacement
of its target, factor the composite as a trivial cofibration followed by a fibration, and use the
retract argument. Dually, a morphism with the right lifting property against the cofibrations
between cofibrant objects is a weak equivalence.

## Main results

* `HomotopicalAlgebra.weakEquivalence_of_hasLiftingProperty_of_isFibrant`: detection by lifting
  against fibrations between fibrant objects.
* `HomotopicalAlgebra.weakEquivalence_of_hasLiftingProperty_of_isCofibrant`: detection by lifting
  against cofibrations between cofibrant objects.

## References

* P. S. Hirschhorn, *Model Categories and Their Localizations*, Proposition 8.5.4.
* A. Joyal and M. Tierney, *Quasi-categories vs Segal spaces*, Proposition 7.15.
-/

public section

open CategoryTheory MorphismProperty

universe v u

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

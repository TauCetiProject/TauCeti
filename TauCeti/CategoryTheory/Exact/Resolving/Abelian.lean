/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Resolving
public import TauCeti.CategoryTheory.Exact.Resolving

/-!
# Resolving subcategories of the canonical abelian exact structure

An Auslander–Reiten resolving object property is resolving for the canonical abelian exact
structure if every ambient object admits a finite resolution by objects satisfying the property.
-/

public section

namespace TauCeti.ExactStructure

open CategoryTheory

universe v u

/-- An Auslander–Reiten resolving property whose objects give a finite resolution of every
ambient object is resolving for the canonical abelian exact structure. -/
theorem isResolving_abelian_of_isARResolving {C : Type u} [Category.{v} C] [Abelian C]
    (P : ObjectProperty C) [P.IsARResolving]
    (hfinite : ∀ X : C, (abelian C).admitsFiniteResolution P X) :
    (abelian C).IsResolving P := by
  have hExtensions : (abelian C).IsExtensionClosed P :=
    (isExtensionClosed_abelian_iff P).mpr inferInstance
  have : P.IsClosedUnderBinaryProducts := hExtensions.isClosedUnderBinaryProducts
  exact {
    isExtensionClosed := hExtensions
    prop_X₁ := fun hS h₂ h₃ =>
      ObjectProperty.IsARResolving.kernels (P := P) ((abelian_conflation _).mp hS) h₂ h₃
    finiteResolution := hfinite }

end TauCeti.ExactStructure

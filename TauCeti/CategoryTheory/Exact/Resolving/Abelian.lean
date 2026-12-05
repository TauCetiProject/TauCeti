/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Resolving
public import TauCeti.CategoryTheory.ObjectProperty.Resolving.Basic

/-!
# Resolving subcategories of the canonical abelian exact structure

An Auslander–Reiten resolving object property is resolving for the canonical abelian exact
structure if every ambient object admits a finite resolution by objects satisfying the property.

## References

* M. Auslander and I. Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics 86 (1991), 111–152, §3, for resolving subcategories of modules.
* C. A. Weibel, *The K-book*, Chapter II, §7, for the finite-resolution hypothesis in the
  resolution theorem.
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
    (abelian C).IsResolving P where
  isExtensionClosed := (isExtensionClosed_abelian_iff P).mpr inferInstance
  prop_X₁ hS h₂ h₃ := ObjectProperty.IsARResolving.prop_X₁_of_shortExact
    (P := P) ((abelian_conflation _).mp hS) h₂ h₃
  finiteResolution := hfinite

end TauCeti.ExactStructure

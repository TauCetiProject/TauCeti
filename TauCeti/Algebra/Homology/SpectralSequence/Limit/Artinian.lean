/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Limit.Basic
public import TauCeti.CategoryTheory.Abelian.Tower.Homology
import TauCeti.Algebra.Homology.SpectralSequence.SerreClass
import TauCeti.CategoryTheory.Abelian.SerreClass.Artinian

/-!
# Limits of towers of spectral sequences with Artinian pages

Limits of towers are not exact, so a tower of spectral sequences need not have a limit computed
page by page. In a replete abelian category with countable products it does when the entries of the
first pages are Artinian objects, such as finite groups or finite-dimensional vector spaces: all
later pages are then Artinian too, and homology commutes with the limits of towers of such pages.

## Main results

* `CategoryTheory.SpectralSequence.preservesLimit_homologyFunctor_of_isArtinianObject`: homology
  commutes with the limit of the `r`th pages of such a tower.
* `CategoryTheory.SpectralSequence.hasLimit_of_isArtinianObject` and
  `CategoryTheory.SpectralSequence.preservesLimit_pageFunctor_of_isArtinianObject`: such a tower has
  a limit, whose pages are the limits of the pages.

## References

* S. Lunøe-Nielsen and J. Rognes, *The topological Singer construction*, Documenta Math. 17
  (2012), 861–909, Proposition 2.2.
-/

public section

namespace CategoryTheory.SpectralSequence

open Limits Opposite TauCeti

variable {C : Type*} [Category* C] [Abelian C] [HasCountableProducts C] [IsReplete C]
  {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ} (F : ℕᵒᵖ ⥤ SpectralSequence C c r₀)
  (hF : ∀ (n : ℕ) (pq : κ), IsArtinianObject (((F.obj (op n)).page r₀ le_rfl).X pq))

include hF

/-- Homology commutes with the limit of the `r`th pages of a tower of spectral sequences whose first
pages have Artinian entries. -/
theorem preservesLimit_homologyFunctor_of_isArtinianObject (r : ℤ) (hr : r₀ ≤ r) (pq : κ) :
    PreservesLimit (F ⋙ pageFunctor C c r₀ r hr)
      (HomologicalComplex.homologyFunctor C (c r) pq) :=
  HomologicalComplex.preservesLimit_homologyFunctor_of_isArtinianObject pq _ fun n ↦
    (isArtinianObject.is_iff _).2 <| (F.obj (op n)).prop_page_X_of_le isArtinianObject le_rfl
      ((isArtinianObject.is_iff _).1 (hF n _)) r hr

/-- A tower of spectral sequences whose first pages have Artinian entries has a limit. -/
theorem hasLimit_of_isArtinianObject : HasLimit F := by
  have := Functor.hasLimitsOfShape_nat_op C
  have := preservesLimit_homologyFunctor_of_isArtinianObject F hF
  exact hasLimit_of_preservesLimit_homologyFunctor F

/-- The pages of the limit of a tower of spectral sequences whose first pages have Artinian entries
are the limits of the pages. -/
theorem preservesLimit_pageFunctor_of_isArtinianObject (r : ℤ) (hr : r₀ ≤ r) :
    PreservesLimit F (pageFunctor C c r₀ r hr) := by
  have := Functor.hasLimitsOfShape_nat_op C
  have := preservesLimit_homologyFunctor_of_isArtinianObject F hF
  exact preservesLimit_pageFunctor F r hr

end CategoryTheory.SpectralSequence

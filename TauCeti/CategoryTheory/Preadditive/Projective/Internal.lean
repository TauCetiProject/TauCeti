/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Internal

import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Exact
import TauCeti.CategoryTheory.Monoidal.Closed.Preadditive

/-!
# Internally projective objects

In a closed monoidal category whose unit is projective, an internally projective object is
projective: maps out of it are the global elements of internal Hom out of it.

In an abelian closed monoidal category, internal Hom out of an internally projective object
preserves homology: it is a right adjoint, so it preserves kernels, and it preserves
epimorphisms by internal projectivity. In particular it preserves finite colimits, so it is exact.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed

namespace CategoryTheory

/-- In a closed monoidal category with projective unit, internally projective objects are
projective. -/
lemma InternallyProjective.projective {C : Type*} [Category* C] [MonoidalCategory C]
    [MonoidalClosed C] [Projective (𝟙_ C)] (P : C) [InternallyProjective P] : Projective P where
  factors {_ _} f e _ := by
    obtain ⟨g, hg⟩ := Projective.factors (curry ((ρ_ P).hom ≫ f)) ((ihom P).map e)
    exact ⟨(ρ_ P).inv ≫ uncurry g, by
      rw [Category.assoc, ← uncurry_natural_right, hg, uncurry_curry, Iso.inv_hom_id_assoc]⟩

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalClosed C]

/-- Internal Hom out of an internally projective object of an abelian closed monoidal category
preserves homology. -/
instance InternallyProjective.preservesHomology_ihom (P : C) [InternallyProjective P] :
    (ihom P).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- Internal Hom out of an internally projective object of an abelian closed monoidal category
preserves finite colimits. As a right adjoint it also preserves finite limits, so it is exact. -/
instance InternallyProjective.preservesFiniteColimits_ihom (P : C) [InternallyProjective P] :
    PreservesFiniteColimits (ihom P) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

end CategoryTheory

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.CochainComplexPlus
public import Mathlib.CategoryTheory.Abelian.Injective.Extend

/-!
# Bounded below injective resolutions

In a preadditive category with a zero object, extending an injective resolution by
zero gives a complex bounded below by degree zero.
-/

public section

open CategoryTheory Limits

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]

/-- An injective resolution extended by zero to a bounded below cochain complex. -/
noncomputable abbrev CategoryTheory.InjectiveResolution.cochainComplexPlus {A : C}
    (I : InjectiveResolution A) : CochainComplex.Plus C :=
  ⟨I.cochainComplex, 0, inferInstance⟩

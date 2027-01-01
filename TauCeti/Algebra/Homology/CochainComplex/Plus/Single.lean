/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.CochainComplexPlus

/-!
# Bounded below single complexes

In a category with zero morphisms and a zero object, a single complex in any integer degree
is bounded below by that degree.
-/

public section

open CategoryTheory Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]

/-- The bounded below cochain complex with `P` concentrated in degree `i`. -/
noncomputable abbrev CochainComplex.Plus.single (P : C) (i : ℤ) : CochainComplex.Plus C :=
  ⟨(HomologicalComplex.single C (.up ℤ) i).obj P, i, inferInstance⟩

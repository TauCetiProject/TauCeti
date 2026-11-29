/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Additivity and linearity of identity and composite equivalences

The functor of the identity equivalence is the identity functor, and the functor of a composite
equivalence is the composite of the two functors. The first is therefore additive and linear, and
the second is additive or linear as soon as both factors are. This file records these four facts
as instances, so that statements about additive or linear equivalences can be specialized to
`CategoryTheory.Equivalence.refl` and to `CategoryTheory.Equivalence.trans`.
-/

public section

namespace CategoryTheory.Equivalence

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]

/-- The functor of the identity equivalence is additive. -/
instance refl_functor_additive : (Equivalence.refl : C ≌ C).functor.Additive :=
  inferInstanceAs (𝟭 C).Additive

/-- The functor of a composite of equivalences with additive functors is additive. -/
instance trans_functor_additive (e : C ≌ D) (e' : D ≌ E) [e.functor.Additive]
    [e'.functor.Additive] : (e.trans e').functor.Additive :=
  inferInstanceAs (e.functor ⋙ e'.functor).Additive

variable (R : Type*) [Semiring R] [Linear R C] [Linear R D] [Linear R E]

/-- The functor of the identity equivalence is linear. -/
instance refl_functor_linear : (Equivalence.refl : C ≌ C).functor.Linear R :=
  inferInstanceAs ((𝟭 C).Linear R)

/-- The functor of a composite of equivalences with linear functors is linear. -/
instance trans_functor_linear (e : C ≌ D) (e' : D ≌ E) [e.functor.Linear R]
    [e'.functor.Linear R] : (e.trans e').functor.Linear R :=
  inferInstanceAs ((e.functor ⋙ e'.functor).Linear R)

end CategoryTheory.Equivalence

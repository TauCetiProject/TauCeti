/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Idempotents
public import TauCeti.CategoryTheory.Preadditive.CategoryAlgebra.Basic

/-!
# The diagonal idempotents of a category algebra

For a finite object type, the identity entries of the category algebra form a complete family of
orthogonal idempotents, following Mitchell, *Rings with several objects*, §7, p. 33. The
corresponding idempotents recover the object components of modules over the algebra.

## Main declarations

* `TauCeti.CategoryAlgebra.completeOrthogonalIdempotents_single_id`: the identity entries are a
  complete family of orthogonal idempotents.
-/

public section

open CategoryTheory

namespace TauCeti.CategoryAlgebra

open DFinsupp (single)

variable {C : Type*} [Category C] [Preadditive C]

/-- The diagonal identity entries are a complete family of orthogonal idempotents. -/
theorem completeOrthogonalIdempotents_single_id [Fintype C] [DecidableEq (C × C)] :
    CompleteOrthogonalIdempotents (R := CategoryAlgebra C) (fun X : C ↦ single (X, X) (𝟙 X)) :=
  CompleteOrthogonalIdempotents.iff_ortho_complete.mpr
    ⟨fun _ _ h ↦ single_mul_single_of_ne h _ _, one_eq_sum_single.symm⟩

end TauCeti.CategoryAlgebra

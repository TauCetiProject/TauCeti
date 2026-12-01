/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Idempotents
public import TauCeti.CategoryTheory.Preadditive.CategoryAlgebra.Basic

/-!
# Diagonal idempotents of category algebras

For a preadditive category with finitely many objects, the diagonal identities
`single (X, X) (𝟙 X)` form a complete family of orthogonal idempotents.
See Mitchell, *Rings with several objects*, §7, pp. 33–34.
-/

public section

open CategoryTheory

namespace TauCeti.CategoryAlgebra

variable {C : Type*} [Category* C] [Preadditive C]

/-- The diagonal identities of a finite-object category form a complete family of
orthogonal idempotents in its category algebra. -/
theorem completeOrthogonalIdempotents_single_id [Fintype C] :
    CompleteOrthogonalIdempotents (fun X : C ↦ single (X, X) (𝟙 X)) :=
  CompleteOrthogonalIdempotents.iff_ortho_complete.mpr
    ⟨fun _ _ h ↦ single_mul_single_of_ne h _ _, one_eq_sum_single.symm⟩

end TauCeti.CategoryAlgebra

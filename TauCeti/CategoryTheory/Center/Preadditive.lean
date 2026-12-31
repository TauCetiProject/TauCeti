/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Center.Preadditive

/-!
# Finite sums in the centre of a preadditive category

The component of a finite sum of central elements at an object is the sum of the components
(`CategoryTheory.CatCenter.app_sum`).
-/

public section

namespace CategoryTheory.CatCenter

variable {C : Type*} [Category* C] [Preadditive C]

/-- The component of a finite sum of central elements is the sum of the components. The lemma has no
`simp` attribute, because `simp` already proves it with `End.sum_asHom` and `NatTrans.app_sum`. -/
lemma app_sum {ι : Type*} (s : Finset ι) (z : ι → CatCenter C) (X : C) :
    (∑ i ∈ s, z i).app X = ∑ i ∈ s, (z i).app X := by
  rw [app, End.sum_asHom, NatTrans.app_sum]

end CategoryTheory.CatCenter

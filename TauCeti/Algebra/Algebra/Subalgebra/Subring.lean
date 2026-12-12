/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# The bottom subalgebra over a subring

The scalar inclusion of a subring identifies it with the bottom subalgebra.
-/

public section

namespace Subalgebra

/-- The bottom subalgebra over a subring consists of the elements of that subring. -/
@[simp]
theorem mem_bot_subring {A : Type*} [CommRing A] {R : Subring A} {x : A} :
    x ∈ (⊥ : Subalgebra R A) ↔ x ∈ R := by
  rw [← Subalgebra.mem_toSubring, Algebra.toSubring_bot]

end Subalgebra

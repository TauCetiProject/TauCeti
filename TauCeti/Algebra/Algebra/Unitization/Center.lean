/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Unitization

/-!
# Central elements of a unitization

A nonunital algebra `A` over `R` is an ideal of its unitization `Unitization R A`, in which the
scalars `R` are central. So an element of `A` is central in the unitization exactly when it is
central in `A`.

## Main statements

* `Unitization.inr_mem_center_iff`: `(a : Unitization R A)` is central if and only if `a` is.
-/

public section

namespace Unitization

variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A] [IsScalarTower R A A]
  [SMulCommClass R A A]

/-- An element of a nonunital algebra `A` is central in the unitization of `A` if and only if it is
central in `A`. -/
@[simp]
theorem inr_mem_center_iff {a : A} :
    (a : Unitization R A) ∈ Set.center (Unitization R A) ↔ a ∈ Set.center A := by
  refine ⟨fun h => Semigroup.mem_center_iff.mpr fun b => ?_, fun h => ?_⟩
  · exact inr_injective (R := R) (by
      simpa only [inr_mul] using Semigroup.mem_center_iff.mp h (b : Unitization R A))
  · refine Semigroup.mem_center_iff.mpr fun x => ?_
    ext <;> simp [Semigroup.mem_center_iff.mp h x.snd]

end Unitization

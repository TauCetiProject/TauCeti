/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Algebra.FreeAlgebra

import TauCeti.RingTheory.GradedAlgebra.Generators

/-!
# The constant term of a graded free algebra

When the free generators are homogeneous, the constant term vanishes on the nonzero
graded pieces. This makes the constant term an augmentation for braided tensor products.
-/

public section

namespace FreeAlgebra

variable {R I G : Type*} [CommSemiring R] [AddMonoid G] [DecidableEq G]

/-- The constant term vanishes on each nonzero graded piece of the free algebra. -/
theorem algebraMapInv_eq_zero_of_mem (𝒯 : G → Submodule R (FreeAlgebra R I)) [GradedAlgebra 𝒯]
    {deg : I → G} (hι : ∀ i, ι R i ∈ 𝒯 (deg i)) {n : G} {x : FreeAlgebra R I}
    (hn : n ≠ 0) (hx : x ∈ 𝒯 n) : algebraMapInv x = 0 := by
  rw [TauCeti.GradedAlgebra.grade_eq_wordSpan 𝒯 (ι R) deg (adjoin_range_ι R I) hι] at hx
  exact algebraMapInv.eq_zero_of_mem_wordSpan (e := ι R) (by simp) hn hx

end FreeAlgebra

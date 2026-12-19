/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Fixed vectors of the special linear group

In rank at least two the standard action has no nonzero fixed vector, even over
rings with zero divisors. This also applies to the contragredient action since
inverse transpose permutes the special linear group.
-/

namespace Matrix.SpecialLinearGroup

/-- Only zero is fixed by all determinant-one matrices in rank at least two. -/
public theorem eq_zero_of_forall_smul_eq_self {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] [CommRing R] {v : ι → R} (h : ∀ A : SpecialLinearGroup ι R, A • v = v) :
    v = 0 := by
  funext j
  obtain ⟨i, hij⟩ := exists_ne j
  have hi := congrFun (h (transvection hij 1)) i
  simpa [SpecialLinearGroup.smul_def, transvection_coe, add_mulVec, single_mulVec_eq] using hi

end Matrix.SpecialLinearGroup

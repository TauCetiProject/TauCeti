/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import TauCeti.LinearAlgebra.Matrix.Transvection.Invariant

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
  have hv : Matrix.transvection i j 1 *ᵥ v = v := by
    simpa only [SpecialLinearGroup.smul_def, transvection_coe, smul_eq_mulVec,
      Matrix.transvection] using
      h (transvection hij 1)
  simpa only [one_mul, Pi.zero_apply] using (Matrix.transvection_mulVec_eq_self_iff i j 1 v).mp hv

end Matrix.SpecialLinearGroup

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Trace.Basic
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# The trace with respect to a multiple of a bilinear form

If a form `B` and its multiple `c B` are both nondegenerate, then the trace with respect to `c B` is
`c⁻¹` times the trace with respect to `B`.

## Main results

* `LinearMap.BilinForm.traceOf_smul_left`: `tr_{c B} C = c⁻¹ tr_B C`.
-/

public section

open Module

namespace LinearMap.BilinForm

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {B : LinearMap.BilinForm K V} {c : K}

/-- The trace with respect to a nondegenerate multiple `c B` of a form is `c⁻¹` times the trace with
respect to `B`. -/
theorem traceOf_smul_left [FiniteDimensional K V] (hB : B.Nondegenerate)
    (hcB : (c • B).Nondegenerate) (C : LinearMap.BilinMap K V W) :
    (c • B).traceOf hcB C = c⁻¹ • B.traceOf hB C := by
  rcases eq_or_ne c 0 with rfl | hc
  · -- The zero form is nondegenerate only on the zero space.
    have : Subsingleton V := ⟨fun v w ↦
      (hcB.1 v fun _ ↦ by simp).trans (hcB.1 w fun _ ↦ by simp).symm⟩
    simp [traceOf_eq_sum_dualBasis _ _ C (finBasis K V), Subsingleton.elim (_ : V) 0]
  · simp [traceOf_eq_sum_dualBasis _ _ C (finBasis K V), Basis.dualBasis_smul_apply _ B hB c hc,
      Finset.smul_sum]

end LinearMap.BilinForm

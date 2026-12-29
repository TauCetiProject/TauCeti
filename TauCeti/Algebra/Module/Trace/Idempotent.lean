/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Trace.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.Operations
import TauCeti.RingTheory.Idempotents.Primitive.Basic

/-!
# Trace ideals of idempotent summands

For an idempotent `e`, the trace of the summand `Ae` of the regular module is `AeA`.
-/

public section

namespace TauCeti

variable {A : Type*} [Ring A] {e : A}

/-- For an idempotent `e`, the trace of the left ideal `Ae` in the regular module is the
two-sided ideal `AeA`. -/
theorem _root_.IsIdempotentElem.moduleTrace_span_singleton (he : IsIdempotentElem e) :
    Module.trace A (Ideal.span {e} : Ideal A) A = (TwoSidedIdeal.span {e}).asIdeal := by
  let P : Ideal A := Ideal.span {e}
  have : Ideal.IsTwoSided (Module.trace A (Ideal.span {e} : Ideal A) A) := by
    constructor
    intro x b hx
    exact Module.map_trace_le (U := P) (LinearMap.mulRight A b) ⟨x, hx, rfl⟩
  refine le_antisymm ((Module.trace_le_iff _).mpr ?_) ?_
  · rintro f _ ⟨x, rfl⟩
    rw [← smul_spanSingletonGenerator he x, map_smul, smul_eq_mul]
    have h : P ≤ (TwoSidedIdeal.span {e}).asIdeal :=
      (Ideal.span_singleton_le_iff_mem _).mpr (TwoSidedIdeal.subset_span rfl)
    exact Ideal.mul_mem_right _ _ (h x.property)
  · rw [TwoSidedIdeal.asIdeal_span_singleton_le_iff]
    exact Module.range_le_trace P.subtype ⟨spanSingletonGenerator e, coe_spanSingletonGenerator e⟩

end TauCeti

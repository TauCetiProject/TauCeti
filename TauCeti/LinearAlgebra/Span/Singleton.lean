/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Defs

/-!
# The generator of a cyclic submodule

The cyclic submodule `R ∙ m` of a module is generated, as a module, by `m` regarded as an element of
it (`Submodule.span_singleton_mk_eq_top`). This is the case of one vector of Mathlib's
`Submodule.span_span_coe_preimage`.
-/

public section

namespace Submodule

/-- The vector `m`, regarded as an element of `R ∙ m`, generates `R ∙ m`. -/
@[simp]
theorem span_singleton_mk_eq_top (R : Type*) {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (m : M) : span R {(⟨m, mem_span_singleton_self m⟩ : span R {m})} = ⊤ := by
  rw [← span_span_coe_preimage (R := R) (s := {m})]
  exact congrArg (span R) (Set.ext fun _ => Subtype.ext_iff)

end Submodule

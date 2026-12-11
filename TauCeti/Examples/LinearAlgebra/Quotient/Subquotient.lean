/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
import Mathlib.RingTheory.Ideal.Span

/-!
# Subquotients of a module: reference values

In the subquotient `(2) / (4)` of the ideals of `ℤ`, the class of `2` is nonzero, the class of `6`
equals the class of `2`, and the class of `4` vanishes.
-/

public section

namespace TauCeti.Examples

/-- In the subquotient `(2) / (4)` of `ℤ`, the class of `2` is nonzero, as `4` does not divide
`2`. -/
example : (Submodule.Quotient.mk ⟨2, Ideal.mem_span_singleton_self 2⟩ :
    (Ideal.span {(2 : ℤ)}).Subquotient (Ideal.span {4})) ≠ 0 := by
  rw [Ne, Submodule.Subquotient.mk_eq_zero_iff, Ideal.mem_span_singleton]
  decide

/-- In the subquotient `(2) / (4)` of `ℤ`, the classes of `6` and `2` agree, as `4` divides `6 - 2`,
and the class of `4` vanishes. -/
example : (Submodule.Quotient.mk ⟨6, Ideal.mem_span_singleton.2 ⟨3, rfl⟩⟩ :
      (Ideal.span {(2 : ℤ)}).Subquotient (Ideal.span {4})) =
        Submodule.Quotient.mk ⟨2, Ideal.mem_span_singleton_self 2⟩ ∧
    (Submodule.Quotient.mk ⟨4, Ideal.mem_span_singleton.2 ⟨2, rfl⟩⟩ :
      (Ideal.span {(2 : ℤ)}).Subquotient (Ideal.span {4})) = 0 := by
  rw [Submodule.Subquotient.mk_eq_mk_iff, Submodule.Subquotient.mk_eq_zero_iff]
  exact ⟨Ideal.mem_span_singleton.2 ⟨1, rfl⟩, Ideal.mem_span_singleton_self 4⟩

end TauCeti.Examples

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Functions modulo constants

The quotient of a function module by the constant functions preserves coordinate differences.
-/

public section

open Submodule

namespace TauCeti

/-- The module of functions on `ι` modulo the constant functions. -/
abbrev QuotientByConstants (R ι : Type*) [Ring R] :=
  (ι → R) ⧸ R ∙ (1 : ι → R)

/-- Two representatives of the same class modulo constants have the same coordinate
differences. -/
theorem sub_eq_sub_of_quotientByConstants_mk_eq {R ι : Type*} [Ring R] {v w : ι → R}
    (h : (Submodule.Quotient.mk v : QuotientByConstants R ι) = Submodule.Quotient.mk w)
    (i j : ι) : v i - v j = w i - w j := by
  obtain ⟨a, ha⟩ := mem_span_singleton.mp ((Submodule.Quotient.eq _).mp h)
  have hi := congrFun ha i
  have hj := congrFun ha j
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.sub_apply] at hi hj
  exact sub_eq_sub_iff_sub_eq_sub.mp (hi.symm.trans hj)

end TauCeti

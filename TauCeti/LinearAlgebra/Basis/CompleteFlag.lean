/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Flag
import Mathlib.Order.WellFounded

/-!
# Bases with the same complete flag

A basis `b` of a vector space `V`, indexed by `Fin n`, has a complete flag `b.toFlag`: the maximal
chain of the spans `b.flag k` of its initial segments. This file compares the flags of two bases.
They agree as maximal chains exactly when they agree member by member. By
`Module.Basis.flag_eq_flag_iff` this happens exactly when one basis is triangular with respect to
the other.

## Main results

* `Module.Basis.toFlag_eq_toFlag_iff`: `b.toFlag = e.toFlag` exactly when `b.flag = e.flag`.
-/

public section

namespace Module.Basis

variable {n : ℕ}

/-- Two bases have the same complete flag exactly when the spans of their initial segments
agree. -/
theorem toFlag_eq_toFlag_iff {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {b e : Basis (Fin n) K V} : b.toFlag = e.toFlag ↔ b.flag = e.flag := by
  rw [← SetLike.coe_set_eq, toFlag_carrier, toFlag_carrier,
    b.flag_strictMono.range_inj_of_wellFoundedLT e.flag_strictMono]

end Module.Basis

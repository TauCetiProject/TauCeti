/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Flag
import TauCeti.LinearAlgebra.Basis.Triangular
import Mathlib.Order.WellFounded

/-!
# Bases with the same complete flag

A basis `b` of a vector space `V`, indexed by `Fin n`, has a complete flag `b.toFlag`: the maximal
chain of the spans `b.flag k` of its initial segments. This file compares the flags of two bases.
They agree as maximal chains exactly when they agree member by member, and exactly when each basis
is triangular with respect to the other.

## Main results

* `Module.Basis.flag_eq_flag_iff`: `b` and `e` span the same subspaces step by step exactly when
  the matrix expressing `b` in `e` is upper triangular.
* `Module.Basis.toFlag_eq_toFlag_iff`: `b.toFlag = e.toFlag` exactly when `b.flag = e.flag`.
-/

public section

namespace Module.Basis

variable {n : ℕ}

/-- Two bases indexed by `Fin n` have the same flag exactly when the first is triangular with
respect to the second: each `b l` is a combination of `e 0, …, e l`. -/
theorem flag_eq_flag_iff {R M : Type*} [Semiring R] [IsDedekindFiniteMonoid R] [AddCommMonoid M]
    [Module R M] {b e : Basis (Fin n) R M} :
    b.flag = e.flag ↔ ∀ l i, l < i → e.repr (b l) i = 0 := by
  refine ⟨fun h l i hli ↦ ?_, fun h ↦ funext (b.flag_eq_of_triangular h)⟩
  have hl : b l ∈ e.flag l.succ := h ▸ b.self_mem_flag Fin.castSucc_lt_succ
  exact e.mem_flag_iff_repr_eq_zero.mp hl i (Fin.succ_le_castSucc_iff.mpr hli)

/-- Two bases have the same complete flag exactly when the spans of their initial segments
agree. -/
theorem toFlag_eq_toFlag_iff {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {b e : Basis (Fin n) K V} : b.toFlag = e.toFlag ↔ b.flag = e.flag := by
  rw [← SetLike.coe_set_eq, toFlag_carrier, toFlag_carrier,
    b.flag_strictMono.range_inj_of_wellFoundedLT e.flag_strictMono]

end Module.Basis

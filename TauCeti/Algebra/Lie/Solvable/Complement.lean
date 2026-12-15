/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Lie.CartanCriterion
import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.Algebra.Lie.Basic

/-!
# A complement modulo the solvable radical

For a finite-dimensional Lie algebra over a field of characteristic zero,
the quotient by the solvable radical has nondegenerate Killing form.
Every ideal in that quotient therefore has a complementary ideal, and
the two ideals commute.
-/

public section

open LieAlgebra

namespace LieIdeal

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]

/-- Every element has the same action on a given ideal modulo the radical
as some element of that ideal. -/
theorem exists_sub_lie_mem_radical [CharZero k] (I : LieIdeal k L) (x : L) :
    ∃ y ∈ I, ∀ z ∈ I, ⁅x - y, z⁆ ∈ radical k L := by
  let R := radical k L
  let J := I.map R.mkQ
  have hc := J.isCompl_killingCompl
  have h : R.mkQ x ∈ J ⊔ J.killingCompl := hc.sup_eq_top.ge (LieSubmodule.mem_top _)
  obtain ⟨u, hu, v, hv, he⟩ := (LieSubmodule.mem_sup _ _ (R.mkQ x)).mp h
  obtain ⟨y, rfl⟩ := LieIdeal.mem_map_of_surjective R.surjective_mkQ hu
  refine ⟨y, y.property, ?_⟩
  intro z hz
  rw [← LieIdeal.mkQ_eq_zero (radical k L), LieHom.map_lie, map_sub, ← he,
    add_sub_cancel_left]
  exact LieIdeal.lie_eq_zero_of_disjoint hc.disjoint.symm hv (LieIdeal.mem_map hz)

end LieIdeal

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Unipotent matrices commuting with the matrix units

A matrix commuting with every off-diagonal matrix unit is scalar
(`Matrix.mem_range_scalar_of_commute_single`). Over a reduced ring the only unipotent scalar matrix
is the identity, so a unipotent matrix commuting with every off-diagonal matrix unit is the
identity (`Matrix.eq_one_of_isNilpotent_sub_one_of_commute_single`).
-/

public section

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R] [IsReduced R]

/-- A unipotent matrix over a reduced ring which commutes with every off-diagonal matrix unit is
the identity. -/
theorem eq_one_of_isNilpotent_sub_one_of_commute_single {M : Matrix n n R}
    (hM : IsNilpotent (M - 1)) (h : Pairwise fun i j ↦ Commute (single i j 1) M) : M = 1 := by
  obtain ⟨c, rfl⟩ := mem_range_scalar_of_commute_single h
  cases isEmpty_or_nonempty n
  · exact Subsingleton.elim _ _
  have hc : IsNilpotent (c - 1) := by
    rwa [← map_one (scalar n), ← map_sub, IsNilpotent.map_iff fun _ _ h ↦ scalar_inj.1 h] at hM
  rw [sub_eq_zero.1 hc.eq_zero, map_one]

end Matrix

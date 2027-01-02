/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Spaces of dimension at most one over `ZMod 2`

The only nonzero scalar of `ZMod 2` is `1`, so a vector space of dimension at most one over
`ZMod 2` has at most one nonzero vector (`TauCeti.ZModModule.eq_of_ne_zero_of_rank_le_one`). This is
how a cohomology group modulo two of dimension at most one is used: two nonzero classes are equal.
-/

public section

namespace TauCeti.ZModModule

/-- Two nonzero vectors of a space of dimension at most one over `ZMod 2` are equal. -/
theorem eq_of_ne_zero_of_rank_le_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (h : Module.rank (ZMod 2) V ≤ 1) {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) : x = y := by
  obtain ⟨v, hv⟩ := rank_le_one_iff.1 h
  have hone (r : ZMod 2) (hr : r ≠ 0) : r = 1 := by revert r; decide
  have key {z : V} (hz : z ≠ 0) : z = v := by
    obtain ⟨r, rfl⟩ := hv z
    rw [hone r (left_ne_zero_of_smul hz), one_smul]
  exact (key hx).trans (key hy).symm

end TauCeti.ZModModule

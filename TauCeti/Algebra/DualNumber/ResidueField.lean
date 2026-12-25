/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DualNumber
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# The residue field of the dual numbers

Over a field `K`, the dual numbers `K[ε]` form a local ring whose maximal ideal is `(ε)`
(`DualNumber.maximalIdeal_eq_span_singleton_eps`), so `ε` reduces to `0` in the residue field
(`DualNumber.residue_eps`).
-/

public section

namespace DualNumber

/-- Over a field, `ε` reduces to `0` in the residue field of the dual numbers. -/
@[simp]
theorem residue_eps {K : Type*} [Field K] : IsLocalRing.residue K[ε] ε = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, maximalIdeal_eq_span_singleton_eps]
  exact Ideal.mem_span_singleton_self _

end DualNumber

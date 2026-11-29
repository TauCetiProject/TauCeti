/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Topology.Algebra.TopologicallyNilpotent

/-!
# The Gelfand radius and topological nilpotence

In a seminormed ring, the powers of an element tend to zero exactly when its Gelfand radius
is strictly less than one. No completeness or separation assumption is needed.
-/

public section

open Filter Topology

namespace TauCeti

/-- In a seminormed ring, the powers of an element tend to zero exactly when its Gelfand radius
is strictly less than one. The forward direction uses Mathlib's
`gelfandRadius_pow_le_norm_pow`; the reverse direction uses
`norm_pow_le_mul_pow_of_gelfandRadius_lt` to bound the powers by a decaying geometric sequence. -/
theorem isTopologicallyNilpotent_iff_gelfandRadius_lt_one {A : Type*} [SeminormedRing A]
    (a : A) : IsTopologicallyNilpotent a ↔ gelfandRadius a < 1 := by
  rw [IsTopologicallyNilpotent, tendsto_zero_iff_norm_tendsto_zero]
  constructor
  · intro h
    have hsmall : ∀ᶠ n : ℕ in atTop, ‖a ^ n‖ < 1 := h.eventually_lt_const one_pos
    obtain ⟨n, hn, hnorm⟩ := (eventually_ne_atTop 0 |>.and hsmall).exists
    exact (pow_lt_one_iff_of_nonneg (gelfandRadius_nonneg a) hn).1
      ((gelfandRadius_pow_le_norm_pow a hn).trans_lt hnorm)
  · intro h
    obtain ⟨r, hr, hr₁⟩ := exists_between h
    obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt a hr
    have hr₀ := (gelfandRadius_nonneg a).trans hr.le
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).const_mul C
    exact squeeze_zero (fun n ↦ norm_nonneg (a ^ n)) hC (by simpa using hlim)

end TauCeti

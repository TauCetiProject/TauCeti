/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable
public import TauCeti.NumberTheory.Discrepancy.Star
import TauCeti.NumberTheory.Discrepancy.Rotation

/-!
# Star discrepancy of badly approximable rotations

For a badly approximable rotation angle, the first `N` orbit points have star discrepancy
`O(log N / N)` uniformly in the starting point. The theorem
`TauCeti.exists_natCast_mul_starDiscrepancy_fract_le_log_of_badlyApproximable` follows
because a uniform bound on the partial quotients bounds their averages. We use the
star discrepancy form of H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo
Methods*, Corollary 3.4, p. 27, proved in `TauCeti.NumberTheory.Discrepancy.Rotation`.
-/

public section

namespace TauCeti

open Finset

/-- For badly approximable `α`, the first `N ≥ 2` fractional parts of `x + j α`, starting at
`j = 0`, have size-weighted star discrepancy at most `C log N`, where `C` depends only on `α`. -/
theorem exists_natCast_mul_starDiscrepancy_fract_le_log_of_badlyApproximable
    {α : ℝ} (hα : BadlyApproximable α) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ x : ℝ,
      N * starDiscrepancy (fun j : Fin N ↦ Int.fract (x + j * α)) ≤ C * Real.log N := by
  obtain ⟨K, hK⟩ := hα.exists_partQuot_le
  exact hα.irrational.exists_natCast_mul_starDiscrepancy_fract_le_log
    ⟨K, fun m ↦ by
      simpa only [card_range, nsmul_eq_mul, mul_comm (m : ℝ)] using
        sum_le_card_nsmul (range m) (fun k ↦ (α.partQuot k : ℝ)) (K : ℝ)
          fun k _ ↦ Nat.cast_le.mpr (hK k)⟩

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.LFunction.GRH
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.FromMainInequality
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Nonvanishing

/-!
# Dirichlet GRH from the admissible main inequality

The reduction needs only one suitably scaled witness of the main inequality at each large
cutoff, for each fixed quadratic parameter pair and each small positive exponent loss. The
remainder estimate and the one-sided criterion then give Dirichlet GRH at every level.

The passage from the main inequality to the prime remainder and then to nonvanishing is due
to `New.grh` in [lsernau/grh-lean, `New/Reduction/OneSidedBound.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean
-/

public section

open Filter
open scoped NNReal

namespace TauCeti.OneSidedBound

/-- Dirichlet GRH follows if each quadratic parameter pair and each small exponent loss admit
witnesses of the main inequality at all sufficiently large integer cutoffs. The witnesses
must have the indicated growth of the two larger scales, but need not exhaust the admissible
data or share a uniform starting cutoff. -/
theorem grh_of_eventually_exists_main_inequality
    (hmain : ∀ (P : Parameters) (ε : ℝ), ε ∈ Set.Ioo 0 (1 / 100) →
      ∀ᶠ x : ℕ in atTop, ∃ (vacuumBound : ℝ≥0) (D : AdmissibleData P vacuumBound x),
        (x : ℝ) ^ (ε / 6) - 1 ≤ Real.log D.x₁ ∧ Real.log D.b ≤ (x : ℝ) ^ ε + 1 ∧
          D.MainInequality) : GRH := by
  rw [grh_def]
  intro N _ χ
  apply χ.dirichletGRH_iff_zeroFreeRightOf.mpr
  exact forall_zeroFreeRightOf_LFunction_of_primeRemainder_le
    (fun P ↦ P.eventually_primeRemainder_le_rpow_of_eventually_exists_main_inequality (hmain P)) N χ

end TauCeti.OneSidedBound

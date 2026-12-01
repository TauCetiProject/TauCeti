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
# Dirichlet GRH from the theta-lift inequality

The aggregate inequality on a suitable datum at each large integer cutoff suffices for
Dirichlet GRH. The deduction uses decay at the second cutoff, floor interpolation at the
first cutoff, and the residue-class nonvanishing criterion. The choice of datum may depend
on the cutoff and on the desired exponent loss.

This implication follows the reduction of `New.grh` in
[lsernau/grh-lean, `New/Reduction/OneSidedBound.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean
-/

public section

open Filter Real
open scoped NNReal

namespace TauCeti.OneSidedBound

/-- Suppose that for each parameter pair and each sufficiently small positive scale exponent,
every sufficiently large integer `x` admits a datum satisfying the main inequality. The
second cutoff must have logarithm at least `x ^ (ε / 6) - 1`, while the logarithm of the large
cutoff must be at most `x ^ ε + 1`. Then the generalized Riemann hypothesis holds for all
Dirichlet characters, including imprimitive ones. -/
theorem grh_of_main_inequality
    (hmain : ∀ P : Parameters, ∃ vacuumBound : ℝ≥0, ∀ ε : ℝ, 0 < ε → ε < 1 / 100 →
      ∀ᶠ x : ℕ in atTop, ∃ D : AdmissibleData P vacuumBound x,
        (x : ℝ) ^ (ε / 6) - 1 ≤ log D.x₁ ∧ log D.b ≤ (x : ℝ) ^ ε + 1 ∧
          D.SatisfiesMainInequality) : GRH := by
  have hR (P : Parameters) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ y : ℝ in atTop, primeRemainder P.d P.q₀ y ≤ y ^ (-(1 / 2) + ε) := by
    obtain ⟨_, hP⟩ := hmain P
    exact P.eventually_primeRemainder_le_rpow_of_main_inequality hP ε hε
  rw [grh_def]
  intro N _ χ
  exact (χ.dirichletGRH_iff_zeroFreeRightOf).mpr
    (forall_zeroFreeRightOf_LFunction_of_primeRemainder_le hR N χ)

end TauCeti.OneSidedBound

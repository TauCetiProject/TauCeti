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

For Dirichlet GRH, it suffices to find admissible data satisfying the main inequality with an
arbitrarily small upper growth exponent for `log b` and some positive lower growth exponent
for `log x₁`. The deduction uses decay at the second cutoff, floor interpolation at the
first cutoff, and the residue-class nonvanishing criterion.

This implication follows the reduction of `New.grh` in
[lsernau/grh-lean, `New/Reduction/OneSidedBound.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean
-/

public section

namespace TauCeti.OneSidedBound

/-- Suppose that for every parameter pair and positive `ε` there is a positive `η` so that
at each sufficiently large integer `x` one can find a datum satisfying the main inequality
with `x ^ η - 1 ≤ log x₁` and `log b ≤ x ^ ε + 1`. The vacuum bound may vary with the datum.
Then the generalized Riemann hypothesis holds for all Dirichlet characters, including
imprimitive ones. -/
theorem grh_of_main_inequality
    (hmain : ∀ (P : Parameters) (ε : ℝ), 0 < ε →
      ∃ η > 0, P.HasMainInequalityData ε η) : GRH := by
  rw [grh_def]
  intro N _ χ
  exact (χ.dirichletGRH_iff_zeroFreeRightOf).mpr
    (forall_zeroFreeRightOf_LFunction_of_primeRemainder_le
      (fun P ↦ P.eventually_primeRemainder_le_rpow_of_main_inequality_data (hmain P)) N χ)

end TauCeti.OneSidedBound

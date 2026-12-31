/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.ZeroFree

/-!
# Checks for the Hermite–Biehler property of Dirac-system solutions

At `t = 0` the fundamental matrix is the identity, so `E(0, ·) = 1` and the Dirichlet function
`F(0, ·) = -i` are constant, and a constant has `|H#| = |H|` (`TauCeti.not_isHermiteBiehler_const`):
the hypothesis `t > 0` of `TauCeti.isHermiteBiehler_diracFundamentalMatrix` is needed
(`TauCeti.Examples.HermiteBiehler.not_isHermiteBiehler_diracFundamentalMatrix_zero`).

The linear checks `z + i` and `z - i` are in
`TauCeti.Examples.Analysis.Complex.HermiteBiehlerChecks`.
-/

public section

open Complex

namespace TauCeti.Examples.HermiteBiehler

/-- At `t = 0` neither `E(0, ·) = 1` nor `F(0, ·) = -i` is Hermite–Biehler. -/
theorem not_isHermiteBiehler_diracFundamentalMatrix_zero (q : ℝ → ℂ) (j : Fin 2) :
    ¬ IsHermiteBiehler fun z ↦
      diracFundamentalMatrix q 0 z 0 j - I * diracFundamentalMatrix q 0 z 1 j := by
  fin_cases j <;> simpa using not_isHermiteBiehler_const _

end TauCeti.Examples.HermiteBiehler

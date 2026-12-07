/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gibbs.Metropolis
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The Metropolis chain on two states

On two states with the exchange proposal and the energy `U = (0, 1)`, the Metropolis matrix at
inverse temperature `β` has rows `(1 - exp (-β), exp (-β))` and `(1, 0)`: the uphill move is
accepted with probability `exp (-β)` and the downhill move always. Detailed balance with respect
to the Gibbs law then reads `π_β{0} exp (-β) = π_β{1}`.
-/

public section

open MeasureTheory Real

namespace TauCeti.Examples.MetropolisTwoState

/-- The exchange proposal on two states. -/
noncomputable abbrev q : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]

/-- The energy `(0, 1)` on two states. -/
noncomputable abbrev U : Fin 2 → ℝ := ![0, 1]

/-- The Metropolis matrix of the exchange proposal and the energy `(0, 1)`. -/
theorem metropolisMatrix_eq (β : ℝ) :
    metropolisMatrix q U β = !![1 - exp (-β), exp (-β); 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [acceptRejectMatrix_apply, Fin.sum_univ_two]

/-- Detailed balance for the two-state Metropolis chain: the Gibbs flux `π_β{0} exp (-β)` uphill
equals the flux `π_β{1} * 1` downhill. -/
theorem gibbs_real_zero_mul_exp_neg (β : ℝ) :
    (gibbs U β).real {0} * exp (-β) = (gibbs U β).real {1} := by
  simp only [gibbs_real_singleton, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, neg_zero, exp_zero]
  ring

end TauCeti.Examples.MetropolisTwoState

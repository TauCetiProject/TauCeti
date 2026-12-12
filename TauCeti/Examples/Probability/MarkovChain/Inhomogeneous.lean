/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

import TauCeti.Probability.Kernel.Composition.Inhomogeneous
import TauCeti.Probability.MarkovChain.Examples.Cycle

/-!
# Chronological order in an inhomogeneous chain

On two states, first resetting to `0` and then exchanging the states resets to `1`.
Exchanging first and then resetting to `0` resets to `0`. Thus the order of the transitions
matters even when each product has identical rows.
-/

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

-- Reset to `0`, then exchange: every starting state ends at `1`.
example :
    inhomProd (fun k ↦ if k = 0 then Kernel.const (Fin 2) (Measure.dirac 0)
      else cycleKernel 2) 0 2 = Kernel.const (Fin 2) (Measure.dirac 1) := by
  ext x : 1
  simp [inhomProd_two, Measure.dirac_bind (cycleKernel 2).measurable]

-- Exchange, then reset to `0`: every starting state ends at `0`.
example :
    inhomProd (fun k ↦ if k = 0 then cycleKernel 2
      else Kernel.const (Fin 2) (Measure.dirac 0)) 0 2 =
        Kernel.const (Fin 2) (Measure.dirac 0) := by
  simp [inhomProd_two, Kernel.const_comp']

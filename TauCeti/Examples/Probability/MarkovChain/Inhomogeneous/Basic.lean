/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Inhomogeneous.Basic
import TauCeti.Probability.MarkovChain.Examples.Cycle

/-!
# Inhomogeneous chains on two states

Three checks of products of transition kernels and of weak ergodicity on `Fin 2`.

* The order of the transitions matters: first resetting to `0` and then exchanging the two
  states resets to `1`, while exchanging first and then resetting to `0` resets to `0`.
* The identity kernels are not weakly ergodic: the chain never moves, so the coefficient of every
  interval is `1`.
* The chain that resets to `0` at even times and to `1` at odd times is weakly ergodic, by the
  block criterion with blocks of length one: every transition has identical rows, so every block
  coefficient is `0`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability

namespace TauCeti.Examples.Inhomogeneous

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

/-- The identity kernels on two states are not weakly ergodic. -/
theorem not_isWeaklyErgodic_id : ¬IsWeaklyErgodic fun _ ↦ (Kernel.id : Kernel (Fin 2) (Fin 2)) := by
  have h (t : ℕ) : (Kernel.id : Kernel (Fin 2) (Fin 2)).tvBetweenStarts t = 1 := by
    simpa only [Kernel.tvBetweenStarts_def, ← Kernel.one_def, one_pow] using
      (Kernel.id : Kernel (Fin 2) (Fin 2)).tvBetweenStarts_zero
  rw [isWeaklyErgodic_const_iff, funext h, tendsto_const_nhds_iff]
  exact one_ne_zero

/-- The kernel at time `k` that resets the chain to `0` for even `k` and to `1` for odd `k`. -/
noncomputable abbrev reset (k : ℕ) : Kernel (Fin 2) (Fin 2) :=
  Kernel.const (Fin 2) (Measure.dirac (if Even k then 0 else 1))

/-- Resetting alternately to `0` and to `1` is weakly ergodic. -/
theorem isWeaklyErgodic_reset : IsWeaklyErgodic reset := by
  refine isWeaklyErgodic_iff_exists_strictMono.2 ⟨id, strictMono_id, ?_⟩
  have h (j : ℕ) : (reset j).dobrushinCoeff = 0 :=
    (Kernel.tvBetweenStarts_one_eq_zero_iff _).2 fun _ _ ↦ rfl
  simp [h, summable_const_iff]

end TauCeti.Examples.Inhomogeneous

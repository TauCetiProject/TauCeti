/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Ising.PlusState
import TauCeti.Probability.Gibbs.Ising.HighTemperature
import TauCeti.Probability.Gibbs.Ising.Magnetization
import TauCeti.Probability.Gibbs.Ising.OneDimension

/-!
# Examples: the magnetization of the plus state

* **Dimension one.** The Gibbs measure is unique at every temperature, so without external field the
  plus state gives a spin the value `+1` with probability `1 / 2`
  (`TauCeti.Examples.Ising.measureReal_plusOn_eq_half_one`): there is no spontaneous magnetization.
* **High temperature.** The same holds in dimension `d` when `2 d tanh β < 1`
  (`TauCeti.Examples.Ising.measureReal_plusOn_eq_half_of_tanh`).
-/

public section

open MeasureTheory

namespace TauCeti.Examples.Ising

variable {d : ℕ} {β : ℝ}

/-- **Check: no spontaneous magnetization in dimension one.** -/
theorem measureReal_plusOn_eq_half_one (hβ : 0 ≤ β) {μ : Measure (IsingConfig 1)}
    (hμ : IsPlusState 1 β 0 μ) : μ.real (plusOn {0}) = 1 / 2 :=
  (existsUnique_isIsingGibbs_iff_measureReal_plusOn_eq_half hβ hμ).1
    (existsUnique_isIsingGibbs_one β 0)

/-- **Check: no spontaneous magnetization at high temperature.** -/
theorem measureReal_plusOn_eq_half_of_tanh (hβ : 0 ≤ β) (h : 2 * d * Real.tanh β < 1)
    {μ : Measure (IsingConfig d)} (hμ : IsPlusState d β 0 μ) : μ.real (plusOn {0}) = 1 / 2 :=
  (existsUnique_isIsingGibbs_iff_measureReal_plusOn_eq_half hβ hμ).1
    (existsUnique_isIsingGibbs_of_tanh 0 (by rwa [abs_of_nonneg hβ]))

end TauCeti.Examples.Ising

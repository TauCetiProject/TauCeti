/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.BirkhoffSum.BowenProperty
public import TauCeti.Dynamics.Entropy.Pressure
public import TauCeti.Dynamics.SymbolicDynamics.Shift
public import Mathlib.Topology.ContinuousMap.Defs
public import Mathlib.Topology.MetricSpace.PiNat
import TauCeti.Dynamics.Entropy.Pressure.Specification
import TauCeti.Dynamics.SymbolicDynamics.Expansive
import TauCeti.Examples.Dynamics.Specification.FullShift

/-!
# Uniform bounds for pressure sums on the one-sided full shift

For the metric `dist x y = (1/2)^n` on `ℕ → α`, where `n` is the first coordinate at which `x` and
`y` differ, the one-sided full shift over a finite discrete alphabet is positively expansive and has
strong specification. So the pressure sums of a continuous potential with the Bowen property and
pressure `P` are comparable with `exp (n P)`, with constants independent of `n`.
-/

public section

open Dynamics Set SymbolicDynamics.FullShift

namespace TauCeti.Examples

/-- **Check: pressure sums on the one-sided full shift.** On the full shift over a finite nonempty
alphabet, the pressure sums of a continuous potential with the Bowen property and pressure `P` lie
between `C⁻¹ exp (n P)` and `C exp (n P)` at every small scale. -/
theorem exists_forall_pressureNetSum_shift_mem_Icc {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] [Finite α] [Nonempty α] :
    letI := PiNat.metricSpace (E := fun _ : ℕ ↦ α)
    ∀ φ : C(ℕ → α, ℝ), HasBowenProperty (shift (1 : ℕ)) φ → ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ C ≥ 1, ∀ n : ℕ, pressureNetSum (shift (1 : ℕ)) φ {p | dist p.1 p.2 ≤ ε} n ∈
        Icc (ENNReal.ofReal (C⁻¹ * Real.exp (n * (topologicalPressure (shift (1 : ℕ)) φ).toReal)))
          (ENNReal.ofReal
            (C * Real.exp (n * (topologicalPressure (shift (1 : ℕ)) φ).toReal))) := by
  let := PiNat.metricSpace (E := fun _ : ℕ ↦ α)
  intro φ hφ
  exact isPositivelyExpansive_shift_piNat.exists_forall_pressureNetSum_mem_Icc (by norm_num)
    (continuous_shift _) hasStrongSpecification_shift_piNat.hasWeakSpecification φ hφ

end TauCeti.Examples

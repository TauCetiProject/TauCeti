/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Expansive
public import TauCeti.Dynamics.SymbolicDynamics.Expansive

/-!
# Small generators for expansive maps: the one-sided binary shift

The first-coordinate partition has atom diameter at most `1/2` for the metric
`PiNat.metricSpace`. As the shift is positively expansive at scale `3/4`, the forward
first-coordinate labels generate the full product σ-algebra. Its entropy rate therefore computes
the Kolmogorov–Sinai entropy of every invariant probability of the shift.
-/

public section

open MeasureTheory SymbolicDynamics.FullShift

namespace TauCeti.Examples

/-- For every invariant probability of the binary full shift, the rate of the first-coordinate
partition is the full Kolmogorov–Sinai entropy. -/
theorem measureEntropy_shiftNatBool_eq_partitionEntropyRate_coordZero
    {μ : Measure (ℕ → Bool)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (shift (1 : ℕ)) μ μ) :
    measureEntropy μ (shift (1 : ℕ)) = partitionEntropyRate μ (shift (1 : ℕ)) (fun x ↦ x 0) := by
  let : MetricSpace (ℕ → Bool) := PiNat.metricSpace (E := fun _ : ℕ ↦ Bool)
  have hExp : IsPositivelyExpansive (shift (1 : ℕ) : (ℕ → Bool) → ℕ → Bool) (3 / 4) :=
    isPositivelyExpansive_shift_piNat
  refine hExp.measureEntropy_eq_partitionEntropyRate_of_finite hμ (measurable_pi_apply 0)
    fun x y hxy ↦ ?_
  have hcyl : x ∈ PiNat.cylinder y 1 :=
    PiNat.mem_cylinder_iff.mpr fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      exact hxy
  have hdist := PiNat.mem_cylinder_iff_dist_le.mp hcyl
  exact hdist.trans (by norm_num)

end TauCeti.Examples

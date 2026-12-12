/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.Equilibrium
public import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# The equilibrium excess law of exponential increments

The equilibrium excess-life law of an increment law `F` of mean `μ` has density `P(T > s) / μ` on
the positive half-line; for a nonlattice law it is the limiting law of the excess `E_t` as
`t → ∞`. For the exponential law of rate `r` this density is `r e^{-r s}`, so the equilibrium
excess law is the exponential law itself. The excess of an exponential renewal process has the
exponential law at every deterministic time
(`TauCeti.Probability.hasLaw_renewalExcess_expMeasure`), so the process is already in
equilibrium at time zero: the excess-life limit theorem holds exactly, with no passage to the
limit.

## Main statements

* `TauCeti.Probability.equilibriumExcessLaw_nnrealExpMeasure`: the equilibrium excess law of
  `nnrealExpMeasure r` is `expMeasure r`, for every rate.

## References

* William Feller, *An Introduction to Probability Theory and Its Applications*, vol. II,
  second edition, Wiley, 1971, Chapter XI, §4.
* V. Tassion, *Applied Stochastic Processes*, ETH Zürich lecture notes (2025), Section 6.8.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-- **The exponential law is its own equilibrium excess law.** For the exponential law of
rate `r` on `ℝ≥0`, the equilibrium excess density `P(T > s) / 𝔼 T = r e^{-r s}` is the
exponential density. At a nonpositive rate both measures are zero. -/
@[simp]
theorem equilibriumExcessLaw_nnrealExpMeasure (r : ℝ) :
    (nnrealExpMeasure r).equilibriumExcessLaw = expMeasure r := by
  rcases le_or_gt r 0 with hr | hr
  · simp [nnrealExpMeasure_def, expMeasure_of_nonpos hr]
  rw [Measure.equilibriumExcessLaw_def, expMeasure_eq_withDensity_restrict_Ioi]
  refine withDensity_congr_ae ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t (ht : 0 < t)
  -- The tail `P(T > t) = e^{-r t}` is read off the exponential law on `ℝ`.
  have htail : nnrealExpMeasure r {u | t < (u : ℝ)} = ENNReal.ofReal (Real.exp (-(r * t))) := by
    rw [← preimage_ofPred_eq, Ioi_def,
      ← Measure.map_apply measurable_coe_nnreal_real measurableSet_Ioi, nnrealExpMeasure_map_coe,
      measure_Ioi_expMeasure hr, ite_eq_left ht.le]
  -- The mean is `1 / r`, so the density `r e^{-r t}` remains.
  rw [htail, lintegral_coe_nnrealExpMeasure, exponentialPDF_eq, ite_eq_left ht.le,
    ENNReal.ofReal_inv_of_pos hr, inv_inv, ENNReal.ofReal_mul hr.le]

end TauCeti.Probability

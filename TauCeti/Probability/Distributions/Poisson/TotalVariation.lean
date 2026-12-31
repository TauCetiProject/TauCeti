/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Coupling
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Total variation between Poisson laws

A Poisson variable of mean `s ≥ r` is the sum of one of mean `r` and an independent one of mean
`s - r`. The two differ exactly when the increment is nonzero, which has probability
`1 - e^{-(s - r)}`; so half the total variation distance of the two laws is at most
`1 - e^{-|r - s|}`, and in particular at most `|r - s|`.

Total variation is Mathlib's `MeasureTheory.tvDist`, which on probability measures takes values in
`[0, 2]`.

## Main results

* `TauCeti.Probability.tvDist_poissonMeasure_le`: `tvDist Po(r) Po(s) ≤ 2 (1 - e^{-|r - s|})`.
* `TauCeti.Probability.tendsto_tvDist_poissonMeasure`: if the means converge, then the Poisson laws
  converge in total variation.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace TauCeti.Probability

/-- The bound of `tvDist_poissonMeasure_le` for ordered means. -/
private theorem tvDist_poissonMeasure_le_of_le {r s : ℝ≥0} (hrs : r ≤ s) :
    tvDist Po(r) Po(s) ≤ 2 * (1 - Real.exp (-((s : ℝ) - r))) := by
  -- Couple `x` of law `Po(r)` with `x + y`, for an independent `y` of law `Po(s - r)`.
  have h := tvDist_map_le_two_mul_measureReal_ne (P := Po(r).prod Po(s - r))
    (X := Prod.fst) (Y := fun z ↦ z.1 + z.2) (by fun_prop) (by fun_prop)
  have hsum : (Po(r).prod Po(s - r)).map (fun z ↦ z.1 + z.2) = Po(s) := by
    rw [← Measure.conv, poissonMeasure_conv_poissonMeasure, add_tsub_cancel_of_le hrs]
  have hne : {z : ℕ × ℕ | z.1 ≠ z.1 + z.2} = Prod.snd ⁻¹' {0}ᶜ := by
    ext z
    simp
  rwa [hsum, measurePreserving_fst.map_eq, hne,
    measurePreserving_snd.measureReal_preimage (by measurability),
    probReal_compl_eq_one_sub (measurableSet_singleton 0), poissonMeasure_real_singleton_zero,
    NNReal.coe_sub hrs] at h

/-- **Poisson laws are Lipschitz in the mean.** Half the total variation distance between the
Poisson laws of means `r` and `s` is at most `1 - e^{-|r - s|}`. -/
theorem tvDist_poissonMeasure_le (r s : ℝ≥0) :
    tvDist Po(r) Po(s) ≤ 2 * (1 - Real.exp (-|(r : ℝ) - s|)) := by
  rcases le_total r s with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h))]
    exact tvDist_poissonMeasure_le_of_le h
  · rw [tvDist_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h))]
    exact tvDist_poissonMeasure_le_of_le h

/-- **Poisson laws are continuous in the mean**, in total variation: if `r i → s`, then the
distance between the Poisson laws of means `r i` and `s` tends to `0`. -/
theorem tendsto_tvDist_poissonMeasure {ι : Type*} {l : Filter ι} {r : ι → ℝ≥0} {s : ℝ≥0}
    (h : Tendsto r l (𝓝 s)) : Tendsto (fun i ↦ tvDist Po(r i) Po(s)) l (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun i ↦ tvDist_poissonMeasure_le (r i) s) ?_
  simpa using
    (((NNReal.tendsto_coe.2 h).sub_const (s : ℝ)).abs.neg.rexp.const_sub 1).const_mul 2

end TauCeti.Probability

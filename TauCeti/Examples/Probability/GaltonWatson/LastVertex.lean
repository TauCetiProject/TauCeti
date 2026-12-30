/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Tree.Plane.Interpolated.Height
import TauCeti.Examples.Probability.GaltonWatson.ConditionedOffspring
import TauCeti.Examples.Probability.GaltonWatson.LocalLimit.Basic
import TauCeti.Probability.GaltonWatson.LastVertex
import TauCeti.Topology.UnitInterval.Half

/-!
# Examples: the last vertex of a large size-conditioned tree

Worked cases of the limit law of the depth `H_{n - 1}` of the last vertex of a critical
Bienaymé–Galton–Watson tree conditioned to have `n` vertices
(`MeasureTheory.Measure.tendsto_sizeConditionedLaw_le_heights_getD_size_sub_one`), and of its
negligibility with respect to every scale that tends to infinity
(`MeasureTheory.Measure.tendsto_sizeConditionedLaw_le_heights_getD_size_sub_one_nhds_zero`).

* The conventions `H_n = 0` and `H_n = H_{n - 1}` for the height function give the same scaling
  limits: divided by `√n`, the two interpolations differ by a quantity that tends to `0` in
  probability.
* For the uniform plane tree with `n` vertices, `P(H_{n - 1} ≥ m) → (m + 1) 2 ^ (-m)`.
* For a critical law of infinite variance, `H_{n - 1}` is negligible with respect to `log n`.
* The point mass at `1` has to be excluded.
-/

public section

open Filter MeasureTheory Measure ProbabilityTheory TauCeti TauCeti.PlaneTree
open unitInterval (half)
open scoped ENNReal Topology

namespace TauCeti.Examples.GaltonWatsonLastVertex

open ConditionedOffspring
open GaltonWatsonLocalLimit
  (offspringMean_geometricMeasure_half offspringSpan_geometricMeasure_half)

/-! ### The endpoint convention -/

-- The usual height function takes the value `0` after the last vertex. Repeating the depth
-- `H_{n - 1}` of the last vertex instead moves the function by at least `ε √n` with probability
-- tending to `0`, so after division by `√n` both conventions have the same limits.
example (ν : Measure ℕ) [IsProbabilityMeasure ν] (hcrit : ν.offspringMean = 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun j : ℕ ↦ ν.sizeConditionedLaw (ν.offspringSpan * j + 1)
      {t | ε * √(ν.offspringSpan * j + 1 : ℕ) ≤ dist
        (interpolate t.size fun k ↦ (t.heights.getD (min k (t.size - 1)) 0 : ℝ))
        t.heightFunction}) atTop (𝓝 0) := by
  simp only [dist_interpolate_heights_heightFunction]
  exact tendsto_sizeConditionedLaw_le_heights_getD_size_sub_one_nhds_zero ν hcrit
    ((Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_offspringSpan_mul_add_one (by simp [hcrit])))).const_mul_atTop hε)

/-! ### Uniform plane trees -/

-- In the uniform plane tree with `n` vertices, the last vertex has depth at least `m` with
-- probability tending to `(m + 1) 2 ^ (-m)`.
example (m : ℕ) :
    Tendsto (fun j : ℕ ↦ (geometricMeasure half).sizeConditionedLaw (j + 1)
      {t | m ≤ t.heights.getD (t.size - 1) 0}) atTop (𝓝 ((m + 1) * 2⁻¹ ^ m)) := by
  have h := tendsto_sizeConditionedLaw_le_heights_getD_size_sub_one _
    offspringMean_geometricMeasure_half
    (Probability.geometricMeasure_singleton_ne_one unitInterval.half_ne_zero
      unitInterval.half_ne_one 1) m
  have h0 : geometricMeasure half {0} = 2⁻¹ := by
    simpa using Probability.geometricMeasure_half_singleton 0
  have h0' : geometricMeasure half {0}ᶜ = 2⁻¹ := by
    rw [prob_compl_eq_one_sub (measurableSet_singleton 0), h0, ENNReal.one_sub_inv_two]
  simp only [offspringSpan_geometricMeasure_half, one_mul, h0, h0'] at h
  convert h using 2
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel]
    ring

/-! ### Infinite variance -/

-- For the critical law `heavyLaw`, whose variance is infinite, the depth of the last vertex is
-- negligible even with respect to `log n`.
example :
    Tendsto (fun j : ℕ ↦ heavyLaw.sizeConditionedLaw (j + 1)
      {t | Real.log (j + 1 : ℕ) ≤ t.heights.getD (t.size - 1) 0}) atTop (𝓝 0) := by
  simpa only [offspringSpan_heavyLaw, one_mul] using
    tendsto_sizeConditionedLaw_le_heights_getD_size_sub_one_nhds_zero heavyLaw
      offspringMean_heavyLaw (c := fun j ↦ Real.log (j + 1 : ℕ))
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))

/-! ### The point mass at `1` -/

-- For the point mass at `1` every conditioned law is `0`, so the probabilities in the limit theorem
-- are `0`, while its formula gives `1` for every `m`.
example (m : ℕ) :
    (∀ n, (dirac 1).sizeConditionedLaw n {t | m ≤ t.heights.getD (t.size - 1) 0} = 0) ∧
      (dirac 1 : Measure ℕ) {0}ᶜ ^ m +
        m * (dirac 1 : Measure ℕ) {0} * (dirac 1 : Measure ℕ) {0}ᶜ ^ (m - 1) = 1 := by
  refine ⟨fun n ↦ ?_, by simp⟩
  rw [sizeConditionedLaw_eq_zero_of_apply_singleton_zero_eq_zero (by simp), FunLike.coe_zero,
    Pi.zero_apply]

end TauCeti.Examples.GaltonWatsonLastVertex

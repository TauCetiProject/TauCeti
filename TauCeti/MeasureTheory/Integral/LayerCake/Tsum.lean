/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Layercake
-- Proof-only: the layer-cake formula in `ℝ≥0∞`.
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
-- Proof-only: hinge costs as integrals of quadrant masses.
import TauCeti.MeasureTheory.Integral.LayerCake
-- Proof-only: the mass of a sum of Dirac measures as a cardinality.
import TauCeti.MeasureTheory.Measure.Count.Enumeration

/-!
# Layer-cake formulas for countable sums

For real families, this file writes two kinds of sums in `ℝ≥0∞` as integrals over levels of the
numbers of entries in superlevel sets, counted by `Set.encard`:

* the hinge sum `∑ₖ (u k - v k - r)⁺` of two families on a countable index type and a real
  threshold `r`, through the numbers of indices with `v k ≤ a` and `a + r < u k`
  (`TauCeti.tsum_ofReal_sub_sub_eq_lintegral_encard`);
* the power sum `∑ₖ ((u k)⁺) ^ p` of one family on any index type, `0 < p`, through the numbers
  of entries above each positive level (`TauCeti.tsum_ofReal_rpow_eq_lintegral_encard`).

They are the layer-cake formulas for the counting measure of the entries, and turn comparisons
of sums into comparisons of finite or infinite cardinalities level by level, as needed when a
family is compared with its decreasing rearrangement.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- **Hinge sums by level sets.** For real families `u v` on a countable index type and a
threshold `r`, the hinge sum `∑ₖ (u k - v k - r)⁺` is the integral, over the levels `a`, of the
number of indices with `v k ≤ a` and `a + r < u k`. -/
theorem tsum_ofReal_sub_sub_eq_lintegral_encard {κ : Type*} [Countable κ]
    (u v : κ → ℝ) (r : ℝ) :
    ∑' k, ENNReal.ofReal (u k - v k - r) =
      ∫⁻ a, (({k | a + r < u k} \ {k | a < v k}).encard : ℝ≥0∞) := by
  -- Integrate against the counting measure of the pairs `(v k, u k)`.
  let m : Measure (ℝ × ℝ) := Measure.sum fun k ↦ Measure.dirac (v k, u k)
  have hm : ∑' k, ENNReal.ofReal (u k - v k - r) = ∫⁻ z, ENNReal.ofReal (z.2 - z.1 - r) ∂m := by
    simp only [m, lintegral_sum_measure, lintegral_dirac]
  rw [hm, lintegral_ofReal_sub_sub_eq]
  refine lintegral_congr fun a ↦ ?_
  rw [sum_dirac_apply _ (measurableSet_Iic.prod measurableSet_Ioi)]
  congr 2
  ext k
  simp only [mem_preimage, mem_prod, mem_Iic, mem_Ioi, mem_sdiff, mem_ofPred_eq, not_lt, and_comm]

/-- **Layer-cake formula for sums.** For a real family `u` on any index type and `0 < p`, the
power sum `∑ₖ ((u k)⁺) ^ p` is `p` times the integral over the levels `t > 0` of the number of
entries above `t`, weighted by `t ^ (p - 1)`. -/
theorem tsum_ofReal_rpow_eq_lintegral_encard {κ : Type*} (u : κ → ℝ) {p : ℝ} (hp : 0 < p) :
    ∑' k, ENNReal.ofReal (u k) ^ p = ENNReal.ofReal p *
      ∫⁻ t in Ioi (0 : ℝ), ({k | t < u k}.encard : ℝ≥0∞) * ENNReal.ofReal (t ^ (p - 1)) := by
  -- Integrate against the counting measure of the values `u k`.
  let ν : Measure ℝ := Measure.sum fun k ↦ Measure.dirac (u k)
  have hν : ∑' k, ENNReal.ofReal (u k) ^ p = ∫⁻ y, ENNReal.ofReal y ^ p ∂ν := by
    simp only [ν, lintegral_sum_measure, lintegral_dirac]
  rw [hν, lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul ν
    ENNReal.measurable_ofReal.aemeasurable hp]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [sum_dirac_apply _ (measurableSet_lt measurable_const ENNReal.measurable_ofReal)]
  congr 3
  ext k
  rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]

end TauCeti

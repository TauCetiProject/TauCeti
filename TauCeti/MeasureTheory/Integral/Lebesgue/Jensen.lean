/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Analysis.Convex.Jensen.Basic
import TauCeti.Probability.StrongLaw

/-!
# Jensen's inequality for the lower Lebesgue integral

Mathlib's Jensen inequality `ConvexOn.map_integral_le` is about the Bochner integral of a function
with values in a real Banach space. Here `φ : ℝ≥0∞ → ℝ≥0∞` is convex over `ℝ≥0` and lower
semicontinuous, and `φ (∫⁻ u dμ) ≤ ∫⁻ φ ∘ u dμ` for every probability measure `μ` and every a.e.
measurable `u`. Neither integral has to be finite, and `φ` may take the value `∞`.

Lower semicontinuity cannot be dropped. The function that is `0` on `[0, ∞)` and `∞` at `∞` is
convex, and the inequality fails for a finite function `u` of infinite integral.

## Main results

* `ConvexOn.map_lintegral_le`: Jensen's inequality for the lower Lebesgue integral.

## References

* Adapted from LML (https://github.com/anhhuyalex/LML at commit
  3e9c56282aa894f8ba05cd008cd6d399a2104501, Apache 2.0), file
  `LeanMachineLearning/ForMathlib/MeasureTheory/Integral/LintegralJensen.lean`.
-/

public section

open Filter Finset MeasureTheory
open scoped ENNReal NNReal Topology

/-- **Jensen's inequality for the lower Lebesgue integral.** If `φ` is convex and lower
semicontinuous on `[0, ∞]`, then `φ (∫⁻ u dμ) ≤ ∫⁻ φ ∘ u dμ` for every probability measure `μ` and
every a.e. measurable `u`. Neither integral has to be finite, and `φ` may take the value `∞`. -/
theorem ConvexOn.map_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {φ : ℝ≥0∞ → ℝ≥0∞} (hφ : ConvexOn ℝ≥0 Set.univ φ)
    (hlsc : LowerSemicontinuous φ) {u : α → ℝ≥0∞} (hu : AEMeasurable u μ) :
    φ (∫⁻ a, u a ∂μ) ≤ ∫⁻ a, φ (u a) ∂μ := by
  -- The averages of `u` and of `φ ∘ u` along independent samples converge to the two integrals, by
  -- the strong law of large numbers. The finite Jensen inequality compares the averages.
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨c, hc, hc'⟩ := exists_between hlt
  -- Sample from `μ`: the strong law holds for `f` composed with the coordinates.
  have hsl {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
      ∀ᵐ x : ℕ → α ∂Measure.infinitePi fun _ ↦ μ,
        Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * ∑ i ∈ range n, f (x i)) atTop
          (𝓝 (∫⁻ a, f a ∂μ)) := by
    have hX := μ.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
    have hfX (i : ℕ) : AEMeasurable f ((Measure.infinitePi fun _ : ℕ ↦ μ).map fun x ↦ x i) := by
      rwa [hX.map_eq i]
    have h := TauCeti.Probability.strong_law_ae_lintegral (X := fun i (x : ℕ → α) ↦ f (x i))
      (fun i j hij ↦ (hX.iIndepFun.indepFun hij).comp₀ (hX.measurable i).aemeasurable
        (hX.measurable j).aemeasurable (hfX i) (hfX j))
      (fun i ↦ (hX.identDistrib i 0).comp_of_aemeasurable (hfX i))
    rwa [(hX.hasLaw 0).lintegral_comp hf] at h
  obtain ⟨x, hx, hφx⟩ := ((hsl hu).and (hsl (hlsc.measurable.comp_aemeasurable hu))).exists
  obtain ⟨n, hn, hn', hn0⟩ := ((hx.eventually (hlsc _ _ hc')).and
    ((hφx.eventually_lt_const hc).and (eventually_gt_atTop 0))).exists
  have hn0' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn0.ne'
  have h := hφ.map_sum_le_of_divisionSemiring (t := range n) (w := fun _ ↦ (n : ℝ≥0)⁻¹)
    (p := fun i ↦ u (x i)) (fun _ _ ↦ zero_le) (by simp [mul_inv_cancel₀ hn0'])
    fun _ _ ↦ Set.mem_univ _
  simp only [ENNReal.smul_def, smul_eq_mul, ← mul_sum, ENNReal.coe_inv hn0',
    ENNReal.coe_natCast] at h
  exact (hn.trans_le h).not_gt hn'

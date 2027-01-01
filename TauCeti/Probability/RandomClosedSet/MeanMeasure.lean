/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.RandomClosedSet.Invariance

/-!
# Mean measure of a random closed set

Let `Z` be an almost everywhere measurable random closed set under an s-finite measure `P`.
The ambient space is locally compact and second countable with measurable open sets.
Let `μ` be an s-finite measure on this space and `W` any window.

## Main results

* `TauCeti.RandomClosedSet.lintegral_measure_inter` gives Robbins' theorem
  `E μ(Z ∩ W) = ∫_W P(x ∈ Z) dμ(x)` by integrating the membership relation in both orders.
* For a stationary `Z` in a topological additive group and every point `x`,
  `TauCeti.RandomClosedSet.IsStationary.lintegral_measure_inter` gives
  `E μ(Z ∩ W) = P(x ∈ Z) μ(W)` in `[0, ∞]`.
  `TauCeti.RandomClosedSet.IsStationary.integral_measureReal_inter` gives the same formula
  in `ℝ` when `μ(Z ∩ W)` is almost surely finite.
-/

public section

open MeasureTheory Set TopologicalSpace

open scoped ENNReal

attribute [local instance] TauCeti.fellMeasurableSpace

namespace TauCeti.RandomClosedSet

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Robbins' theorem -/

section Fubini

variable {E : Type*} [TopologicalSpace E] [LocallyCompactSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **Robbins' theorem.** In a locally compact, second-countable space with measurable open
sets, let `P` and `μ` be s-finite measures on the sample and ambient spaces respectively.
For a random closed set `Z` under `P`, the mean measure `E μ(Z ∩ W)` is the integral of
`P(x ∈ Z)` over `W` with respect to `μ`. The window `W` need not be measurable. -/
theorem lintegral_measure_inter [SFinite P] {Z : Ω → Closeds E} (hZ : AEMeasurable Z P)
    (μ : Measure E) [SFinite μ] (W : Set E) :
    ∫⁻ ω, μ (Z ω ∩ W) ∂P = ∫⁻ x in W, P {ω | x ∈ Z ω} ∂μ := by
  have hS := measurableSet_fell_setOf_mem (X := E)
  have hx (x : E) : (P.map Z) ((fun F ↦ (F, x)) ⁻¹' {p : Closeds E × E | p.2 ∈ p.1}) =
      P {ω | x ∈ Z ω} := by
    rw [Measure.map_apply_of_aemeasurable hZ (measurable_prodMk_right hS)]
    simp only [preimage_ofPred_eq]
  calc ∫⁻ ω, μ (Z ω ∩ W) ∂P = ∫⁻ F, μ (F ∩ W) ∂(P.map Z) :=
        (lintegral_map' (measurable_fell_measure_inter μ W).aemeasurable hZ).symm
    _ = ((P.map Z).prod (μ.restrict W)) {p : Closeds E × E | p.2 ∈ p.1} := by
        rw [Measure.prod_apply hS]
        exact lintegral_congr fun F ↦ (Measure.restrict_apply F.isClosed.measurableSet).symm
    _ = ∫⁻ x in W, P {ω | x ∈ Z ω} ∂μ := by
        simp only [Measure.prod_apply_symm hS, hx]

end Fubini

section Stationary

variable {E : Type*} [TopologicalSpace E] [AddGroup E] [IsTopologicalAddGroup E]
  [LocallyCompactSpace E] [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {Z : Ω → Closeds E}

/-- In a locally compact, second-countable topological additive group with measurable open sets,
let `Z` be a stationary random closed set under an s-finite measure `P`. For every s-finite
measure `μ` on the group and every point `x`, the mean measure of `Z ∩ W` is
`P(x ∈ Z) μ(W)`. The measure `μ` need not be translation invariant. -/
theorem IsStationary.lintegral_measure_inter [SFinite P] (hs : IsStationary P Z)
    (hZ : AEMeasurable Z P) (μ : Measure E) [SFinite μ] (W : Set E) (x : E) :
    ∫⁻ ω, μ (Z ω ∩ W) ∂P = P {ω | x ∈ Z ω} * μ W := by
  rw [RandomClosedSet.lintegral_measure_inter hZ μ W,
    lintegral_congr fun y ↦ hs.measure_setOf_mem_eq hZ y x, setLIntegral_const]

/-- In a locally compact, second-countable topological additive group with measurable open sets,
let `Z` be a stationary random closed set under an s-finite measure `P`. For every s-finite
measure `μ` on the group and every point `x`, the mean measure of `Z ∩ W` is
`P(x ∈ Z) μ(W)`, as real numbers, if `Z ∩ W` almost surely has finite measure. If `μ(W)` is
infinite, both sides are `0`. -/
theorem IsStationary.integral_measureReal_inter [SFinite P] (hs : IsStationary P Z)
    (hZ : AEMeasurable Z P) (μ : Measure E) [SFinite μ] {W : Set E}
    (hfin : ∀ᵐ ω ∂P, μ (Z ω ∩ W) ≠ ∞) (x : E) :
    ∫ ω, μ.real (Z ω ∩ W) ∂P = P.real {ω | x ∈ Z ω} * μ.real W := by
  have hmeas : AEMeasurable (fun ω ↦ μ (Z ω ∩ W)) P :=
    (measurable_fell_measure_inter μ W).comp_aemeasurable hZ
  simp only [measureReal_def]
  rw [integral_toReal hmeas (hfin.mono fun ω hω ↦ hω.lt_top),
    hs.lintegral_measure_inter hZ μ W x, ENNReal.toReal_mul]

end Stationary

end TauCeti.RandomClosedSet

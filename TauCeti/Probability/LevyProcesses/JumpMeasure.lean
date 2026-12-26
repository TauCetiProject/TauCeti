/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Jump.PointMeasure
import TauCeti.Probability.Process.SkorokhodSpace.Measurable

/-!
# The jump measure of a process

For a process `X : ℝ≥0 → Ω → E` and an outcome `ω`, the jump measure
`TauCeti.levyJumpMeasure X ω` is the jump point measure `∑ δ_{(s, ΔX_s(ω))}` of the path
`t ↦ X t ω`, over the times `s` at which the path jumps. A path that is not càdlàg is read as the
constant path at its value at `0`, which has no jumps. For a Lévy process this is the random
measure of its jumps, which the Lévy–Itô decomposition identifies as a Poisson random measure.

The main result, `TauCeti.measurable_levyJumpMeasure`, says that the jump measure is a random
measure: if every coordinate `X t` is measurable and every path is càdlàg, then
`ω ↦ levyJumpMeasure X ω` is measurable for the Giry σ-algebra on measures on `ℝ≥0 × E`. Integrals
against the jump measure are sums over the jumps (`TauCeti.lintegral_levyJumpMeasure`).

## References

* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition,
  Springer, 2003, Chapter II, Proposition 1.16.
* R. L. Schilling, *An introduction to Lévy and Feller processes*, arXiv:1603.00251v2, §9.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω E : Type*}

/-- The jump measure `∑ δ_{(s, X s ω - X (s-) ω)}` of a process `X` at the outcome `ω`: the jump
point measure of the path `t ↦ X t ω`, read as the constant path at `X 0 ω` (which has no jumps)
when it is not càdlàg. -/
noncomputable def levyJumpMeasure [TopologicalSpace E] [Sub E] [MeasurableSpace E]
    (X : ℝ≥0 → Ω → E) (ω : Ω) : Measure (ℝ≥0 × E) :=
  (Cadlag.ofFun fun t ↦ X t ω).jumpPointMeasure

/-- The jump measure of `X` at `ω` is the jump point measure of the path `t ↦ X t ω`, read as a
càdlàg path. -/
theorem levyJumpMeasure_def [TopologicalSpace E] [Sub E] [MeasurableSpace E]
    (X : ℝ≥0 → Ω → E) (ω : Ω) :
    levyJumpMeasure X ω = (Cadlag.ofFun fun t ↦ X t ω).jumpPointMeasure :=
  (rfl)

/-- On a càdlàg path, the jump measure of a measurable set `A` counts the jump times `s` with
`(s, X s ω - X (s-) ω) ∈ A`. -/
theorem levyJumpMeasure_apply [TopologicalSpace E] [Sub E] [MeasurableSpace E]
    {X : ℝ≥0 → Ω → E} {ω : Ω} (hc : IsCadlag fun t ↦ X t ω) {A : Set (ℝ≥0 × E)}
    (hA : MeasurableSet A) :
    levyJumpMeasure X ω A = {s | Function.leftLim (fun t ↦ X t ω) s ≠ X s ω ∧
      (s, X s ω - Function.leftLim (fun t ↦ X t ω) s) ∈ A}.encard := by
  rw [levyJumpMeasure, Cadlag.jumpPointMeasure_apply _ hA, Cadlag.coe_ofFun hc]

/-- **Integrals against the jump measure are sums over the jumps.** On a càdlàg path, the integral
of a measurable `f ≥ 0` which vanishes at the points `(s, 0)` is the sum of `f (s, ΔX_s)` over all
times `s`, where `ΔX_s = X s ω - X (s-) ω`. -/
theorem lintegral_levyJumpMeasure [TopologicalSpace E] [AddGroup E] [MeasurableSpace E]
    {X : ℝ≥0 → Ω → E} {ω : Ω} (hc : IsCadlag fun t ↦ X t ω) {f : ℝ≥0 × E → ℝ≥0∞}
    (hf : Measurable f) (hf0 : ∀ s, f (s, 0) = 0) :
    ∫⁻ p, f p ∂levyJumpMeasure X ω =
      ∑' s, f (s, X s ω - Function.leftLim (fun t ↦ X t ω) s) := by
  rw [levyJumpMeasure, Cadlag.jumpPointMeasure_def, lintegral_sum_measure, Cadlag.coe_ofFun hc]
  simp only [lintegral_dirac' _ hf]
  refine tsum_subtype_eq_of_support_subset
    (f := fun s ↦ f (s, X s ω - Function.leftLim (fun t ↦ X t ω) s))
    (s := {s | Function.leftLim (fun t ↦ X t ω) s ≠ X s ω}) fun s hs h ↦ hs ?_
  simp only [h, sub_self, hf0]

/-- The jump measure vanishes at an outcome whose path is not càdlàg. -/
theorem levyJumpMeasure_of_not_isCadlag [TopologicalSpace E] [T2Space E] [Sub E]
    [MeasurableSpace E] {X : ℝ≥0 → Ω → E} {ω : Ω} (hc : ¬IsCadlag fun t ↦ X t ω) :
    levyJumpMeasure X ω = 0 := by
  rw [levyJumpMeasure, Cadlag.ofFun_of_not_isCadlag hc, Cadlag.jumpPointMeasure_const]

/-- **The jump measure of a process is measurable.** If every coordinate `X t` is measurable and
every path of `X` is càdlàg, then `ω ↦ levyJumpMeasure X ω` is measurable for the Giry
σ-algebra on measures on `ℝ≥0 × E`. -/
theorem measurable_levyJumpMeasure [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [MeasurableSpace Ω] {X : ℝ≥0 → Ω → E}
    (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, IsCadlag fun t ↦ X t ω) :
    Measurable (levyJumpMeasure X) := by
  refine Cadlag.measurable_jumpPointMeasure.comp (Cadlag.measurable_iff_eval.2 fun t ↦ ?_)
  simp only [Cadlag.coe_ofFun (hc _)]
  exact hm t

end TauCeti

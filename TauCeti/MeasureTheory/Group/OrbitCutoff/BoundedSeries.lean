/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
import TauCeti.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Unfolding series of translates with bounded sums of norms

Let a countable group `H` act measurably on `X` with an orbit cutoff for the counting measure, and
let `μ` be an `H`-invariant measure on `X`. Integrals over `H \ X` are integrals against
`(count : Measure H).cutoffMeasure μ`; for a countable subgroup `Γ` of `G` acting by left
multiplication this is `Γ.cutoffMeasure μ`.

* `MeasureTheory.integrable_of_tsum_eNorm_le`: let `f` be a.e. strongly measurable. If `H \ X` has
  finite volume and the sums `∑_{h ∈ H} ‖f (h • x)‖` are bounded uniformly in `x`, then `f` is
  integrable on `X`.
* `MeasureTheory.integral_cutoffMeasure_smul_tsum`: for `f` integrable on `X` and a bounded, a.e.
  strongly measurable, `H`-invariant scalar function `y`, the function `y(x) • ∑_{h ∈ H} f (h • x)`
  is integrable over `H \ X`, with integral `∫_X y • f`.

These are the two steps of unfolding the Petersson product of a form with a Poincaré series.

The statements are adapted from riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at `bc0e48a9c6`),
`src/New/Spanning/Unfolding/PoincareSeries.lean` (`New.Filling.Fits.integrable_cutBessel` and
`New.Filling.Fits.integral_mul_tsum_cutBessel`, proved there for the cut Bessel functions).
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {H X : Type*} [Group H] [Countable H] [MeasurableSpace H] [MeasurableSingletonClass H]
  [MeasurableSpace X] [MulAction H X] [MeasurableConstSMul H X]
  [HasOrbitCutoff (Measure.count : Measure H) X] {μ : Measure X} [SFinite μ]
  [SMulInvariantMeasure H X μ]

/-- **Integrability from bounded sums of translates.** Let `f` be a.e. strongly measurable for
`μ`. If `H \ X` has finite volume for `μ` and the sums `∑_{h ∈ H} ‖f (h • x)‖` are bounded
uniformly in `x`, then `f` is integrable for `μ`. -/
theorem integrable_of_tsum_eNorm_le
    [IsFiniteMeasure ((Measure.count : Measure H).cutoffMeasure μ)]
    {E : Type*} [NormedAddCommGroup E] {f : X → E} (hf : AEStronglyMeasurable f μ) {M : ℝ≥0∞}
    (hM_top : M ≠ ∞) (hM : ∀ x, ∑' h : H, ‖f (h • x)‖ₑ ≤ M) :
    Integrable f μ := by
  have : MeasurableInv H := ⟨measurable_of_countable _⟩
  have : MeasurableSMul₂ H X := measurableSMul₂_of_countable
  have hmp := measurePreserving_cutoffMeasure (ν := (Measure.count : Measure H)) (μ := μ)
  have hg : AEMeasurable (fun x ↦ ‖f x‖ₑ) (Measure.map (fun p : X × H ↦ p.2 • p.1)
      (((Measure.count : Measure H).cutoffMeasure μ).prod Measure.count)) :=
    hmp.map_eq.symm ▸ hf.eNorm
  refine ⟨hf, ?_⟩
  rw [HasFiniteIntegral, ← hmp.map_eq, lintegral_map' hg hmp.aemeasurable,
    lintegral_prod (fun p : X × H ↦ ‖f (p.2 • p.1)‖ₑ) (hg.comp_aemeasurable hmp.aemeasurable)]
  calc ∫⁻ x, ∫⁻ h, ‖f (h • x)‖ₑ ∂Measure.count ∂(Measure.count : Measure H).cutoffMeasure μ
      = ∫⁻ x, ∑' h : H, ‖f (h • x)‖ₑ ∂(Measure.count : Measure H).cutoffMeasure μ := by
        simp only [lintegral_count]
    _ ≤ ∫⁻ _, M ∂(Measure.count : Measure H).cutoffMeasure μ := lintegral_mono fun x ↦ hM x
    _ < ∞ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top hM_top.lt_top (measure_lt_top _ _)

/-- **Unfolding against a bounded invariant function.** For `f` integrable for `μ` and a bounded,
a.e. strongly measurable, `H`-invariant `y`, the function `x ↦ y x • ∑_{h ∈ H} f (h • x)` is
integrable over `H \ X`, with integral `∫_X y • f dμ`. -/
theorem integral_cutoffMeasure_smul_tsum {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E] {f : X → E} (hf : Integrable f μ)
    {y : X → 𝕜} (hy : AEStronglyMeasurable y μ) {C : ℝ} (hyC : ∀ x, ‖y x‖ ≤ C)
    (hy_inv : ∀ (h : H) x, y (h • x) = y x) :
    Integrable (fun x ↦ y x • ∑' h : H, f (h • x))
        ((Measure.count : Measure H).cutoffMeasure μ) ∧
      ∫ x, y x • ∑' h : H, f (h • x) ∂(Measure.count : Measure H).cutoffMeasure μ =
        ∫ x, y x • f x ∂μ := by
  have : MeasurableInv H := ⟨measurable_of_countable _⟩
  have : MeasurableSMul₂ H X := measurableSMul₂_of_countable
  have h := (measurePreserving_cutoffMeasure (ν := (Measure.count : Measure H))
    (μ := μ)).integral_tsum (hf.bdd_smul C hy (.of_forall hyC))
  have heq : (fun x : X ↦ ∑' h : H, y (h • x) • f (h • x)) = fun x ↦ y x • ∑' h : H, f (h • x) :=
    funext fun x ↦ by simp only [hy_inv, tsum_const_smul'']
  simpa only [Pi.smul_apply', heq] using h

end MeasureTheory

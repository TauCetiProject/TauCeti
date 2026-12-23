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

Let `Γ` be a countable subgroup of a measurable group `G` acting on `G` by left multiplication
with an orbit cutoff for the counting measure, and `μ` a left invariant measure on `G`. Integrals
over `Γ \ G` are integrals against `Γ.cutoffMeasure μ`.

* `MeasureTheory.Subgroup.integrable_of_tsum_enorm_le`: if `Γ \ G` has finite volume and the sums
  `∑_{γ ∈ Γ} ‖f (γ g)‖` are bounded uniformly in `g`, then `f` is integrable on `G`.
* `MeasureTheory.Subgroup.integral_mul_tsum`: for `f` integrable on `G` and a bounded, left
  `Γ`-invariant `y`, the product `y(g) ∑_{γ ∈ Γ} f (γ g)` is integrable over `Γ \ G`, with integral
  `∫_G y f`.

These are the two steps of unfolding the Petersson product of a form with a Poincaré series.

The statements are adapted from riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at `bc0e48a9c6`),
`src/New/Spanning/Unfolding/PoincareSeries.lean` (`New.Filling.Fits.integrable_cutBessel` and
`New.Filling.Fits.integral_mul_tsum_cutBessel`, proved there for the cut Bessel functions).
-/

public section

open scoped ENNReal

namespace MeasureTheory

namespace Subgroup

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
  [MeasurableSingletonClass G] (Γ : Subgroup G) [Countable Γ]
  [HasOrbitCutoff (Measure.count : Measure Γ) G] {μ : Measure G} [SFinite μ]
  [μ.IsMulLeftInvariant]

/-- **Integrability from bounded sums of translates.** If `Γ \ G` has finite volume for `μ` and the
sums `∑_{γ ∈ Γ} ‖f (γ g)‖` are bounded uniformly in `g`, then `f` is integrable for `μ`. -/
theorem integrable_of_tsum_enorm_le [IsFiniteMeasure (Γ.cutoffMeasure μ)]
    {E : Type*} [NormedAddCommGroup E] {f : G → E} (hf : StronglyMeasurable f) {M : ℝ≥0∞}
    (hM_top : M ≠ ∞)
    (hM : ∀ g, ∑' γ : Γ, ‖f (γ * g)‖ₑ ≤ M) :
    Integrable f μ := by
  have : MeasurableSMul₂ Γ G := measurableSMul₂_of_countable
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  have hmp := measurePreserving_cutoffMeasure (ν := (Measure.count : Measure Γ)) (μ := μ)
  rw [HasFiniteIntegral, ← hmp.lintegral_comp hf.eNorm,
    lintegral_prod (fun p : G × Γ ↦ ‖f (p.2 • p.1)‖ₑ)
      (hf.eNorm.comp (measurable_snd.smul measurable_fst)).aemeasurable]
  calc ∫⁻ x, ∫⁻ h, ‖f (h • x)‖ₑ ∂Measure.count ∂Γ.cutoffMeasure μ
      = ∫⁻ x, ∑' γ : Γ, ‖f (γ * x)‖ₑ ∂Γ.cutoffMeasure μ := by
        simp only [lintegral_count, Subgroup.smul_def, smul_eq_mul]
    _ ≤ ∫⁻ _, M ∂Γ.cutoffMeasure μ := lintegral_mono fun x ↦ hM x
    _ < ∞ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top hM_top.lt_top (measure_lt_top _ _)

/-- **Unfolding against a bounded invariant function.** For `f` integrable for `μ` and a bounded,
left `Γ`-invariant `y`, the function `g ↦ y g * ∑_{γ ∈ Γ} f (γ g)` is integrable over `Γ \ G`, with
integral `∫_G y f dμ`. -/
theorem integral_mul_tsum {f : G → ℂ} (hf : Integrable f μ) {y : G → ℂ}
    (hy : AEStronglyMeasurable y μ) {C : ℝ} (hyC : ∀ g, ‖y g‖ ≤ C)
    (hy_inv : ∀ γ ∈ Γ, ∀ g, y (γ * g) = y g) :
    Integrable (fun g ↦ y g * ∑' γ : Γ, f (γ * g)) (Γ.cutoffMeasure μ) ∧
      ∫ g, y g * ∑' γ : Γ, f (γ * g) ∂Γ.cutoffMeasure μ = ∫ g, y g * f g ∂μ := by
  have : MeasurableSMul₂ Γ G := measurableSMul₂_of_countable
  have h := (measurePreserving_cutoffMeasure (ν := (Measure.count : Measure Γ))
    (μ := μ)).integral_tsum (hf.bdd_mul hy (.of_forall hyC))
  have heq : (fun x : G ↦ ∑' γ : Γ, y (γ • x) * f (γ • x)) =
      fun g ↦ y g * ∑' γ : Γ, f (γ * g) :=
    funext fun g ↦ by simp only [Subgroup.smul_def, smul_eq_mul, hy_inv _ (SetLike.coe_mem _),
      tsum_mul_left]
  simpa only [heq] using h

end Subgroup

end MeasureTheory

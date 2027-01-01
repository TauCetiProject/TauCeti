/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.ThickenedIndicator
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Topology.MetricSpace.ThickenedIndicator

/-!
# Continuous densities

With respect to a σ-finite reference measure that is positive on every nonempty open set, a
nonnegative continuous density is determined at every point, not only almost everywhere, by the
measure it defines. This file records the order form of this fact,
`MeasureTheory.withDensity_le_withDensity_iff_of_continuous`, and its version for real densities,
`MeasureTheory.le_of_withDensity_ofReal_le`. The equality forms are
`MeasureTheory.withDensity_eq_iff_of_continuous` and
`MeasureTheory.continuous_eq_of_withDensity_ofReal_eq`.

It also contains two criteria which recognize a density from its integrals.

* `MeasureTheory.eq_withDensity_ofReal_of_forall_measureReal_Icc_rat`: a continuous function on the
  line is the density of a locally finite measure if it has the right integrals over the countably
  many intervals with rational endpoints. The criterion can therefore be applied to random measures
  outside one null set.
* `MeasureTheory.measureReal_eq_setIntegral_of_thickenedIndicator`: the mass of a closed set is the
  integral of the density over it if the integrals of its thickened indicators are those given by
  the density.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

/-- Let the reference measure `μ` be σ-finite and positive on every nonempty open set. For
continuous densities with values in `[0, ∞]`, the measures with densities `f` and `g` are ordered
exactly when `f ≤ g` at every point. -/
theorem withDensity_le_withDensity_iff_of_continuous {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    [μ.IsOpenPosMeasure] {f g : X → ℝ≥0∞} (hf : Continuous f) (hg : Continuous g) :
    μ.withDensity f ≤ μ.withDensity g ↔ f ≤ g := by
  rw [withDensity_le_withDensity_iff
    (hf.measurable.stronglyMeasurable.finStronglyMeasurable μ).aefinStronglyMeasurable,
    hf.ae_le_iff_le μ hg]

/-- Let the reference measure `μ` be σ-finite and positive on every nonempty open set. If the
measure with continuous density `f` is at most the measure with continuous density `g ≥ 0`, then
`f ≤ g` at every point. -/
theorem le_of_withDensity_ofReal_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [SigmaFinite μ] [μ.IsOpenPosMeasure] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    (h : μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) ≤
      μ.withDensity fun x ↦ ENNReal.ofReal (g x)) (x : X) : f x ≤ g x :=
  (ENNReal.ofReal_le_ofReal_iff (hg0 x)).1 <| (withDensity_le_withDensity_iff_of_continuous
    (ENNReal.continuous_ofReal.comp hf) (ENNReal.continuous_ofReal.comp hg)).1 h x

/-- **A continuous density is recognized on rational intervals.** If the real mass of every interval
`[p, q]` with rational endpoints under a locally finite measure `μ` on the line is the integral of a
continuous function `ℓ` over it, then `ℓ` is nonnegative and `μ` has density `ℓ`. -/
theorem eq_withDensity_ofReal_of_forall_measureReal_Icc_rat {μ : Measure ℝ}
    [IsLocallyFiniteMeasure μ] {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ)
    (h : ∀ p q : ℚ, p ≤ q → μ.real (Icc (p : ℝ) q) = ∫ x in Icc (p : ℝ) q, ℓ x) :
    (∀ x, 0 ≤ ℓ x) ∧ μ = volume.withDensity fun x ↦ ENNReal.ofReal (ℓ x) := by
  have hnonneg (x : ℝ) : 0 ≤ ℓ x := by
    by_contra! hx
    -- Near a point where `ℓ` is negative, the integral over a rational interval is negative.
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
      (hℓ.continuousAt.eventually_lt_const (show ℓ x < ℓ x / 2 by linarith))
    obtain ⟨p, hp₁, hp₂⟩ := exists_rat_btwn (show x - ε < x by linarith)
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show x < x + ε by linarith)
    have hpq : (p : ℝ) < q := hp₂.trans hq₁
    have hle : ∫ y in Icc (p : ℝ) q, ℓ y ≤ ∫ _ in Icc (p : ℝ) q, ℓ x / 2 :=
      setIntegral_mono_on hℓ.integrableOn_Icc (integrableOn_const (by simp)) measurableSet_Icc
        fun y hy ↦ (hball y (by
          rw [Real.ball_eq_Ioo]
          exact ⟨hp₁.trans_le hy.1, hy.2.trans_lt hq₂⟩)).le
    rw [← h p q (by exact_mod_cast hpq.le), setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le hpq.le] at hle
    have := mul_neg_of_pos_of_neg (sub_pos.2 hpq) (show ℓ x / 2 < 0 by linarith)
    exact (measureReal_nonneg.trans hle).not_gt this
  refine ⟨hnonneg, Real.measure_ext_Ioo_rat fun p q ↦ ?_⟩
  rcases le_or_gt (q : ℝ) p with hpq | hpq
  · simp [Ioo_eq_empty_of_le hpq]
  have hIcc (p q : ℚ) (hpq : p ≤ q) : μ (Icc (p : ℝ) q) =
      (volume.withDensity fun x ↦ ENNReal.ofReal (ℓ x)) (Icc (p : ℝ) q) := by
    rw [withDensity_apply _ measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal
      hℓ.integrableOn_Icc (ae_of_all _ hnonneg), ← h p q hpq,
      ofReal_measureReal isCompact_Icc.measure_ne_top]
  have hnull (p : ℚ) : μ {(p : ℝ)} = 0 := by
    simpa [withDensity_apply _ (measurableSet_singleton _)] using hIcc p p le_rfl
  have hends : μ (Ioo (p : ℝ) q) = μ (Icc (p : ℝ) q) :=
    measure_congr (Ioo_ae_eq_Icc' (hnull p) (hnull q))
  rw [hends, hIcc p q (by exact_mod_cast hpq.le), withDensity_apply _ measurableSet_Icc,
    withDensity_apply _ measurableSet_Ioo, restrict_Ioo_eq_restrict_Icc]

/-- **A density is recognized by thickened indicators.** Let `F` be closed and contained in a set
`K` on which `ℓ` is `ν`-integrable. If the integrals of the thickened indicators of `F` under a
finite measure `μ` are the integrals over `K` against the density `ℓ`, for thicknesses tending to
zero, then `μ F` is the integral of `ℓ` over `F`. -/
theorem measureReal_eq_setIntegral_of_thickenedIndicator {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ]
    {F K : Set X} (hF : IsClosed F) (hFK : F ⊆ K) {ℓ : X → ℝ} (hℓ : IntegrableOn ℓ K ν) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    (h : ∀ n, ∫ x, (thickenedIndicator (hδ n) F x : ℝ) ∂μ =
      ∫ x in K, (thickenedIndicator (hδ n) F x : ℝ) * ℓ x ∂ν) :
    μ.real F = ∫ x in F, ℓ x ∂ν := by
  have hright := TauCeti.tendsto_integral_smul_of_tendsto_ae
    (c := fun n x ↦ (thickenedIndicator (hδ n) F x : ℝ)) hℓ
    (.of_forall fun n ↦ (NNReal.continuous_coe.comp
      (thickenedIndicator (hδ n) F).continuous).aestronglyMeasurable)
    (.of_forall fun n ↦ ae_of_all _ (TauCeti.norm_coe_thickenedIndicator_le (hδ n) F))
    (ae_of_all _ (TauCeti.tendsto_coe_thickenedIndicator hδ hδ0 hF))
  have heq : (fun x ↦ F.indicator (1 : X → ℝ) x • ℓ x) = F.indicator ℓ := by
    ext x
    by_cases hx : x ∈ F <;> simp [hx]
  rw [heq, setIntegral_indicator hF.measurableSet, inter_eq_right.2 hFK] at hright
  exact tendsto_nhds_unique (tendsto_integral_thickenedIndicator_of_isClosed μ hF hδ hδ0)
    (by simpa only [h, smul_eq_mul] using hright)

end MeasureTheory

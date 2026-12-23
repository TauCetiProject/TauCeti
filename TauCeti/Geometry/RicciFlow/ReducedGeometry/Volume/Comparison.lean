/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Volume.Basic

/-!
# Gaussian bounds for reduced volume

The two kinetic comparisons for reduced distance give integral bounds for the reduced volume.
The upper bound is a Gaussian on the finite-distance component of the reference metric. A
uniform upper curvature bound and an upper kinetic comparison also give a lower bound in terms
of the earlier metric's volume of a reference ball.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 6–7.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold ENNReal

namespace TauCeti.Manifold

section MeasurableComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LindelofSpace M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {S : Set ℝ} {T τ : ℝ} {p : M}

/-- A bound on reduced distance over a measurable set yields a lower bound on reduced volume
by that set's volume times the corresponding exponential weight. -/
theorem le_reducedVolume_of_reducedDistance_le_on {L : ℝ}
    {s : Set (WithMetric (g (T - τ)))} (hs : MeasurableSet s)
    (hL : ∀ x ∈ s, reducedDistance I g S T p x.ofWithMetric τ ≤ (L : EReal)) :
    ENNReal.ofReal ((4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
        (ENNReal.ofReal (Real.exp (-L)) * riemannianVolume I (WithMetric (g (T - τ))) s) ≤
      reducedVolume I g S T p τ := by
  classical
  apply (le_reducedVolume_of_reducedDistance_le
    (fun x ↦ if x ∈ s then (L : EReal) else ⊤) ?_).trans' ?_
  · intro x
    by_cases hx : x ∈ s
    · simpa only [ite_eq_left hx] using hL x hx
    · simp only [ite_eq_right hx, le_top]
  · apply mul_le_mul_right
    rw [← lintegral_indicator_const hs]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ s
    · simp only [indicator_of_mem hx, ite_eq_left hx, ← EReal.coe_neg, EReal.exp_coe, le_rfl]
    · simp only [indicator_of_notMem hx, zero_le]

/-- A global lower bound on reduced distance controls reduced volume by an exponential
multiple of the total earlier volume. -/
theorem reducedVolume_le_of_const_le_reducedDistance {L : ℝ}
    (hL : ∀ x : M, (L : EReal) ≤ reducedDistance I g S T p x τ) :
    reducedVolume I g S T p τ ≤
      ENNReal.ofReal ((4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
        (ENNReal.ofReal (Real.exp (-L)) * riemannianVolume I (WithMetric (g (T - τ))) univ) := by
  simpa only [← EReal.coe_neg, EReal.exp_coe, lintegral_const] using
    reducedVolume_le_of_le_reducedDistance (fun _ ↦ (L : EReal)) (fun x ↦ hL x.ofWithMetric)

end MeasurableComparison

section Upper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {S : Set ℝ} {T τ : ℝ} {p : M}

open Classical in
/-- A scalar-curvature lower bound and a lower kinetic bound control reduced volume by an
integral of a reference Gaussian. The integrand is zero at infinite reference distance. -/
theorem reducedVolume_le_gaussian_of_kinetic_comparison {K Q : ℝ} (hQ : 0 < Q)
    (hR : ∀ s ∈ Ioo 0 (Real.sqrt τ), ∀ x : M, -K ≤ (g (T - s ^ 2)).scalarCurvature x)
    (hkin : ∀ s ∈ Ioo 0 (Real.sqrt τ), ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ ^ 2 ≤ Q * (g (T - s ^ 2)).inner x v v) :
    reducedVolume I g S T p τ ≤
      ENNReal.ofReal ((4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
        ∫⁻ x : WithMetric (g (T - τ)),
          if edist p x.ofWithMetric = ⊤ then 0 else ENNReal.ofReal
            (Real.exp (K * τ / 3 - (edist p x.ofWithMetric).toReal ^ 2 / (4 * τ * Q)))
          ∂riemannianVolume I (WithMetric (g (T - τ))) := by
  by_cases hnonpos : τ ≤ 0
  · rw [reducedVolume_eq_zero_of_nonpos hnonpos]
    exact zero_le
  by_cases hbad : ¬ Icc (T - τ) T ⊆ S
  · rw [reducedVolume_eq_zero_of_not_subset hbad]
    exact zero_le
  have hτ : 0 < τ := lt_of_not_ge hnonpos
  have hslab : Icc (T - τ) T ⊆ S := not_not.mp hbad
  let L (x : WithMetric (g (T - τ))) : EReal := if edist p x.ofWithMetric = ⊤ then ⊤ else
    ((edist p x.ofWithMetric).toReal ^ 2 / (4 * τ * Q) - K * τ / 3 : ℝ)
  refine (reducedVolume_le_of_le_reducedDistance L ?_).trans ?_
  · intro x
    by_cases hx : edist p x.ofWithMetric = ⊤
    · simp only [L, ite_eq_left hx, reducedDistance_eq_top_of_edist_eq_top hx, le_rfl]
    · simpa only [L, ite_eq_right hx] using
        (le_reducedDistance_of_kinetic_comparison (p := p) (q := x.ofWithMetric)
          hτ hQ hslab hR hkin)
  · apply mul_le_mul_right
    apply lintegral_mono
    intro x
    by_cases hx : edist p x.ofWithMetric = ⊤
    · simp only [L, ite_eq_left hx, EReal.neg_top, EReal.exp_bot, le_rfl]
    · simp only [L, ite_eq_right hx, ← EReal.coe_neg, EReal.exp_coe, neg_sub, le_rfl]

end Upper

section Lower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {S : Set ℝ} {T τ : ℝ} {p : M}

/-- On a reference ball, the scalar and upper kinetic bounds give a uniform lower
reduced-volume weight. The ball is measured at the earlier metric. -/
theorem eballVolume_le_reducedVolume_of_kinetic_comparison {K A r : ℝ} (hτ : 0 < τ)
    (hA : 0 ≤ A) (hg : IsSmoothMetricFamilyOn g S)
    (hslab : Icc (T - τ) T ⊆ S)
    (hR : ∀ s ∈ Ioo 0 (Real.sqrt τ), ∀ x : M, (g (T - s ^ 2)).scalarCurvature x ≤ K)
    (hkin : ∀ s ∈ Ioo 0 (Real.sqrt τ), ∀ x : M, ∀ v : TangentSpace I x,
      (g (T - s ^ 2)).inner x v v ≤ A * ‖v‖ ^ 2) :
    ENNReal.ofReal ((4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
      (ENNReal.ofReal (Real.exp (-(A * r ^ 2 / (4 * τ) + K * τ / 3))) *
        riemannianVolume I (WithMetric (g (T - τ)))
          (WithMetric.ofWithMetric ⁻¹' Metric.eball p (ENNReal.ofReal r))) ≤
      reducedVolume I g S T p τ := by
  by_cases hneg : r < 0
  · rw [ENNReal.ofReal_of_nonpos hneg.le, Metric.eball_zero, preimage_empty, measure_empty,
      mul_zero, mul_zero]
    exact zero_le
  apply le_reducedVolume_of_reducedDistance_le_on
    ((Metric.isOpen_eball.preimage WithMetric.continuous_ofWithMetric).measurableSet)
  intro x hx
  have hd : edist p x.ofWithMetric < ENNReal.ofReal r := by
    simpa only [mem_preimage, Metric.mem_eball, edist_comm] using hx
  have hfin := hd.trans ENNReal.ofReal_lt_top
  have hr := ENNReal.toReal_le_of_le_ofReal (le_of_not_gt hneg) hd.le
  have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hr 2
  apply (reducedDistance_le_of_kinetic_comparison hτ hfin hg hslab hR hkin).trans
  exact EReal.coe_le_coe_iff.mpr (by gcongr)

end Lower

end TauCeti.Manifold

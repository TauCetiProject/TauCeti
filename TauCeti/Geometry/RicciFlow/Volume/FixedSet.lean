/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Equation
public import TauCeti.Geometry.RicciFlow.Volume.Density
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.CompactSupport
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Deriv

/-!
# Volume change on a fixed set under Ricci flow

The volume derivative of a fixed measurable subset of a compact set is minus
the integral of scalar curvature over that subset. On a compact manifold this
gives the total-volume evolution equation.
On a convex set of times, an upper bound on integrated scalar curvature bounds
the loss of volume; nonnegative integrated scalar curvature makes volume nonincreasing.

## References

* E. Cabezas-Rivas and B. Wilking, *How to produce a Ricci flow via Cheeger–Gromoll
  exhaustion*, the derivative identity in Equation (4.2) in the proof of Proposition 4.3.
  https://arxiv.org/abs/1107.0606v3

Formalization references: https://github.com/frenzymath/lean-eval-submissions and
https://github.com/frenzymath/PoincareConjecture.
-/

public noncomputable section

open Bundle Function MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {S K : Set M} {J : Set ℝ} {t : ℝ}

open Bundle.ContMDiffRiemannianMetric

omit [MeasurableSpace M] [BorelSpace M] in
/-- At an interior time of a smooth Ricci flow, the real volume of a fixed subset
of a compact set has derivative minus the scalar-curvature integral over the subset. -/
theorem IsRicciFlowOn.hasDerivAt_riemannianVolume_real
    (hflow : IsRicciFlowOn g J) (ht : t ∈ interior J)
    (hK : IsCompact K) (hSK : S ⊆ K) :
    HasDerivAt (fun τ ↦
      (riemannianVolume I (WithMetric (g τ))).real (WithMetric.ofWithMetric ⁻¹' S))
      (-(∫ x in WithMetric.ofWithMetric ⁻¹' S, (g t).scalarCurvature x.ofWithMetric
        ∂riemannianVolume I (WithMetric (g t)))) t := by
  let S₀ : Set (WithMetric (g t)) := WithMetric.ofWithMetric ⁻¹' S
  let K₀ : Set (WithMetric (g t)) := WithMetric.ofWithMetric ⁻¹' K
  let μ := (riemannianVolume I (WithMetric (g t))).restrict S₀
  let f (τ : ℝ) (x : WithMetric (g t)) := relativeVolumeDensity (g t) (g τ) x.ofWithMetric
  have hK₀ : IsCompact K₀ := (WithMetric.isCompact_preimage_ofWithMetric (g := g t)).2 hK
  have hSK₀ : S₀ ⊆ K₀ := preimage_mono hSK
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hdiff (x : WithMetric (g t)) : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1
      (uncurry f) (t, x) :=
    contMDiffAt_uncurry_relativeVolumeDensity_ofWithMetric
      (g := g) (x := x) ((hflow.isSmoothMetricFamilyOn.contMDiffAt
        (mem_interior_iff_mem_nhds.mp ht) x.ofWithMetric).of_le (by simp))
  have hd (x : WithMetric (g t)) :
      deriv (fun τ ↦ f τ x) t = -(g t).scalarCurvature x.ofWithMetric := by
    have h := hasDerivWithinAt_relativeVolumeDensity_of_ricciFlow (g := g) (t := t)
      (g t) x.ofWithMetric (s := univ) (fun v w ↦ by
        simpa only [(g t).ricciTensor_def] using
          ((hflow.isRicciFlowAt ht).hasDerivAt x.ofWithMetric v w).hasDerivWithinAt (s := univ))
    simpa only [f, relativeVolumeDensity_self, mul_one] using
      (hasDerivWithinAt_univ.mp h).deriv
  have hfin : μ K₀ ≠ ⊤ := (lt_of_le_of_lt
    (Measure.restrict_le_self _) hK₀.measure_lt_top).ne
  have hint := hK₀.hasDerivAt_setIntegral_of_contMDiffAt (J := I) (μ := μ)
    hK₀.isClosed.measurableSet hfin (fun x _ ↦ hdiff x)
  have hrestrict : μ.restrict K₀ = μ := by
    simp only [μ, Measure.restrict_restrict hK₀.isClosed.measurableSet, inter_eq_right.mpr hSK₀]
  rw [hrestrict] at hint
  simp only [hd, integral_neg] at hint
  simpa only [f, μ, S₀,
    riemannianVolume_real_eq_setIntegral_relativeVolumeDensity (g t) _ S] using hint

omit [MeasurableSpace M] [BorelSpace M] in
/-- The derivative of total volume on a compact Ricci flow is minus the total
scalar curvature at every interior time. -/
theorem IsRicciFlowOn.hasDerivAt_riemannianTotalVolume [CompactSpace M]
    (hflow : IsRicciFlowOn g J) (ht : t ∈ interior J) :
    HasDerivAt (fun τ ↦ riemannianTotalVolume I (WithMetric (g τ)))
      (-(∫ x : WithMetric (g t), (g t).scalarCurvature x.ofWithMetric
        ∂riemannianVolume I (WithMetric (g t)))) t := by
  simpa only [riemannianTotalVolume_def, preimage_univ, Measure.restrict_univ]
    using hflow.hasDerivAt_riemannianVolume_real (S := univ) ht isCompact_univ subset_rfl

/-- An interior upper bound on integrated scalar curvature limits the loss of fixed-set
volume between any two ordered times in a convex time set. -/
theorem IsRicciFlowOn.riemannianVolume_real_sub_mul_le_of_setIntegral_scalarCurvature_le
    (hflow : IsRicciFlowOn g J) (hJ : Convex ℝ J) {a b : ℝ}
    (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b)
    (hS : MeasurableSet S) (hK : IsCompact K) (hSK : S ⊆ K) {P : ℝ}
    (hP : ∀ t ∈ interior J, (∫ x in WithMetric.ofWithMetric ⁻¹' S,
      (g t).scalarCurvature x.ofWithMetric ∂riemannianVolume I (WithMetric (g t))) ≤ P) :
    (riemannianVolume I (WithMetric (g a))).real (WithMetric.ofWithMetric ⁻¹' S) - P * (b - a) ≤
      (riemannianVolume I (WithMetric (g b))).real (WithMetric.ofWithMetric ⁻¹' S) := by
  have hcont := hflow.isSmoothMetricFamilyOn.continuousOn_riemannianVolume_real
    hS hK hK.isClosed.measurableSet hSK
  have hd (t : ℝ) (ht : t ∈ interior J) :=
    hflow.hasDerivAt_riemannianVolume_real ht hK hSK
  have h := hJ.mul_sub_le_image_sub_of_le_deriv (C := -P) hcont
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hd t ht).deriv]; exact neg_le_neg (hP t ht)) a ha b hb hab
  linarith only [h]

/-- Nonnegative integrated scalar curvature at interior times makes fixed-set volume
nonincreasing on a convex time set. -/
theorem IsRicciFlowOn.antitoneOn_riemannianVolume_real_of_setIntegral_scalarCurvature_nonneg
    (hflow : IsRicciFlowOn g J) (hJ : Convex ℝ J) (hS : MeasurableSet S)
    (hK : IsCompact K) (hSK : S ⊆ K)
    (hR : ∀ t ∈ interior J, 0 ≤ ∫ x in WithMetric.ofWithMetric ⁻¹' S,
      (g t).scalarCurvature x.ofWithMetric ∂riemannianVolume I (WithMetric (g t))) :
    AntitoneOn (fun t ↦ (riemannianVolume I (WithMetric (g t))).real
      (WithMetric.ofWithMetric ⁻¹' S)) J := by
  apply antitoneOn_of_deriv_nonpos hJ
    (hflow.isSmoothMetricFamilyOn.continuousOn_riemannianVolume_real
      hS hK hK.isClosed.measurableSet hSK)
  · intro s hs
    exact (hflow.hasDerivAt_riemannianVolume_real hs hK hSK).differentiableAt
      |>.differentiableWithinAt
  · intro s hs
    rw [(hflow.hasDerivAt_riemannianVolume_real hs hK hSK).deriv]
    exact neg_nonpos.mpr (hR s hs)

end TauCeti

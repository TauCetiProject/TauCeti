/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Equation
public import TauCeti.Geometry.Manifold.Riemannian.TotalCurvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.CompactSupport
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
import TauCeti.Geometry.RicciFlow.Volume.Density
import TauCeti.Geometry.RicciFlow.Volume.FixedSet
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The conformal form and area of surface Ricci flow

On a surface, the metric velocity is minus scalar curvature times the metric. The
relative area density has the same logarithmic derivative, so it gives the conformal
factor between any two time slices. On a closed surface, total scalar curvature is
constant and area is affine in time.
The time set can contain its endpoints, so these identities apply to the initial metric
of a flow on a half-open interval.

## References

* B. Chow and D. Knopf, *The Ricci Flow: An Introduction*, Chapter 5.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Bundle.ContMDiffRiemannianMetric CovariantDerivative MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

local notation "Metric" =>
  ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)

/-- On a surface, the metric velocity within the flow's time set is minus scalar
curvature times the metric. -/
theorem IsRicciFlowOn.hasDerivWithinAt_inner_of_finrank_eq_two
    {g : ℝ → Metric} {s : Set ℝ} {t : ℝ} (h : IsRicciFlowOn g s)
    (hdim : Module.finrank ℝ E = 2) (ht : t ∈ s) (x : M) (u v : TangentSpace I x) :
    HasDerivWithinAt (fun q ↦ (g q).inner x u v)
      (-(g t).scalarCurvature x * (g t).inner x u v) s t := by
  refine (h.hasDerivWithinAt t ht x u v).congr_deriv ?_
  rw [(g t).ricciTensor_eq_scalarCurvature_div_two_mul_inner_of_finrank_eq_two hdim x u v]
  ring

/-- At two times in a preconnected time set of a surface Ricci flow, the ratio of each
metric coefficient to the relative area density is its value at the reference time. -/
theorem IsRicciFlowOn.inner_eq_relativeVolumeDensity_mul_of_finrank_eq_two
    {g : ℝ → Metric} {s : Set ℝ} {t t₀ : ℝ}
    (h : IsRicciFlowOn g s) (hdim : Module.finrank ℝ E = 2)
    (hconnected : IsPreconnected s) (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (x : M) (u v : TangentSpace I x) :
    (g t).inner x u v = relativeVolumeDensity (g t₀) (g t) x * (g t₀).inner x u v := by
  let J (q : ℝ) := relativeVolumeDensity (g t₀) (g q) x
  let p (q : ℝ) := (g q).inner x u v / J q
  have hp (q : ℝ) (hq : q ∈ s) : HasDerivWithinAt p 0 s q := by
    have hmetric := h.hasDerivWithinAt_inner_of_finrank_eq_two hdim hq x u v
    have hvol := (g t₀).hasDerivWithinAt_relativeVolumeDensity_of_ricciFlow
      (g := g) (t := q) x (s := s) fun a b ↦ by
        simpa only [(g q).ricciTensor_def] using h.hasDerivWithinAt q hq x a b
    have hquot := hmetric.fun_div hvol (relativeVolumeDensity_ne_zero (g t₀) (g q) x)
    refine hquot.congr_deriv ?_
    have hcancel : -(g q).scalarCurvature x * (g q).inner x u v * J q -
        (g q).inner x u v * (-(g q).scalarCurvature x * J q) = 0 := by ring
    rw [hcancel, zero_div]
  have heq : p t = p t₀ := by
    simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using
      hconnected.convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
        hp (fun _ _ ↦ by simp) ht₀ ht
  have hratio : (g t).inner x u v / J t = (g t₀).inner x u v := by
    simpa only [p, J, relativeVolumeDensity_self, div_one] using heq
  simpa only [J, mul_comm] using
    (div_eq_iff (relativeVolumeDensity_ne_zero (g t₀) (g t) x)).mp hratio

/-- A surface Ricci flow stays in the conformal class of any one of its time slices.
The smooth rescaling function is the relative volume density. -/
theorem IsRicciFlowOn.eq_rescale_relativeVolumeDensity_of_finrank_eq_two
    {g : ℝ → Metric} {s : Set ℝ} {t t₀ : ℝ}
    (h : IsRicciFlowOn g s) (hdim : Module.finrank ℝ E = 2)
    (hconnected : IsPreconnected s) (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    ∃ hJ : ContMDiff I 𝓘(ℝ) ∞ (relativeVolumeDensity (g t₀) (g t)),
      g t = (g t₀).rescale (relativeVolumeDensity (g t₀) (g t)) hJ
        (relativeVolumeDensity_pos (g t₀) (g t)) := by
  have : IsManifold I ((↑(⊤ : ℕ∞) : ℕ∞ω) + 1) M := by
    simpa using ‹IsManifold I ∞ M›
  refine ⟨contMDiff_relativeVolumeDensity (g t₀) (g t)
    (k := (↑(⊤ : ℕ∞) : ℕ∞ω)) le_rfl le_rfl, ?_⟩
  ext x u v
  rw [rescale_inner]
  exact h.inner_eq_relativeVolumeDensity_mul_of_finrank_eq_two hdim hconnected ht₀ ht x u v

variable [I.Boundaryless] [CompactSpace M]

/-- A Ricci flow on a closed surface preserves the integral of scalar curvature. -/
theorem IsRicciFlowOn.integral_scalarCurvature_eq_of_finrank_eq_two
    {g : ℝ → Metric} {s : Set ℝ} {t t₀ : ℝ}
    (h : IsRicciFlowOn g s) (hdim : Module.finrank ℝ E = 2)
    (hconnected : IsPreconnected s) (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    (∫ x : WithMetric (g t), (g t).scalarCurvature x.ofWithMetric
      ∂riemannianVolume I (WithMetric (g t))) =
    ∫ x : WithMetric (g t₀), (g t₀).scalarCurvature x.ofWithMetric
      ∂riemannianVolume I (WithMetric (g t₀)) := by
  obtain ⟨hJ, heq⟩ := h.eq_rescale_relativeVolumeDensity_of_finrank_eq_two
    hdim hconnected ht₀ ht
  let total (m : Metric) :=
    ∫ x : WithMetric m, m.scalarCurvature x.ofWithMetric ∂riemannianVolume I (WithMetric m)
  exact (congrArg total heq).trans
    ((g t₀).integral_scalarCurvature_rescale_of_finrank_eq_two hdim hJ
      (relativeVolumeDensity_pos (g t₀) (g t)))

/-- Along a closed surface Ricci flow, the area is affine in time with slope equal to
minus the integrated scalar curvature at the reference time. -/
theorem IsRicciFlowOn.riemannianTotalVolume_eq_sub_of_finrank_eq_two
    {g : ℝ → Metric} {s : Set ℝ} {t t₀ : ℝ}
    (h : IsRicciFlowOn g s) (hdim : Module.finrank ℝ E = 2)
    (hconnected : IsPreconnected s) (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    riemannianTotalVolume I (WithMetric (g t)) =
      riemannianTotalVolume I (WithMetric (g t₀)) -
      (t - t₀) * (∫ x : WithMetric (g t₀), (g t₀).scalarCurvature x.ofWithMetric
        ∂riemannianVolume I (WithMetric (g t₀))) := by
  borelize M
  let A (q : ℝ) := riemannianTotalVolume I (WithMetric (g q))
  let R := ∫ x : WithMetric (g t₀), (g t₀).scalarCurvature x.ofWithMetric
    ∂riemannianVolume I (WithMetric (g t₀))
  have hA : ContinuousOn A s := h.isSmoothMetricFamilyOn.continuousOn_riemannianTotalVolume
  have hd (q : ℝ) (hq : q ∈ interior s) : HasDerivAt A (-R) q := by
    simpa only [A, R, h.integral_scalarCurvature_eq_of_finrank_eq_two hdim
      hconnected ht₀ (interior_subset hq)] using h.hasDerivAt_riemannianTotalVolume hq
  have hdiff : DifferentiableOn ℝ A (interior s) :=
    fun q hq ↦ (hd q hq).differentiableAt.differentiableWithinAt
  have hsecant (x y : ℝ) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≤ y) :
      A y - A x = -R * (y - x) :=
    le_antisymm
      (hconnected.convex.image_sub_le_mul_sub_of_deriv_le hA hdiff
        (fun q hq ↦ le_of_eq (hd q hq).deriv) x hx y hy hxy)
      (hconnected.convex.mul_sub_le_image_sub_of_le_deriv hA hdiff
        (fun q hq ↦ le_of_eq (hd q hq).deriv.symm) x hx y hy hxy)
  calc
    A t = A t₀ - (t - t₀) * R := by
      rcases le_total t₀ t with hle | hle
      · linarith only [hsecant t₀ t ht₀ ht hle]
      · linarith only [hsecant t t₀ ht ht₀ hle]

/-- Positive total scalar curvature gives a strict upper bound on every admissible time
of a closed surface Ricci flow. -/
theorem IsRicciFlowOn.sub_lt_riemannianTotalVolume_div_integral_scalarCurvature_of_finrank_eq_two
    {g : ℝ → Metric} {s : Set ℝ} {t t₀ : ℝ}
    (h : IsRicciFlowOn g s) (hdim : Module.finrank ℝ E = 2)
    (hconnected : IsPreconnected s) (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (hR : 0 < ∫ x : WithMetric (g t₀), (g t₀).scalarCurvature x.ofWithMetric
      ∂riemannianVolume I (WithMetric (g t₀))) :
    t - t₀ <
      riemannianTotalVolume I (WithMetric (g t₀)) /
      (∫ x : WithMetric (g t₀), (g t₀).scalarCurvature x.ofWithMetric
        ∂riemannianVolume I (WithMetric (g t₀))) := by
  have : Nonempty M := by
    rcases isEmpty_or_nonempty M with hM | hM
    · let _ : IsEmpty (WithMetric (g t₀)) := ⟨fun x ↦ hM.false x.ofWithMetric⟩
      exact (hR.ne' integral_of_isEmpty).elim
    · exact hM
  have hA : 0 < riemannianTotalVolume I (WithMetric (g t)) := riemannianTotalVolume_pos
  rw [h.riemannianTotalVolume_eq_sub_of_finrank_eq_two hdim hconnected ht₀ ht] at hA
  exact (lt_div_iff₀ hR).2 (sub_pos.mp hA)

end TauCeti

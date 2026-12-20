/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Cone
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.BallVolume
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
import TauCeti.Geometry.Manifold.Riemannian.Restriction.BallVolume
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.InnerProductSpace
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Distance
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.InnerProductSpace

/-!
# Distance and volume on the positive radius domain

With the restricted standard metric, the radius domain contracts distance into the real line.
An intrinsic ball that fits inside the domain has volume twice its radius.
-/

public noncomputable section

open Bundle Manifold MeasureTheory TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold

namespace TauCeti.Manifold.Cone

local notation "lineMetric" =>
  ContMDiffRiemannianMetric.ofLE (riemannianMetricVectorSpace ℝ) (m := ∞) le_top
local notation "axisMetric" =>
  ContMDiffRiemannianMetric.restrictOpenTangentSpace lineMetric radiusDomain

/-- Inclusion of the positive radius domain into the real line contracts extended distance. -/
theorem edist_le_riemannianEDist_radiusDomain (a b : radiusDomain) :
    edist (a : ℝ) (b : ℝ) ≤ riemannianEDist 𝓘(ℝ)
      (toWithMetric axisMetric a) (toWithMetric axisMetric b) := by
  rw [← riemannianEDist_vectorSpace_eq_edist (n := ∞) le_top]
  let : RiemannianBundle (TangentSpace 𝓘(ℝ) : ℝ → Type _) :=
    ⟨ContMDiffRiemannianMetric.toRiemannianMetric lineMetric⟩
  let : RiemannianBundle (TangentSpace 𝓘(ℝ) : radiusDomain → Type _) :=
    ⟨ContMDiffRiemannianMetric.toRiemannianMetric axisMetric⟩
  have hi := ContMDiffRiemannianMetric.isLocalRiemannianIsometry_restrictOpenTangentSpace
    lineMetric radiusDomain
  have hline : riemannianEDist 𝓘(ℝ) (a : ℝ) (b : ℝ) = riemannianEDist 𝓘(ℝ)
      (toWithMetric lineMetric (a : ℝ)) (toWithMetric lineMetric (b : ℝ)) :=
    (ContMDiffRiemannianMetric.riemannianEDist_toWithMetric_eq lineMetric (a : ℝ) (b : ℝ)).symm
  have haxis : riemannianEDist 𝓘(ℝ) a b = riemannianEDist 𝓘(ℝ)
      (toWithMetric axisMetric a) (toWithMetric axisMetric b) :=
    (ContMDiffRiemannianMetric.riemannianEDist_toWithMetric_eq axisMetric a b).symm
  exact hline.ge.trans (hi.riemannianEDist_le a b |>.trans haxis.le)

/-- An intrinsic ball in the positive radius domain has volume twice its radius
when the radius is at most the center's distance from zero. -/
theorem riemannianVolume_radiusDomain_riemannianEDist_lt (a : radiusDomain)
    {r : ℝ} (ha : r ≤ (a : ℝ)) :
    riemannianVolume 𝓘(ℝ) (WithMetric axisMetric)
      {b | riemannianEDist 𝓘(ℝ) b (toWithMetric axisMetric a) < ENNReal.ofReal r} =
      ENNReal.ofReal (2 * r) := by
  have hsub (b : ℝ)
      (hb : riemannianEDist 𝓘(ℝ) (toWithMetric lineMetric (a : ℝ))
        (toWithMetric lineMetric b) < ENNReal.ofReal r) : b ∈ radiusDomain := by
    rw [riemannianEDist_vectorSpace_eq_edist, edist_lt_ofReal, Real.dist_eq] at hb
    exact mem_radiusDomain.mpr (by linarith [(abs_lt.mp hb).2])
  let l := lineMetric
  rw [l.riemannianVolume_withMetric_riemannianEDist_lt_restrictOpenTangentSpace radiusDomain a hsub]
  let : IsContinuousRiemannianBundle ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ)) (n := ∞)
  have h := (riemannianIsometryVectorSpace (n := ∞) le_top).riemannianVolume_riemannianEDist_lt
    (toWithMetric lineMetric (a : ℝ)) (ENNReal.ofReal r)
  rw [riemannianIsometryVectorSpace_apply, ofWithMetric_toWithMetric,
    riemannianVolume_riemannianEDist_lt_real] at h
  exact h.symm

end TauCeti.Manifold.Cone

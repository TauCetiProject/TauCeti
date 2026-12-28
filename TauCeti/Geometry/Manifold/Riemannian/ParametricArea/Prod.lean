/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

import TauCeti.Geometry.Manifold.MFDeriv.Prod
public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import TauCeti.Geometry.Manifold.Riemannian.Rademacher

/-!
# Parametric area of maps into Riemannian products

Projection to the second factor does not increase the parametric area of a map locally
Lipschitz on the interior of a carrier that agrees almost everywhere with its interior.
-/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set
open scoped ENNReal Manifold NNReal TauCeti

namespace TauCeti

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {V E E' H H' M N : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  [PseudoEMetricSpace M] [ChartedSpace H M] [PseudoEMetricSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun x : N ↦ TangentSpace J x)]
  [IsRiemannianManifold I M] [IsRiemannianManifold J N]
  [IsManifold I 1 M] [IsManifold J 1 N]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E' (fun x : N ↦ TangentSpace J x)]

/-- Projection to the second factor contracts area on a carrier that agrees almost everywhere
with its interior, for a map that is locally Lipschitz on the interior. -/
theorem parametricAreaOn_snd_le {s : Set V} {a : V → M × N}
    (hae : s =ᵐ[volume] interior s) (ha : LocallyLipschitzOn (interior s) a) :
    parametricAreaOn J (Prod.snd ∘ a) s ≤ parametricAreaOn (I.prod J) a s := by
  have hdiff : ∀ᵐ x ∂volume.restrict s,
      MDifferentiableAt 𝓘(ℝ, V) (I.prod J) a x ∧
      MDifferentiableAt (I.prod J) J Prod.snd (a x) ∧
      ‖mfderiv (I.prod J) J Prod.snd (a x)‖ ≤ ((1 : ℝ≥0) : ℝ) := by
    rw [Measure.restrict_congr_set hae]
    filter_upwards [ha.ae_restrict_mdifferentiableAt_prod
      (I := I) (J := J) isOpen_interior (μ := volume)] with x hx
    refine ⟨hx, mdifferentiable_snd _, ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_⟩
    intro v
    simpa only [NNReal.coe_one, one_mul, Manifold.tangentSpaceProdEquiv_apply, mfderiv_snd_apply]
      using Manifold.norm_tangentSpaceProdEquiv_snd_le (a x) v
  simpa using hdiff.parametricAreaOn_postcomp_le

end TauCeti

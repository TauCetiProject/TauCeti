/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Calibrated.Basic
public import TauCeti.Geometry.Manifold.SmoothSingular.Mass

/-!
# The calibration inequality for smooth chains

The absolute integral of a calibration over a chain in the canonical smooth singular complex
is bounded by the chain mass.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold Simplicial

namespace TauCeti

/-- The absolute integral of a calibration over a chain in the canonical smooth singular complex
is bounded by the mass of its simplex coefficient sum. -/
theorem IsCalibration.abs_integrationCochain_le_smoothChainMass
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {p : ℕ}
    {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
    {R : Type} [SeminormedRing R] [Module R ℝ] [IsBoundedSMul R ℝ]
    {g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : N → Type _)}
    {φ : RoughForm I N ℝ p} (hφ : IsCalibration g φ)
    (c : ((smoothSingularSubcomplex I N : SSet).chainComplex (ModuleCat.of R R)).X p) :
    |(integrationCochain φ).hom c| ≤
      g.smoothChainMass ((smoothSingularSubcomplex I N : SSet).chainsLinearEquivFinsupp R p c) := by
  rw [integrationCochain_apply, ← Real.norm_eq_abs]
  simpa only [one_mul] using
    g.norm_chainIntegral_le_mul_smoothChainMass_of_opNorm_le _
      (fun σ _ x ↦ hφ.opNorm_le_one (σ.toContinuousMap x))

end TauCeti

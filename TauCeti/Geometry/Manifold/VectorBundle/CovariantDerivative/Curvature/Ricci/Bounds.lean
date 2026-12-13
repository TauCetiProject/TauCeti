/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Topology.VectorBundle.Riemannian.Comparison

/-!
# Ambient Ricci bounds on compact sets

Compact uniform bounds on the Ricci tensor control its contribution to the stability form
for tests supported in a compact part of the ambient manifold.
-/

public noncomputable section

open Bundle ContinuousLinearMap
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {V G N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace G] {J : ModelWithCorners ℝ V G} [TopologicalSpace N] [ChartedSpace G N]
  [T2Space N] [IsManifold J ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle V (fun y : N ↦ TangentSpace J y)]
  (cov : CovariantDerivative J V (TangentSpace J : N → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- Ricci curvature in a unit direction is uniformly bounded above and below
over an ambient compact set. -/
theorem exists_bound_abs_ricciTensor_unit_of_isCompact {K : Set N} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ v : TangentSpace J x, ‖v‖ = 1 →
      |cov.ricciTensor x v v| ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn_bilinear_bundle
    (b := id) (φ := fun x ↦ (cov.ricciTensor x).toContinuousBilinearMap)
    cov.contMDiff_ricciTensor.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx v hv ↦ ?_⟩
  have h := le_opNorm₂ (cov.ricciTensor x).toContinuousBilinearMap v v
  simpa only [LinearMap.toContinuousBilinearMap_apply, Real.norm_eq_abs, hv, mul_one] using
    h.trans (by rw [hv, mul_one, mul_one]; exact (hC x hx).trans (le_max_left _ _))

end CovariantDerivative

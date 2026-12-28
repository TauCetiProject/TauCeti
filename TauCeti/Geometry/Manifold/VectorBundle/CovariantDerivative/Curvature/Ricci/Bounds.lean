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

## Main results

* `CovariantDerivative.exists_bound_abs_ricciTensor_unit_of_isCompact`: Ricci curvature in a
  unit direction is uniformly bounded over a compact set.
* `CovariantDerivative.exists_nonneg_forall_mul_neg_le_ricciTensor_of_isCompact`: over a compact
  set, `(n - 1) (-C) ‖v‖² ≤ Ric(v, v)` for some `C ≥ 0`, the lower Ricci bound taken by Bishop
  comparison.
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

/-- Over an ambient compact set, the Ricci tensor is bounded below in the form of the Bishop
comparison hypothesis, with a curvature `-C ≤ 0`. -/
theorem exists_nonneg_forall_mul_neg_le_ricciTensor_of_isCompact {K : Set N} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ v : TangentSpace J x,
      ((Module.finrank ℝ V - 1 : ℕ) : ℝ) * -C * ‖v‖ ^ 2 ≤ cov.ricciTensor x v v := by
  obtain ⟨C, hC, hRic⟩ := cov.exists_bound_abs_ricciTensor_unit_of_isCompact hK
  refine ⟨C, hC, fun x hx v ↦ ?_⟩
  rcases Nat.lt_or_ge 1 (Module.finrank ℝ V) with h2 | h1
  · rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    -- Apply the bound to the unit vector `v / ‖v‖`.
    have h := (abs_le.1 (hRic x hx (‖v‖⁻¹ • v)
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv'.ne']))).1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    have hsq : ‖v‖⁻¹ * (‖v‖⁻¹ * cov.ricciTensor x v v) = cov.ricciTensor x v v / ‖v‖ ^ 2 := by
      field_simp
    rw [hsq, le_div_iff₀ (by positivity)] at h
    have hn1 : (1 : ℝ) ≤ ((Module.finrank ℝ V - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ Module.finrank ℝ V - 1)
    nlinarith [mul_nonneg hC (sq_nonneg ‖v‖)]
  · rw [show Module.finrank ℝ V - 1 = 0 by omega, cov.ricciTensor_eq_zero_of_finrank_le_one _ h1]
    simp

end CovariantDerivative

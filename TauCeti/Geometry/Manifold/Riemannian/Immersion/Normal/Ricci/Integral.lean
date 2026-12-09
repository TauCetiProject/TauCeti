/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Normal.Ricci.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Bounds
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Integrability of the normal Ricci term with ambient compact support

This controls the signed Ricci contribution to stability for ambient tests whose restriction
to the regular hypersurface can reach its singular set.
-/

public noncomputable section

open Bundle Filter Function MeasureTheory Module Set
open scoped ContDiff Manifold

namespace CovariantDerivative

open TauCeti

variable {E H M V G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [OpensMeasurableSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace G]
  {J : ModelWithCorners ℝ V G} [TopologicalSpace N] [ChartedSpace G N]
  [T2Space N] [IsManifold J ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 0 V (fun y : N ↦ TangentSpace J y)]
  (cov : CovariantDerivative J V (TangentSpace J : N → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- For a hypersurface immersion with locally finite area in the ambient manifold, the normal
Ricci term of a continuous compactly supported ambient test function is integrable. The preimage
of the support needs only finite measure. -/
theorem integrable_normalRicciTrace_mul_sq_comp_of_hasCompactSupport
    {f : M → N} (hf : ContMDiff I J 1 f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x)) (hr : finrank ℝ V = finrank ℝ E + 1)
    {μ : Measure M} (hμ : ∀ K : Set N, IsCompact K → μ (f ⁻¹' K) < ⊤)
    {ζ : N → ℝ} (hζ : Continuous ζ) (hζc : HasCompactSupport ζ) :
    Integrable (fun x ↦ cov.normalRicciTrace (I := I) f x * ζ (f x) ^ 2) μ := by
  have : IsContinuousRiemannianBundle V (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := 0)
  obtain ⟨C, hC, hRic⟩ := cov.exists_bound_abs_ricciTensor_unit_of_isCompact hζc.isCompact
  obtain ⟨B, hB⟩ := hζc.isCompact.exists_bound_of_continuousOn (hζ.pow 2).continuousOn
  let S := f ⁻¹' tsupport ζ
  have hS : MeasurableSet S := ((isClosed_tsupport ζ).preimage hf.continuous).measurableSet
  have hsup : support (fun x ↦ cov.normalRicciTrace (I := I) f x * ζ (f x) ^ 2) ⊆ S := by
    intro x hx
    by_contra h
    exact hx (by simp [notMem_tsupport_iff_eventuallyEq.1 h |>.eq_of_nhds])
  rw [← integrableOn_iff_integrable_of_support_subset hsup]
  refine (integrableOn_const (C := C * max B 0) (hμ _ hζc.isCompact).ne).mono'
    ((cov.continuous_normalRicciTrace_of_codim_one hf hinj hr).mul
      ((hζ.comp hf.continuous).pow 2)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hS] with x hx
  have hd := finrank_orthogonalNormalSpace_eq_one (hinj x) hr
  have : Nontrivial (orthogonalNormalSpace I J f x) := Module.nontrivial_of_finrank_eq_succ hd
  obtain ⟨ν, hν⟩ := exists_norm_eq (orthogonalNormalSpace I J f x) zero_le_one
  rw [Real.norm_eq_abs, abs_mul, cov.normalRicciTrace_eq_ricciTensor_of_finrank_eq_one hd ν hν]
  exact mul_le_mul (hRic (f x) hx ν hν) ((hB (f x) hx).trans (le_max_left _ _))
    (abs_nonneg _) hC

end CovariantDerivative

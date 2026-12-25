/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import TauCeti.Analysis.ODE.Peano

/-!
# Integral curves of continuous vector fields

On a manifold modelled on a finite-dimensional real normed space, a vector field which is merely
continuous near an interior point `x₀`, with no differentiability, has a local integral curve
through `x₀` (`TauCeti.Manifold.exists_isMIntegralCurveAt_of_continuousOn`). This is Peano's
existence theorem `TauCeti.exists_eq_forall_mem_Ioo_hasDerivAt_of_continuousOn` read in the
extended chart at `x₀`. Unlike integral curves of `C¹` vector fields, these need not be unique.

Applied to the geodesic spray of a connection on the tangent bundle, it gives geodesics with
prescribed initial data for connections whose coefficients are only continuous.

## References

* The chart argument transferring the solution of the equation in coordinates to an integral
  curve is that of Mathlib's `exists_isMIntegralCurveAt_of_contMDiffAt` (Winston Yin), where
  the Picard–Lindelöf theorem is used in place of Peano's.
-/

public section

open Filter Set
open scoped Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {v : (x : M) → TangentSpace I x} {x₀ : M} {U : Set M}

omit [FiniteDimensional ℝ E] in
/-- A vector field continuous on a neighbourhood of the interior point `x₀` reads, in the extended
chart at `x₀`, as a map of the model space continuous on a neighbourhood of the image of `x₀`. -/
private theorem exists_mem_nhds_continuousOn_tangentCoordChange
    (hv : ContinuousOn (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) U) (hU : U ∈ 𝓝 x₀)
    (hx : I.IsInteriorPoint x₀) :
    ∃ S ∈ 𝓝 (extChartAt I x₀ x₀), ContinuousOn (fun y ↦
      tangentCoordChange I ((extChartAt I x₀).symm y) x₀ ((extChartAt I x₀).symm y)
        (v ((extChartAt I x₀).symm y))) S := by
  set S := interior (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' interior U
  have hS : IsOpen S :=
    ((continuousOn_extChartAt_symm x₀).mono interior_subset).isOpen_inter_preimage
      isOpen_interior isOpen_interior
  refine ⟨S, hS.mem_nhds ⟨I.isInteriorPoint_iff.1 hx, ?_⟩, fun y hy ↦ ?_⟩
  · rw [mem_preimage, extChartAt_to_inv]
    exact mem_interior_iff_mem_nhds.2 hU
  have hyt : y ∈ (extChartAt I x₀).target := interior_subset hy.1
  have hsrc : (extChartAt I x₀).symm y ∈ (chartAt H x₀).source := by
    rw [← extChartAt_source I]
    exact (extChartAt I x₀).map_target hyt
  -- Continuity of the section near `(extChartAt I x₀).symm y` is read in the chart at `x₀`.
  have h := (contMDiffAt_iff_of_mem_source (I := I) (I' := I.tangent) (n := 0)
    (f := fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (x := x₀)
    (y := (⟨x₀, v x₀⟩ : TangentBundle I M)) hsrc
    ((TangentBundle.mem_chart_source_iff _ _).2 hsrc)).1
    ((contMDiffOn_zero_iff.2 hv).contMDiffAt (mem_interior_iff_mem_nhds.1 hy.2))
  rw [(extChartAt I x₀).right_inv hyt] at h
  have hrange : range I ∈ 𝓝 y := mem_of_superset (isOpen_interior.mem_nhds hy.1)
    (interior_subset.trans (extChartAt_target_subset_range x₀))
  -- The fibre coordinate of the chart of `TM` at `(x₀, v x₀)` is the tangent coordinate change.
  exact (h.2.continuousWithinAt.continuousAt hrange).snd.continuousWithinAt

/-- **Peano's theorem for integral curves.** On a manifold modelled on a finite-dimensional real
normed space, a vector field `v` that is continuous on a neighbourhood of an interior point `x₀`
has an integral curve `γ` with `γ t₀ = x₀`, defined on a neighbourhood of `t₀`. The vector field
need not be differentiable, and such integral curves need not be unique. -/
theorem exists_isMIntegralCurveAt_of_continuousOn
    (hv : ContinuousOn (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) U) (hU : U ∈ 𝓝 x₀)
    (hx : I.IsInteriorPoint x₀) (t₀ : ℝ) :
    ∃ γ : ℝ → M, γ t₀ = x₀ ∧ IsMIntegralCurveAt γ v t₀ := by
  obtain ⟨S, hS, hcont⟩ := exists_mem_nhds_continuousOn_tangentCoordChange hv hU hx
  -- Solve the equation in the chart at `x₀` with Peano's theorem.
  obtain ⟨ε, hε, f, hf1, hf2⟩ := exists_eq_forall_mem_Ioo_hasDerivAt_of_continuousOn (t₀ := t₀)
    (s := univ ×ˢ S)
    (f := fun _ y ↦ tangentCoordChange I ((extChartAt I x₀).symm y) x₀ ((extChartAt I x₀).symm y)
      (v ((extChartAt I x₀).symm y)))
    (hcont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2) (prod_mem_nhds univ_mem hS)
  -- Near `t₀` the solution stays in the interior of the chart target.
  have hnhds : f ⁻¹' interior (extChartAt I x₀).target ∈ 𝓝 t₀ :=
    (hf2 t₀ ⟨by linarith, by linarith⟩).continuousAt.preimage_mem_nhds
      (hf1 ▸ isOpen_interior.mem_nhds (I.isInteriorPoint_iff.1 hx))
  refine ⟨(extChartAt I x₀).symm ∘ f, by rw [Function.comp_apply, hf1, extChartAt_to_inv],
    isMIntegralCurveAt_iff.2 ⟨_, inter_mem
      (Ioo_mem_nhds (show t₀ - ε < t₀ by linarith) (show t₀ < t₀ + ε by linarith)) hnhds,
      fun t ht ↦ ?_⟩⟩
  set xₜ : M := (extChartAt I x₀).symm (f t) with hxₜ
  have h : HasDerivAt f (tangentCoordChange I xₜ x₀ xₜ (v xₜ)) t := hf2 t ht.1
  have hf3 : f t ∈ interior (extChartAt I x₀).target := ht.2
  have hf3' := mem_of_mem_of_subset hf3 interior_subset
  have hft1 := mem_preimage.mp <|
    mem_of_mem_of_subset hf3' (extChartAt I x₀).target_subset_preimage_source
  have hft2 := mem_extChartAt_source (I := I) xₜ
  -- The derivative of the curve read in the chart at its current point `xₜ` is `v xₜ`.
  have hchange : HasFDerivAt (extChartAt I xₜ ∘ (extChartAt I x₀).symm)
      (tangentCoordChange I x₀ xₜ xₜ) (f t) := by
    refine HasFDerivWithinAt.hasFDerivAt (s := range I) ?_ <|
      mem_nhds_iff.mpr ⟨interior (extChartAt I x₀).target,
        subset_trans interior_subset (extChartAt_target_subset_range ..), isOpen_interior, hf3⟩
    rw [← (extChartAt I x₀).right_inv hf3']
    exact hasFDerivWithinAt_tangentCoordChange ⟨hft1, hft2⟩
  have hd : HasDerivAt ((extChartAt I xₜ ∘ (extChartAt I x₀).symm) ∘ f) (v xₜ : E) t :=
    (hchange.comp_hasDerivAt t h).congr_deriv <| by
      have h₁ : tangentCoordChange I x₀ xₜ xₜ (tangentCoordChange I xₜ x₀ xₜ (v xₜ)) =
          tangentCoordChange I xₜ xₜ xₜ (v xₜ) := tangentCoordChange_comp ⟨⟨hft2, hft1⟩, hft2⟩
      exact h₁.trans (tangentCoordChange_self hft2)
  apply HasMFDerivAt.hasMFDerivWithinAt
  refine ⟨(continuousAt_extChartAt_symm'' hf3').comp h.continuousAt,
    HasDerivWithinAt.hasFDerivWithinAt ?_⟩
  rw [hxₜ] at hd
  simpa only [mfld_simps, Function.comp_assoc] using hd.hasDerivWithinAt (s := univ)

end TauCeti.Manifold

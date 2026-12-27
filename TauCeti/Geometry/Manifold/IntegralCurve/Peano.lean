/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import TauCeti.Analysis.ODE.Peano
import TauCeti.Geometry.Manifold.IntegralCurve.Basic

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

* The chart argument follows Mathlib's `exists_isMIntegralCurveAt_of_contMDiffAt` (Winston Yin),
  with Peano's theorem in place of Picard–Lindelöf's; the solution in coordinates is transferred
  to an integral curve by `IsMIntegralCurveAt.of_extChartAt_symm`.
-/

public section

open Filter Set
open scoped Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {v : (x : M) → TangentSpace I x} {x₀ : M} {U : Set M}

/-- **Peano's theorem for integral curves.** On a manifold modelled on a finite-dimensional real
normed space, a vector field `v` that is continuous on a neighbourhood of an interior point `x₀`
has an integral curve `γ` with `γ t₀ = x₀`, defined on a neighbourhood of `t₀`. The vector field
need not be differentiable, and such integral curves need not be unique. -/
theorem exists_isMIntegralCurveAt_of_continuousOn
    (hv : ContinuousOn (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) U) (hU : U ∈ 𝓝 x₀)
    (hx : I.IsInteriorPoint x₀) (t₀ : ℝ) :
    ∃ γ : ℝ → M, γ t₀ = x₀ ∧ IsMIntegralCurveAt γ v t₀ := by
  obtain ⟨S, hS, hcont⟩ := exists_mem_nhds_continuousOn_tangentCoordChange hv hU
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
  exact ⟨(extChartAt I x₀).symm ∘ f, by rw [Function.comp_apply, hf1, extChartAt_to_inv],
    IsMIntegralCurveAt.of_extChartAt_symm hnhds
      (eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) hf2)⟩

end TauCeti.Manifold

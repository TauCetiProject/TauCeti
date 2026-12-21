/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

/-!
# Derivatives of extended chart transitions

On a boundaryless manifold, the total Fréchet derivative of the change of extended charts at the
chart image of a point `z` equals the tangent coordinate change at `z`, for every `z`
(`TauCeti.fderiv_extChartAt_comp_extChartAt_symm`). When `z` lies in both chart sources, this is
the derivative of the geometric chart transition at the chart image of `z`.

The transition `e.extend I ∘ (extChartAt I x).symm` from the preferred extended chart at `x` to
the extended chart `e` of the `C^n` maximal atlas, with `x ∈ e.source`, is `C^n` at the chart
image of `x` (`TauCeti.contDiffAt_extend_comp_extChartAt_symm`), with invertible derivative there
(`TauCeti.isInvertible_fderiv_extend_comp_extChartAt_symm`), and near that point the inverse of
`e.extend I` undoes it back to the inverse of the preferred chart
(`TauCeti.extend_symm_comp_extend_comp_extChartAt_symm_eventuallyEq`). Together these let a
coordinate expression in the preferred chart be rewritten in any chart of the maximal atlas.

On a manifold with boundary or corners the tangent coordinate change between two extended charts
is injective on the intersection of their sources (`TauCeti.tangentCoordChange_injective`), and a
curve with a derivative within a set read in one extended chart has, read in another chart whose
source contains its value, the tangent coordinate change of that derivative
(`HasDerivWithinAt.extChartAt_comp_tangentCoordChange`). The curve need not be differentiable
as a map into the manifold at any other parameter, and the parameter set may be a closed interval
with the parameter at its end.
-/

public section

open scoped Manifold Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- On a boundaryless manifold, the total Fréchet derivative of the change of extended charts from
`x` to `y`, at the image of `z` under the chart at `x`, equals the tangent coordinate change from
`x` to `y` at `z`. Both expressions are total and agree for every `z`; when `z` lies in the sources
of both charts, they are the derivative of the geometric chart transition at the chart image of
`z`. -/
theorem fderiv_extChartAt_comp_extChartAt_symm [IsManifold I 1 M] [I.Boundaryless] (x y z : M) :
    fderiv 𝕜 (extChartAt I y ∘ (extChartAt I x).symm) (extChartAt I x z) =
      tangentCoordChange I x y z := by
  rw [tangentCoordChange_def, I.range_eq_univ, fderivWithin_univ]

/-- The tangent coordinate change from the extended chart at `x` to that at `y` is injective at a
point `z` of both chart sources: the coordinate change back from `y` to `x` inverts it. -/
theorem tangentCoordChange_injective [IsManifold I 1 M] {x y z : M}
    (h : z ∈ (extChartAt I x).source ∩ (extChartAt I y).source) :
    Function.Injective (tangentCoordChange I x y z) := fun v w hvw => by
  have hinv (v : E) : tangentCoordChange I y x z (tangentCoordChange I x y z v) = v := by
    rw [tangentCoordChange_comp ⟨h, h.1⟩, tangentCoordChange_self h.1]
  rw [← hinv v, ← hinv w, hvw]

/-- **Changing extended charts along a curve.** Let `γ` be a curve in a `C¹` manifold, continuous
within `s` at `t`, whose value at `t` lies in the sources of the extended charts at `x` and at
`y`. If `γ`, read in the chart at `x`, has derivative `u` within `s` at `t`, then read in the chart
at `y` it has as derivative the tangent coordinate change of `u`. -/
theorem _root_.HasDerivWithinAt.extChartAt_comp_tangentCoordChange [IsManifold I 1 M]
    {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜} {u : E} {x y : M}
    (hd : HasDerivWithinAt (extChartAt I x ∘ γ) u s t) (hγ : ContinuousWithinAt γ s t)
    (h : γ t ∈ (extChartAt I x).source ∩ (extChartAt I y).source) :
    HasDerivWithinAt (extChartAt I y ∘ γ) (tangentCoordChange I x y (γ t) u) s t := by
  have hT := (hasFDerivWithinAt_tangentCoordChange (I := I) h).comp_hasDerivWithinAt (x := t) hd
    fun τ _ => by rw [Function.comp_apply, extChartAt_coe]; exact Set.mem_range_self _
  -- Near `t` the curve stays in the source of the chart at `x`, where the transition from `x` to
  -- `y` composed with the chart at `x` is the chart at `y`.
  refine hT.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hγ.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds' h.1)] with τ hτ
    simp only [Function.comp_apply, (extChartAt I x).left_inv hτ]
  · simp only [Function.comp_apply, (extChartAt I x).left_inv h.1]

section Transition

variable {e : OpenPartialHomeomorph M H} {x : M}

/-- Near the chart image of `x`, the inverse of an extended chart `e` whose source contains `x`
undoes the transition from the preferred extended chart at `x` to `e`, giving back the inverse of
the preferred chart. -/
theorem extend_symm_comp_extend_comp_extChartAt_symm_eventuallyEq (hx : x ∈ e.source) :
    (e.extend I).symm ∘ (e.extend I ∘ (extChartAt I x).symm) =ᶠ[𝓝 (extChartAt I x x)]
      (extChartAt I x).symm := by
  have hmem : (extChartAt I x).symm ⁻¹' e.source ∈ 𝓝 (extChartAt I x x) :=
    (continuousAt_extChartAt_symm (I := I) x).preimage_mem_nhds
      (by simpa only [extChartAt_to_inv] using e.open_source.mem_nhds hx)
  filter_upwards [hmem] with y hy
  have hy' : (extChartAt I x).symm y ∈ (e.extend I).source := by rwa [e.extend_source]
  exact (e.extend I).left_inv hy'

variable [I.Boundaryless]

/-- On a boundaryless manifold, the transition from the preferred extended chart at `x` to a chart
`e` of the `C^n` maximal atlas whose source contains `x` is `C^n` at the chart image of `x`. -/
theorem contDiffAt_extend_comp_extChartAt_symm {n : WithTop ℕ∞}
    (he : e ∈ IsManifold.maximalAtlas I n M) (hx : x ∈ e.source) :
    ContDiffAt 𝕜 n (e.extend I ∘ (extChartAt I x).symm) (extChartAt I x x) :=
  contMDiffAt_iff_contDiffAt_comp_extChartAt_symm.mp (e.contMDiffAt_extend he hx)

/-- On a boundaryless manifold, the transition from the preferred extended chart at `x` to a chart
`e` of the `C¹` maximal atlas whose source contains `x` has invertible derivative at the chart
image of `x`. -/
theorem isInvertible_fderiv_extend_comp_extChartAt_symm
    (he : e ∈ IsManifold.maximalAtlas I 1 M) (hx : x ∈ e.source) :
    (fderiv 𝕜 (e.extend I ∘ (extChartAt I x).symm) (extChartAt I x x)).IsInvertible := by
  rw [← mvfderiv_eq_fderiv_comp_extChartAt_symm]
  exact isInvertible_mvfderiv_extend he hx

end Transition

end TauCeti

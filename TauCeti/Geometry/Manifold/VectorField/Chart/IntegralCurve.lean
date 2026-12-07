/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.VectorField.Pullback
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Integral curves read in a chart

On a manifold with a boundaryless model, a vector field `V` reads in the extended chart `φ` at a
point `x` as the coordinate field `mpullback 𝓘(ℝ, E) I φ.symm V : E → E`, which at `φ p` is the
image `dφ_p (V p)` of `V p` (`VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv`). A curve
staying in the chart domain is an integral curve of `V` on a set of times exactly when its image in
the chart solves the ordinary differential equation of the coordinate field on that set, and a
solution of that equation staying in the chart target is carried back by `φ.symm` to an integral
curve of `V`. This reduces statements about the integral curves of `V` near `x`, such as the local
stable and unstable manifolds at a zero, to the corresponding statements in the model space.

## Main results

* `IsMIntegralCurveOn.isIntegralCurveOn_extChartAt_comp`: an integral curve in the chart domain
  becomes a solution of the coordinate equation.
* `IsIntegralCurveOn.isMIntegralCurveOn_extChartAt_symm_comp`: a solution of the coordinate
  equation in the chart target becomes an integral curve.
* `TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn_extChartAt_comp`: the two notions agree for
  curves in the chart domain.
-/

public section

open Set VectorField
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {V : (x : M) → TangentSpace I x} {x : M} {s : Set ℝ}

/-- An integral curve of `V` on a set of times, with values in the domain of the extended chart at
`x`, is read in that chart as a solution of the ordinary differential equation of the coordinate
field of `V`. -/
theorem IsMIntegralCurveOn.isIntegralCurveOn_extChartAt_comp {γ : ℝ → M}
    (hγ : IsMIntegralCurveOn γ V s) (hγs : MapsTo γ s (extChartAt I x).source) :
    IsIntegralCurveOn (extChartAt I x ∘ γ)
      (fun _ ↦ mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V) s := by
  refine TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.1 (hγ.map_of_mfderiv_eq
    (fun t ht ↦ mdifferentiableAt_extChartAt ?_) fun t ht ↦ ?_)
  · simpa only [extChartAt_source] using hγs ht
  · exact (mpullback_extChartAt_symm_apply_eq_mfderiv V (hγs ht)
      (by simp only [I.range_eq_univ, Filter.univ_mem])).symm

/-- A solution of the ordinary differential equation of the coordinate field of `V` in the
extended chart at `x`, with values in the chart target on a set of times, is carried by the
inverse chart to an integral curve of `V` on that set. -/
theorem IsIntegralCurveOn.isMIntegralCurveOn_extChartAt_symm_comp {y : ℝ → E}
    (hy : IsIntegralCurveOn y (fun _ ↦ mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V) s)
    (hys : MapsTo y s (extChartAt I x).target) :
    IsMIntegralCurveOn ((extChartAt I x).symm ∘ y) V s := by
  have hy' : IsMIntegralCurveOn y
      (fun z ↦ (mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V z : TangentSpace 𝓘(ℝ, E) z)) s :=
    TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.2 hy
  refine hy'.map_of_mfderiv_eq (fun t ht ↦ ?_) fun t ht ↦ ?_
  · have h := mdifferentiableWithinAt_extChartAt_symm (I := I) (hys ht)
    rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at h
  · have h := isInvertible_mfderivWithin_extChartAt_symm (I := I) (hys ht)
    rw [I.range_eq_univ, mfderivWithin_univ] at h
    rw [mpullback_apply]
    exact h.self_apply_inverse _

namespace TauCeti

/-- **Integral curves in a chart.** A curve with values in the domain of the extended chart at
`x` on a set of times is an integral curve of `V` on that set exactly when its image in the chart
solves there the ordinary differential equation of the coordinate field of `V`. -/
theorem isMIntegralCurveOn_iff_isIntegralCurveOn_extChartAt_comp {γ : ℝ → M}
    (hγs : MapsTo γ s (extChartAt I x).source) :
    IsMIntegralCurveOn γ V s ↔
      IsIntegralCurveOn (extChartAt I x ∘ γ)
        (fun _ ↦ mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V) s := by
  refine ⟨fun hγ ↦ hγ.isIntegralCurveOn_extChartAt_comp hγs, fun hγ ↦ ?_⟩
  exact (hγ.isMIntegralCurveOn_extChartAt_symm_comp fun t ht ↦
    (extChartAt I x).map_source (hγs ht)).congr fun t ht ↦ ((extChartAt I x).left_inv (hγs ht)).symm

end TauCeti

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
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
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
* `TauCeti.exists_isMIntegralCurveOn_mapsTo_iff`: in displacement coordinates around a point `c`
  of the model space, such as `φ x`, the integral curves staying in the image under the inverse
  chart of a closed ball around `c` inside the chart target are exactly the solutions of the
  coordinate equation staying in the centred ball.
* `TauCeti.tendsto_of_isMIntegralCurveOn_mapsTo`: if the confined solutions of the coordinate
  equation in displacement coordinates around `c` tend to `0`, the confined integral curves tend
  to `φ.symm c`, which is `x` for `c = φ x`.
-/

public section

open Filter Metric Set VectorField
open scoped Manifold Topology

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
  · rw [mpullback_apply]
    exact (TauCeti.isInvertible_mfderiv_extChartAt_symm (I := I) (hys ht)).self_apply_inverse _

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

section Ball

variable {r : ℝ} {c : E}

/-- An integral curve of `V` on `s` staying in the image under the inverse chart of a closed ball
`closedBall c r` inside the chart target stays in the chart domain, and its displacement
`t ↦ φ (γ t) - c` in the chart solves the shifted coordinate equation and stays in
`closedBall 0 r`. -/
private theorem isIntegralCurveOn_extChartAt_sub_of_mapsTo
    (hr : closedBall c r ⊆ (extChartAt I x).target) {γ : ℝ → M}
    (hγ : IsMIntegralCurveOn γ V s)
    (hγB : MapsTo γ s ((extChartAt I x).symm '' closedBall c r)) :
    MapsTo γ s (extChartAt I x).source ∧
      IsIntegralCurveOn (fun t ↦ extChartAt I x (γ t) - c)
        (fun _ w ↦ mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V (c + w)) s ∧
      MapsTo (fun t ↦ extChartAt I x (γ t) - c) s (closedBall 0 r) := by
  set φ := extChartAt I x
  have hsrc : MapsTo γ s φ.source := fun t ht ↦ by
    obtain ⟨w, hw, hwt⟩ := hγB ht
    exact hwt ▸ φ.map_target (hr hw)
  refine ⟨hsrc, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · beta_reduce
    rw [add_sub_cancel]
    exact ((hγ.isIntegralCurveOn_extChartAt_comp hsrc) t ht).sub_const _
  · obtain ⟨w, hw, hwt⟩ := hγB ht
    rwa [mem_closedBall_zero_iff, ← mem_closedBall_iff_norm, ← hwt, φ.right_inv (hr hw)]

/-- Read in the extended chart at `x`, with displacement coordinates around a point `c` of the
model space, the integral curves of `V` on a set of times containing `0` that stay in the image
under the inverse chart of a closed ball `closedBall c r` inside the chart target are exactly the
solutions of the coordinate equation that stay in `closedBall 0 r`. The centre `c` is typically
`φ x`, or the chart image of a zero of `V` near `x`. -/
theorem exists_isMIntegralCurveOn_mapsTo_iff
    (hr : closedBall c r ⊆ (extChartAt I x).target) (h0 : (0 : ℝ) ∈ s) (p : M) :
    (∃ γ : ℝ → M, IsMIntegralCurveOn γ V s ∧ γ 0 = p ∧
        MapsTo γ s ((extChartAt I x).symm '' closedBall c r)) ↔
      ∃ z : E, (∃ y : ℝ → E, IsIntegralCurveOn y
          (fun _ w ↦ mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V (c + w)) s ∧
          y 0 = z ∧ MapsTo y s (closedBall 0 r)) ∧
        (extChartAt I x).symm (c + z) = p := by
  set φ := extChartAt I x
  constructor
  · rintro ⟨γ, hγ, rfl, hγB⟩
    obtain ⟨hsrc, hy, hyr⟩ := isIntegralCurveOn_extChartAt_sub_of_mapsTo hr hγ hγB
    refine ⟨φ (γ 0) - c, ⟨_, hy, rfl, hyr⟩, ?_⟩
    rw [add_sub_cancel, φ.left_inv (hsrc h0)]
  · rintro ⟨z, ⟨y, hy, rfl, hyr⟩, rfl⟩
    have hball : MapsTo (fun t ↦ c + y t) s (closedBall c r) := fun t ht ↦
      add_mem_closedBall_iff_norm.2 (mem_closedBall_zero_iff.1 (hyr ht))
    refine ⟨φ.symm ∘ fun t ↦ c + y t, ?_, rfl, fun t ht ↦ ⟨c + y t, hball ht, rfl⟩⟩
    exact IsIntegralCurveOn.isMIntegralCurveOn_extChartAt_symm_comp
      (fun t ht ↦ (hy t ht).const_add c) (hball.mono_right hr)

/-- If the solutions of the coordinate equation in displacement coordinates around a point `c` of
the model space, such as `φ x`, that stay in `closedBall 0 r` tend to `0` along a filter, then the
integral curves of `V` staying in the image under the inverse chart of `closedBall c r`, a ball
inside the chart target, tend to `φ.symm c` along it. -/
theorem tendsto_of_isMIntegralCurveOn_mapsTo
    (hr : closedBall c r ⊆ (extChartAt I x).target)
    {l : Filter ℝ} (hs : s ∈ l)
    (htend : ∀ y : ℝ → E, IsIntegralCurveOn y
      (fun _ w ↦ mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V (c + w)) s →
        MapsTo y s (closedBall 0 r) → Tendsto y l (𝓝 0))
    {γ : ℝ → M} (hγ : IsMIntegralCurveOn γ V s)
    (hγB : MapsTo γ s ((extChartAt I x).symm '' closedBall c r)) :
    Tendsto γ l (𝓝 ((extChartAt I x).symm c)) := by
  -- The displacement of the chart image is a confined solution, so it tends to `0`.
  obtain ⟨hsrc, hy, hyr⟩ := isIntegralCurveOn_extChartAt_sub_of_mapsTo hr hγ hγB
  set φ := extChartAt I x
  have hlim : Tendsto (fun t ↦ φ (γ t)) l (𝓝 c) := by
    simpa only [sub_add_cancel, zero_add] using (htend _ hy hyr).add_const c
  -- An empty ball confines no curve on a nonempty set of times, and then `l` is trivial.
  rcases (closedBall c r).eq_empty_or_nonempty with he | hne
  · have hs0 : s = ∅ := eq_empty_of_forall_notMem fun t ht ↦ by simpa [he] using hγB ht
    rw [hs0, empty_mem_iff_bot] at hs
    exact hs ▸ tendsto_bot
  -- The inverse chart is continuous at `c` and recovers `γ` on `s`.
  have hc : c ∈ φ.target := hr (mem_closedBall_self (nonempty_closedBall.1 hne))
  have h := ((continuousOn_extChartAt_symm x).continuousAt
    ((isOpen_extChartAt_target x).mem_nhds hc)).tendsto.comp hlim
  exact h.congr' (mem_of_superset hs fun t ht ↦ φ.left_inv (hsrc ht))

end Ball

end TauCeti

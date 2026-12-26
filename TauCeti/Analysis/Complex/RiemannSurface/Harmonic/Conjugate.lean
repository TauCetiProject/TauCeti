/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Complex.Harmonic.Analytic
import TauCeti.Topology.OpenPartialHomeomorph.Ball

/-!
# Harmonic conjugates and holomorphic factors on Riemann surfaces

On a Riemann surface, a harmonic function is locally the real part of a holomorphic function:
in a coordinate chart this is the planar harmonic-conjugate theorem
(`InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq`), transported back to the
surface. Equivalently, every harmonic function has local holomorphic factors of modulus
`exp (-u)`.

Applied to a Green function away from its pole, this gives local holomorphic functions of modulus
`exp (-u)`.

## Main declarations

* `TauCeti.RiemannSurface.HarmonicAt.exists_mdifferentiableOn_re_eq`: a harmonic function is
  locally the real part of a holomorphic function.
* `TauCeti.RiemannSurface.HarmonicAt.exists_mdifferentiableOn_norm_eq_exp_neg`: a harmonic
  function has local holomorphic factors of modulus `exp (-u)`.

## References

* C. Anghel and R. Stan, *Uniformization of Riemann surfaces revisited*, arXiv:2008.12189v2,
  Theorem 10 (bordered-disc embedding).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] {u : X → ℝ}

/-- **Local harmonic conjugates on a Riemann surface.** A function harmonic at `x` is the real
part of a holomorphic function on an open neighbourhood of `x`. -/
theorem HarmonicAt.exists_mdifferentiableOn_re_eq {x : X} (hu : HarmonicAt u x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ F : X → ℂ,
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F V ∧ EqOn (fun y => (F y).re) u V := by
  set c := chartAt ℂ x
  have hcx : x ∈ c.source := mem_chart_source ℂ x
  obtain ⟨r, hr, -, hharm⟩ := hu.exists_ball_harmonicOnNhd
  obtain ⟨F0, hF0, hF0re⟩ := hharm.exists_analyticOnNhd_ball_re_eq
  let V : Set X := c.chartBall x r
  have hVopen : IsOpen V := c.isOpen_chartBall x r
  have hxV : x ∈ V := c.mem_chartBall_self hcx hr
  let F : X → ℂ := F0 ∘ c
  -- Every point of `V` lies in the chart source with coordinate in the ball.
  have hV : ∀ y ∈ V, y ∈ c.source ∧ c y ∈ Metric.ball (c x) r := by
    intro y hy
    simpa only [V, OpenPartialHomeomorph.mem_chartBall] using hy
  have hmem : ∀ y ∈ V, c y ∈ Metric.ball (c x) r := fun y hy => (hV y hy).2
  have hleft : ∀ y ∈ V, c.symm (c y) = y := fun y hy => c.left_inv (hV y hy).1
  have hFmd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F V := by
    intro y hy
    have hy_src : y ∈ c.source := (hV y hy).1
    have hF0md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F0 (c y) :=
      mdifferentiableAt_iff_differentiableAt.2 (hF0 _ (hmem y hy)).differentiableAt
    have hcmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c y :=
      mdifferentiableAt_atlas (chart_mem_atlas ℂ x) hy_src
    exact (hF0md.comp y hcmd).mdifferentiableWithinAt
  have hFre : EqOn (fun y => (F y).re) u V := by
    intro y hy
    have h := hF0re (hmem y hy)
    simp only [Function.comp_apply] at h
    rw [hleft y hy] at h
    simpa only [F, Function.comp_apply] using h
  exact ⟨V, hVopen, hxV, F, hFmd, hFre⟩

/-- **Local holomorphic factors of a harmonic function.** A function harmonic at `x` has, on an
open neighbourhood of `x`, a holomorphic factor of modulus `exp (-u)`. -/
theorem HarmonicAt.exists_mdifferentiableOn_norm_eq_exp_neg {x : X} (hu : HarmonicAt u x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ f : X → ℂ,
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V ∧ EqOn (fun y => ‖f y‖) (fun y => Real.exp (-u y)) V := by
  obtain ⟨V, hVopen, hxV, F, hFmd, hFre⟩ := hu.exists_mdifferentiableOn_re_eq
  refine ⟨V, hVopen, hxV, fun y => Complex.exp (-F y), ?_, ?_⟩
  · intro y hy
    exact Complex.differentiable_exp.comp_mdifferentiableWithinAt (hFmd y hy).neg
  · intro y hy
    have hfy : (F y).re = u y := hFre hy
    simp only [Complex.norm_exp, Complex.neg_re, hfy]

end TauCeti.RiemannSurface

end

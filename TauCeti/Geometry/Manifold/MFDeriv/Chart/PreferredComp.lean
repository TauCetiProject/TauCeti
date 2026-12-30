/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

/-!
# Composites of a map of manifolds with a map into a normed space, in preferred charts

Let `g : M → M'` be a map of manifolds and `f` a map from `M'` to a normed space. Read in the
extended chart `φ` of `M`, the composite `f ∘ g` factors through an extended chart `ψ` of `M'` as
`(f ∘ ψ⁻¹) ∘ (ψ ∘ g ∘ φ⁻¹)`, a composite of maps of normed spaces. This file gives the chain rule
in this form, at any point of the charts and for the manifold derivative at their centres. It also
constructs, at a point where `g` is immersed, a map `f` with the derivative of `f ∘ g` bijective.

## Main results

* `MDifferentiableAt.hasFDerivAt_comp_comp_extChartAt_symm`: the chain rule for `f ∘ g` read in the
  extended chart at `x` and factored through the extended chart at `y`, at any point of the charts.
* `MDifferentiableAt.mfderiv_comp_eq_fderiv_comp_fderiv_extChartAt`: the manifold derivative of
  `f ∘ g` is the composite of the derivatives of the coordinate expressions of `f` and `g`.
* `TauCeti.exists_contMDiffAt_bijective_mfderiv_comp`: at a point where the differential of `f` is
  injective, there is a map `ρ` to the model space of the source with the differential of `ρ ∘ f`
  bijective.
-/

public section

open Set
open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

namespace TauCeti

/-- **A map transverse to an immersed point.** If the differential at `x` of a map `f` into a
manifold with finite-dimensional model is injective, there is a map `ρ` from the target to the model
space of the source, `C^n` at `f x`, such that the differential of `ρ ∘ f` at `x` is bijective: the
preferred chart at `f x` followed by a linear left inverse of the differential. So the level set of
`ρ` through `f x` is transverse to `f` at `x`. -/
theorem exists_contMDiffAt_bijective_mfderiv_comp [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E']
    (n : WithTop ℕ∞) {f : M → M'} {x : M} (hf : MDifferentiableAt I I' f x)
    (hx : Function.Injective (mfderiv I I' f x)) :
    ∃ ρ : M' → E, ContMDiffAt I' 𝓘(𝕜, E) n ρ (f x) ∧
      Function.Bijective (mfderiv I 𝓘(𝕜, E) (ρ ∘ f) x) := by
  let D : E →L[𝕜] E' := mfderiv I I' f x
  obtain ⟨P, hP⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hx)
  refine ⟨P.toContinuousLinearMap ∘ extChartAt I' (f x),
    P.toContinuousLinearMap.contMDiff.contMDiffAt.comp (f x) contMDiffAt_extChartAt, ?_⟩
  -- The chart has the identity as differential at its centre, so the composite has `P ∘ D = id`.
  have hid : HasMFDerivAt I 𝓘(𝕜, E) ((P.toContinuousLinearMap ∘ extChartAt I' (f x)) ∘ f) x
      (ContinuousLinearMap.id 𝕜 E) :=
    ((P.toContinuousLinearMap.hasMFDerivAt.comp (f x)
      (hasMFDerivAt_extChartAt_self (f x))).comp x hf.hasMFDerivAt).congr_mfderiv
        (ContinuousLinearMap.ext fun w ↦ DFunLike.congr_fun hP w)
  rw [hid.mfderiv]
  exact Function.bijective_id

end TauCeti

variable [I.Boundaryless] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The chain rule in preferred charts.** Let `g : M → M'` be differentiable at the point
`(extChartAt I x).symm z` of the source of the extended chart at `x`, whose image under `g` lies in
the source of the extended chart at `y`, and let `f` be a map from `M'` to a normed space whose
coordinate expression in the chart at `y` is differentiable at that image. Then `f ∘ g`, read in the
chart at `x`, has at `z` the composite of the derivatives of the coordinate expressions of `f` and
of `g` as derivative. The points need not be the centres of the charts. -/
theorem MDifferentiableAt.hasFDerivAt_comp_comp_extChartAt_symm [IsManifold I 1 M]
    [IsManifold I' 1 M'] {g : M → M'} {f : M' → F} {x : M} {y : M'} {z : E}
    (hg : MDifferentiableAt I I' g ((extChartAt I x).symm z)) (hz : z ∈ (extChartAt I x).target)
    (hy : g ((extChartAt I x).symm z) ∈ (extChartAt I' y).source)
    (hf : DifferentiableAt 𝕜 (f ∘ (extChartAt I' y).symm)
      (extChartAt I' y (g ((extChartAt I x).symm z)))) :
    HasFDerivAt (f ∘ g ∘ (extChartAt I x).symm)
      (fderiv 𝕜 (f ∘ (extChartAt I' y).symm) (extChartAt I' y (g ((extChartAt I x).symm z))) ∘L
        fderiv 𝕜 (extChartAt I' y ∘ g ∘ (extChartAt I x).symm) z) z := by
  have hψ : MDifferentiableAt I' 𝓘(𝕜, E') (extChartAt I' y) (g ((extChartAt I x).symm z)) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I'])
  have hψg : DifferentiableAt 𝕜 (extChartAt I' y ∘ g ∘ (extChartAt I x).symm) z := by
    have h := (hψ.comp _ hg).differentiableAt_comp_extChartAt_symm_of_mem_source
      ((extChartAt I x).map_target hz)
    rwa [(extChartAt I x).right_inv hz] at h
  have hcont : ContinuousAt (g ∘ (extChartAt I x).symm) z :=
    hg.continuousAt.comp
      ((continuousOn_extChartAt_symm x).continuousAt ((isOpen_extChartAt_target x).mem_nhds hz))
  refine (hf.hasFDerivAt.comp z hψg.hasFDerivAt).congr_of_eventuallyEq ?_
  filter_upwards [hcont.preimage_mem_nhds ((isOpen_extChartAt_source y).mem_nhds hy)] with w hw
  exact congrArg f ((extChartAt I' y).left_inv hw).symm

/-- On boundaryless manifolds, the derivative at `x` of the composite of `g : M → M'` with a map `f`
into a normed space is the composite of the derivatives of the coordinate expressions of `f` and `g`
in the extended charts at `x` and `g x`. -/
theorem MDifferentiableAt.mfderiv_comp_eq_fderiv_comp_fderiv_extChartAt [I'.Boundaryless]
    {g : M → M'} {f : M' → F} {x : M} (hf : MDifferentiableAt I' 𝓘(𝕜, F) f (g x))
    (hg : MDifferentiableAt I I' g x) :
    mfderiv I 𝓘(𝕜, F) (f ∘ g) x =
      fderiv 𝕜 (f ∘ (extChartAt I' (g x)).symm) (extChartAt I' (g x) (g x)) ∘L
        fderiv 𝕜 (extChartAt I' (g x) ∘ g ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  rw [mfderiv_comp x hf hg, hf.mfderiv_eq_fderiv_extChartAt_conj rfl,
    hg.mfderiv_eq_fderiv_extChartAt_conj rfl, extChartAt_model_space_eq_id]
  -- The chart of the normed space `F` is now the identity, and the tangent spaces are by definition
  -- the model spaces.
  rfl

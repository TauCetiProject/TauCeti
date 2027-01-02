/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import TauCeti.Analysis.Calculus.ContDiff.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Canonical

/-!
# Holomorphic pullback of canonical forms

A family of top-degree forms on a complex manifold pulls back along a holomorphic map by
precomposition with its differential in every argument. This module records that the pullback of a
holomorphic family is again holomorphic, as a statement about the total space of the canonical
bundle (`TauCeti.CanonicalBundle.contMDiffAt_pullback`). It is the complex-linear counterpart of
the real-linear rough-form pullback API: the coordinate computation is the same as in
`ContMDiffWithinAt.mpullbackWithin_form` and `TauCeti.RoughForm.inCoordinates_mpullbackWithin`,
applied here to complex top forms without changing the coefficient field.
-/

public section

noncomputable section

open Bundle Module

open scoped Manifold ContDiff

namespace TauCeti.CanonicalBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace E X] [ChartedSpace E Y]
  [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y]

/-- **Holomorphic pullback of a holomorphic family of top forms.** If a family `η` of top-degree
forms on `X` is holomorphic at `f y₀` and `f` is holomorphic at `y₀`, then the family obtained by
precomposing `η (f y)` with the differential of `f` at `y` is holomorphic at `y₀`.

The coordinate computation is the one of the landed real-linear rough-form pullback,
`ContMDiffWithinAt.mpullbackWithin_form` together with
`TauCeti.RoughForm.inCoordinates_mpullbackWithin`; it is applied here to complex top forms,
without changing the coefficient field. -/
theorem contMDiffAt_pullback
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) {f : Y → X} {y₀ : Y}
    (hη : ContMDiffAt 𝓘(ℂ, E) (𝓘(ℂ, E).prod
      𝓘(ℂ, E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)) ∞
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) x (η x)) (f y₀))
    (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f y₀) :
    ContMDiffAt 𝓘(ℂ, E) (𝓘(ℂ, E).prod
      𝓘(ℂ, E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) y
        ((η (f y)).compContinuousLinearMap (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f y))) y₀ := by
  have hcoeff := (contMDiffAt_continuousAlternatingMap_bundle _).mp hη |>.2
  have hc := hcoeff.comp y₀ hf
  have hd := hf.mfderiv_const (m := ∞) (by simp)
  have hcomp := (ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
    (𝕜 := ℂ) (E := E) (F := E) (G := ℂ) (ι := Fin (finrank ℂ E)) ∞
    |>.comp_contMDiffAt hd).clm_apply hc
  apply (contMDiffAt_continuousAlternatingMap_bundle _).mpr
  refine ⟨contMDiffAt_id, hcomp.congr_of_eventuallyEq ?_⟩
  have hmem : f ⁻¹' (trivializationAt E (TangentSpace 𝓘(ℂ, E)) (f y₀)).baseSet ∈ nhds y₀ :=
    hf.continuousAt.preimage_mem_nhds
      ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) (f y₀)).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' (f y₀)))
  filter_upwards [hmem] with y hy
  have h := ContinuousAlternatingMap.inCoordinates_compContinuousLinearMap
    (F₁ := E) (F₂ := E) (F₃ := ℂ)
    (V₁ := TangentSpace 𝓘(ℂ, E)) (V₂ := TangentSpace 𝓘(ℂ, E)) (V₃ := fun _ : X ↦ ℂ)
    (x₀ := y₀) (y₀ := f y₀) (z₀ := f y₀) (z := f y)
    (η (f y)) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f y) hy
  ext v
  simpa only [Function.comp_apply, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
    ContinuousAlternatingMap.inCoordinates, ContinuousLinearMap.inCoordinates,
    Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.compContinuousAlternatingMap_coe,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
    inTangentCoordinates, id_eq] using congrArg (fun a ↦ a v) h

end TauCeti.CanonicalBundle

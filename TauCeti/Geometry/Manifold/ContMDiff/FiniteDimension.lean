/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars

/-!
# Smooth finite-dimensional families of continuous linear maps

A family of continuous linear maps with finite-dimensional domain is smooth exactly when all
its evaluations are smooth. The source may be a manifold with corners. These criteria recover
joint Christoffel regularity from smooth contractions. The general forms allow the maps to be
linear over a larger field `𝕜'` than the manifold's field `𝕜`, for example complex-linear maps
parametrized by a real manifold.

## Formal sources

The finite-dimensional identification follows Mathlib's `contDiffWithinAt_clm_apply`, by
Sébastien Gouëzel and Floris van Doorn; the proof uses the same continuous linear equivalence.
-/

public section

open Module
open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 G H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ∞ω} {f : M → E →L[𝕜] F} {s : Set M} {x : M}

omit [CompleteSpace 𝕜] in
/-- A family of `𝕜'`-linear maps on a finite-dimensional `𝕜'`-space, parametrized by a manifold
over a subfield `𝕜`, is smooth within a set exactly when its applications to every fixed vector
are smooth within that set. -/
theorem contMDiffWithinAt_clm_apply_of_isScalarTower {𝕜' : Type*} [NontriviallyNormedField 𝕜']
    [NormedAlgebra 𝕜 𝕜'] [CompleteSpace 𝕜'] {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace 𝕜' E'] [FiniteDimensional 𝕜' E']
    [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [NormedSpace 𝕜' F'] [IsScalarTower 𝕜 𝕜' F']
    {f : M → E' →L[𝕜'] F'} :
    ContMDiffWithinAt I 𝓘(𝕜, E' →L[𝕜'] F') n f s x ↔
      ∀ v, ContMDiffWithinAt I 𝓘(𝕜, F') n (fun y ↦ f y v) s x := by
  refine ⟨fun h v ↦ ((ContinuousLinearMap.apply 𝕜' F' v).restrictScalars 𝕜).contMDiff
    |>.contMDiffAt.comp_contMDiffWithinAt x h, fun h ↦ ?_⟩
  let d := finrank 𝕜' E'
  have hd : d = finrank 𝕜' (Fin d → 𝕜') := (finrank_fin_fun 𝕜').symm
  let e := ((ContinuousLinearEquiv.ofFinrankEq hd).arrowCongr (1 : F' ≃L[𝕜'] F')).trans
    (ContinuousLinearEquiv.piRing (Fin d))
  have he : ContMDiffWithinAt I 𝓘(𝕜, Fin d → F') n (fun y ↦ e (f y)) s x :=
    contMDiffWithinAt_pi_module_iff.mpr fun i ↦ h _
  exact ((e.symm.restrictScalars' 𝕜).contDiff.contDiffAt.comp_contMDiffWithinAt he).congr
    (fun y _ ↦ by simp) (by simp)

omit [CompleteSpace 𝕜] in
/-- A family of `𝕜'`-linear maps on a finite-dimensional `𝕜'`-space, parametrized by a manifold
over a subfield `𝕜`, is smooth at a point exactly when its applications to every fixed vector
are smooth there. -/
theorem contMDiffAt_clm_apply_of_isScalarTower {𝕜' : Type*} [NontriviallyNormedField 𝕜']
    [NormedAlgebra 𝕜 𝕜'] [CompleteSpace 𝕜'] {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace 𝕜' E'] [FiniteDimensional 𝕜' E']
    [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [NormedSpace 𝕜' F'] [IsScalarTower 𝕜 𝕜' F']
    {f : M → E' →L[𝕜'] F'} :
    ContMDiffAt I 𝓘(𝕜, E' →L[𝕜'] F') n f x ↔
      ∀ v, ContMDiffAt I 𝓘(𝕜, F') n (fun y ↦ f y v) x :=
  contMDiffWithinAt_clm_apply_of_isScalarTower

/-- A family of continuous linear maps on a finite-dimensional space is smooth within a set
exactly when its applications to every fixed vector are smooth within that set. -/
theorem contMDiffWithinAt_clm_apply :
    ContMDiffWithinAt I 𝓘(𝕜, E →L[𝕜] F) n f s x ↔
      ∀ v, ContMDiffWithinAt I 𝓘(𝕜, F) n (fun y ↦ f y v) s x :=
  contMDiffWithinAt_clm_apply_of_isScalarTower

/-- A family of continuous linear maps on a finite-dimensional space is smooth at a manifold
point exactly when its applications to every fixed vector are smooth there. -/
theorem contMDiffAt_clm_apply :
    ContMDiffAt I 𝓘(𝕜, E →L[𝕜] F) n f x ↔
      ∀ v, ContMDiffAt I 𝓘(𝕜, F) n (fun y ↦ f y v) x :=
  contMDiffWithinAt_clm_apply

end TauCeti

end

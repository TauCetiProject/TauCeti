/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Manifold.ContMDiffMap.Basic

/-!
# Schwartz functions as smooth functions

A complex Schwartz function on a real normed space `E` is a smooth function on `E`. This file
bundles the inclusion `𝓢(E, ℂ) → C^∞(E, ℂ)` as a complex-linear map
(`SchwartzMap.toContMDiffMapₗ`), through which operators on the smooth functions on `E`, or on a
manifold modelled on `E`, are applied to Schwartz functions.
-/

public section

open scoped Manifold SchwartzMap ContDiff

namespace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A complex Schwartz function as a smooth function, a complex-linear map. -/
@[expose] noncomputable def toContMDiffMapₗ : 𝓢(E, ℂ) →ₗ[ℂ] C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun u := ContMDiffMap.ofContDiff u (u.smooth ⊤)
  map_add' u v := by
    ext
    simp
  map_smul' a u := by
    ext
    simp

/-- The smooth function of a Schwartz function `u` is `u`. -/
@[simp]
theorem toContMDiffMapₗ_apply (u : 𝓢(E, ℂ)) :
    toContMDiffMapₗ u = ContMDiffMap.ofContDiff u (u.smooth ⊤) :=
  rfl

end SchwartzMap

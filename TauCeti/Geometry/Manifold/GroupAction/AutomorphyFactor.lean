/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.AutomorphicBundles.ClassicalForms.AutomorphyFactor.Basic
public import Mathlib.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# Regularity of changes of frame for automorphy factors

Changing frame preserves the regularity of an automorphy factor on a smooth group action.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.AutomorphicBundles.AutomorphyFactor

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EE : Type*} [NormedAddCommGroup EE] [NormedSpace 𝕜 EE] {HE : Type*} [TopologicalSpace HE]
  {IE : ModelWithCorners 𝕜 EE HE} {E G : Type*} [TopologicalSpace E] [ChartedSpace HE E]
  [Group G] [MulAction G E] {n : ℕ∞ω}

/-- If the factor `J` and the invertible frame `u` are `C^n`, then each component of
`J.changeFrame u` is `C^n`. -/
theorem contMDiff_changeFrame [ContMDiffConstSMul IE n G E]
    {r : ℕ} (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val)
    (u : E → ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hu : ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (u y).val) :
    ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n
      fun y ↦ (J.changeFrame u g y).val := fun g ↦
  (((hu.comp (contMDiff_const_smul g)).clm_comp (hJ g)).clm_comp hu.units_inv_pi).congr
    fun y ↦ by simp [AutomorphyFactor.changeFrame_apply, ContinuousLinearMap.mul_def]

end TauCeti.AutomorphicBundles.AutomorphyFactor

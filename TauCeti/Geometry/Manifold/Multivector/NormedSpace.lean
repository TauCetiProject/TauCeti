/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Multivector.Basic
import TauCeti.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic

/-!
# Multivector fields on a vector space

On a real normed space `V` every tangent space is `V`, so a `k`-vector field on `V` is a function
from `V` to the continuous alternating `k`-forms on the dual of `V`. A smooth such function `P`
defines a smooth multivector field `TauCeti.MultivectorField.ofContDiff P`, whose value at `z` is
`P z` (`TauCeti.MultivectorField.ofContDiff_apply`).
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff

namespace TauCeti.MultivectorField

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- The multivector field on a normed space `V` with value `P z` at `z`, for a smooth function `P`
from `V` to the alternating `k`-forms on the dual of `V`. -/
def ofContDiff (P : V → (V →L[ℝ] ℝ) [⋀^Fin k]→L[ℝ] ℝ) (hP : ContDiff ℝ ∞ P) :
    MultivectorField 𝓘(ℝ, V) V k where
  toFun := P
  contMDiff_toFun z₀ := by
    rw [contMDiffAt_continuousAlternatingMap_bundle]
    refine ⟨contMDiffAt_id, hP.contMDiff.contMDiffAt.congr_of_eventuallyEq (.of_forall fun z ↦ ?_)⟩
    ext α
    -- The canonical trivializations of the tangent bundle of `V` are the identity on each fibre.
    have h (p : V →L[ℝ] ℝ) : (trivializationAt (V →L[ℝ] ℝ)
        (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x →L[ℝ] ℝ) z₀).symmL ℝ z p = p := by
      rw [CotangentBundle.symmL_trivializationAt_apply,
        TangentBundle.continuousLinearMapAt_model_space]
      exact p.comp_id
    simp only [ContinuousAlternatingMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    exact congrArg (P z) (funext fun i ↦ h (α i))

/-- The value of `ofContDiff P` at `z` is `P z`, the tangent space at `z` being `V`. -/
theorem ofContDiff_apply (P : V → (V →L[ℝ] ℝ) [⋀^Fin k]→L[ℝ] ℝ) (hP : ContDiff ℝ ∞ P) (z : V)
    (α : Fin k → V →L[ℝ] ℝ) : ofContDiff P hP z α = P z α :=
  (rfl)

end TauCeti.MultivectorField

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# Exterior differentiation and restriction of scalars

For a form differentiable over the larger field, restricting the scalars of its values commutes
with the exterior derivative, within a set at points of unique differentiation over the smaller
field. This compares the holomorphic exterior derivative in complex charts with the exterior
derivative of the associated real forms with complex values in the holomorphic de Rham complex.

The mathematical motivation is the radial homotopy in HodgeConjecture's
`HodgeConjecture/Mathlib/Analysis/Calculus/DifferentialForm/Poincare.lean`
(<https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Mathlib/Analysis/Calculus/DifferentialForm/Poincare.lean>).
-/

public section

variable {𝕜 𝕜' E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace 𝕜' E]
  [IsScalarTower 𝕜 𝕜' E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F]
  [IsScalarTower 𝕜 𝕜' F] {n : ℕ} {ω : E → E [⋀^Fin n]→L[𝕜'] F} {x : E} {s : Set E}

/-- Exterior differentiation within a set commutes with restricting the scalar field of a
differentiable form, at points of unique differentiation over the smaller field. -/
theorem DifferentiableWithinAt.extDerivWithin_restrictScalars
    (hω : DifferentiableWithinAt 𝕜' ω s x) (hs : UniqueDiffWithinAt 𝕜 s x) :
    extDerivWithin (fun y ↦ (ω y).restrictScalars 𝕜) s x =
      (extDerivWithin ω s x).restrictScalars 𝕜 := by
  let R := (ContinuousAlternatingMap.restrictScalarsLI (𝕜 := 𝕜') (E := E) (F := F)
    (ι := Fin n) 𝕜).toContinuousLinearMap
  have hd := (R.hasFDerivAt.comp_hasFDerivWithinAt x (hω.hasFDerivWithinAt.restrictScalars 𝕜))
    |>.fderivWithin hs
  have hR : R ∘ ω = fun y ↦ (ω y).restrictScalars 𝕜 := by
    funext y
    simp [R]
  rw [← hR, extDerivWithin, extDerivWithin, hd]
  ext v
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, R]

/-- Exterior differentiation commutes with restricting the scalar field of a differentiable form.
A closed holomorphic form, for instance, remains closed as a real form with complex values. -/
theorem DifferentiableAt.extDeriv_restrictScalars (hω : DifferentiableAt 𝕜' ω x) :
    extDeriv (fun y ↦ (ω y).restrictScalars 𝕜) x = (extDeriv ω x).restrictScalars 𝕜 := by
  simpa only [extDerivWithin_univ] using
    hω.differentiableWithinAt.extDerivWithin_restrictScalars
      (𝕜 := 𝕜) (s := Set.univ) uniqueDiffWithinAt_univ

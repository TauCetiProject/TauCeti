/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TensorProduct.FiniteDimension

/-!
# The dual of `E ⊗ F*` for finite-dimensional normed spaces

For finite-dimensional normed spaces `E` and `F` over a complete nontrivially normed field `𝕜`,
the projective tensor product `E* ⊗ F` is the dual of `E ⊗ F*`: the pairing

`⟨φ ⊗ w, v ⊗ ℓ⟩ = φ v * ℓ w`

is a continuous linear equivalence
`ProjectiveTensor 𝕜 (StrongDual 𝕜 E) F ≃L[𝕜] StrongDual 𝕜 (ProjectiveTensor 𝕜 E (StrongDual 𝕜 F))`
(`TauCeti.ProjectiveTensor.dualDistribEquiv`). It is Mathlib's algebraic
`TensorProduct.dualDistribEquiv`, `E* ⊗ F** ≃ (E ⊗ F*)*`, composed with the evaluation
`F ≃ F**`, all of whose duals are continuous duals by finite-dimensionality.

These are the model fibres of the bundles of distributional kernels: a functional on the tests of
`Hom(V, |Λ|) ⊠ W` is read in a frame through `(F →L 𝕜) ⊗ G`, and a distributional section of
`V ⊠ Hom(W, |Λ|)` is tested against sections read through `(F ⊗ (G →L 𝕜)) →L 𝕜`.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.ProjectiveTensor

variable (𝕜 E F : Type*) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **The dual of `E ⊗ F*` is `E* ⊗ F`.** For finite-dimensional normed spaces, `φ ⊗ w` pairs
with `v ⊗ ℓ` to `φ v * ℓ w` (`TauCeti.ProjectiveTensor.dualDistribEquiv_tmul_tmul`). -/
def dualDistribEquiv :
    ProjectiveTensor 𝕜 (StrongDual 𝕜 E) F ≃L[𝕜]
      StrongDual 𝕜 (ProjectiveTensor 𝕜 E (StrongDual 𝕜 F)) :=
  -- The projective tensor seminorms are norms here, so both sides are Hausdorff.
  let := (inferInstance : NormedAddCommGroup (ProjectiveTensor 𝕜 (StrongDual 𝕜 E) F))
  let := (inferInstance : NormedAddCommGroup (ProjectiveTensor 𝕜 E (StrongDual 𝕜 F)))
  (linearEquiv 𝕜 _ _ ≪≫ₗ
    TensorProduct.congr LinearMap.toContinuousLinearMap.symm
      ((Module.evalEquiv 𝕜 F).trans
        (LinearMap.toContinuousLinearMap (𝕜 := 𝕜) (E := F) (F' := 𝕜)).dualMap.symm) ≪≫ₗ
    TensorProduct.dualDistribEquiv 𝕜 E (StrongDual 𝕜 F) ≪≫ₗ
    (linearEquiv 𝕜 E (StrongDual 𝕜 F)).dualMap ≪≫ₗ
    LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

variable {𝕜 E F}

/-- The pairing of `φ ⊗ w` with `v ⊗ ℓ` is `φ v * ℓ w`. -/
@[simp]
theorem dualDistribEquiv_tmul_tmul (φ : StrongDual 𝕜 E) (w : F) (v : E) (ℓ : StrongDual 𝕜 F) :
    dualDistribEquiv 𝕜 E F (mk (φ ⊗ₜ w)) (mk (v ⊗ₜ ℓ)) = φ v * ℓ w := by
  simp [dualDistribEquiv, mul_comm]

end TauCeti.ProjectiveTensor

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# Naturality of the tensor comparison for submodules

For maps preserving submodules, taking their tensor product before or after passage
to the ambient modules gives the same map over the base ring.
-/

public section

namespace Submodule

variable {R K X Y Z W : Type*} [CommSemiring R] [CommSemiring K] [Algebra R K]
  [AddCommMonoid X] [Module K X] [Module R X] [IsScalarTower R K X]
  [AddCommMonoid Y] [Module K Y] [Module R Y] [IsScalarTower R K Y]
  [AddCommMonoid Z] [Module K Z] [Module R Z] [IsScalarTower R K Z]
  [AddCommMonoid W] [Module K W] [Module R W] [IsScalarTower R K W]

/-- The ambient tensor map intertwines the canonical tensor maps of submodules
with the tensor product of the restrictions. -/
theorem map_comp_tensorProductMap {L : Submodule R X} {M : Submodule R Y}
    {L' : Submodule R Z} {M' : Submodule R W} {f : X →ₗ[K] Z} {g : Y →ₗ[K] W}
    (hf : ∀ x ∈ L, f x ∈ L') (hg : ∀ y ∈ M, g y ∈ M') :
    (TensorProduct.map f g).restrictScalars R ∘ₗ L.tensorProductMap M =
      L'.tensorProductMap M' ∘ₗ TensorProduct.map ((f.restrictScalars R).restrict hf)
        ((g.restrictScalars R).restrict hg) := by
  refine TensorProduct.ext' fun x y ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, tensorProductMap_tmul,
    TensorProduct.map_tmul]
  -- The membership proofs are stated for the ambient maps before restricting scalars.
  erw [LinearMap.coe_restrict_apply, LinearMap.coe_restrict_apply]
  simp only [LinearMap.restrictScalars_apply]

end Submodule

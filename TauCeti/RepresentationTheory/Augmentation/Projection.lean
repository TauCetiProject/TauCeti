/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Augmentation.Basic
public import TauCeti.LinearAlgebra.Dual.Line

/-!
# A module splitting of augmentation

Choosing an index splits the augmentation sequence as modules: subtract the coefficient sum
at that index to project onto the sum-zero submodule. This projection is not generally
equivariant, since the chosen index need not be fixed. It gives a split presentation of the
augmentation module that remains exact after arbitrary extension of scalars. Over a commutative
ring it also shows that every linear form on the augmentation module extends to `R[X]`
(`TauCeti.dualRestrict_augmentationSubrepresentation_surjective`).
-/

public noncomputable section

namespace TauCeti

variable (R : Type*) [Ring R] (G X : Type*) [Monoid G] [MulAction G X]

/-- Project onto the sum-zero permutation module by subtracting the coefficient sum at `x₀`.
This is a module map, not in general an equivariant map: the chosen index need not be fixed. -/
def augmentationProjection (x₀ : X) : MonoidAlgebra R X →ₗ[R]
    (augmentationSubrepresentation R G X).toSubmodule :=
  (LinearEquiv.ofEq _ _ (toSubmodule_augmentationSubrepresentation R G X).symm).toLinearMap ∘ₗ
    Module.Dual.projKer (MonoidAlgebra.basis X R).sumCoords
      (b := MonoidAlgebra.single x₀ 1) (by simp)

/-- The projection subtracts the coefficient sum times the basis vector at the chosen index. -/
@[simp]
theorem coe_augmentationProjection (x₀ : X) (v : MonoidAlgebra R X) :
    (augmentationProjection R G X x₀ v : MonoidAlgebra R X) =
      v - (MonoidAlgebra.basis X R).sumCoords v • MonoidAlgebra.single x₀ 1 :=
  Module.Dual.coe_projKer (MonoidAlgebra.basis X R).sumCoords
    (b := MonoidAlgebra.single x₀ 1) (by simp) v

/-- The sum-zero projection is a retraction of the augmentation inclusion. -/
@[simp]
theorem augmentationProjection_coe (x₀ : X)
    (v : (augmentationSubrepresentation R G X).toSubmodule) :
    augmentationProjection R G X x₀ v = v := by
  let e := LinearEquiv.ofEq _ _ (toSubmodule_augmentationSubrepresentation R G X).symm
  exact (congrArg e (Module.Dual.projKer_coe (MonoidAlgebra.basis X R).sumCoords
      (b := MonoidAlgebra.single x₀ 1) (by simp) (e.symm v))).trans (e.apply_symm_apply v)

/-- The kernel of the sum-zero projection consists of the multiples of the chosen basis vector. -/
theorem exact_toSpanSingleton_augmentationProjection (x₀ : X) :
    Function.Exact (LinearMap.toSpanSingleton R _ (MonoidAlgebra.single x₀ 1))
      (augmentationProjection R G X x₀) :=
  fun x ↦ ((LinearEquiv.ofEq _ _
    (toSubmodule_augmentationSubrepresentation R G X).symm).map_eq_zero_iff).trans
      (Module.Dual.exact_toSpanSingleton_projKer (MonoidAlgebra.basis X R).sumCoords
        (b := MonoidAlgebra.single x₀ 1) (by simp) x)

/-- Every sum-zero vector is in the image of the projection. -/
theorem augmentationProjection_surjective (x₀ : X) :
    Function.Surjective (augmentationProjection R G X x₀) :=
  (LinearEquiv.ofEq _ _ (toSubmodule_augmentationSubrepresentation R G X).symm).surjective.comp
    (Module.Dual.projKer_surjective (MonoidAlgebra.basis X R).sumCoords
      (b := MonoidAlgebra.single x₀ 1) (by simp))

variable {G X} in
/-- Every linear form on the augmentation subrepresentation extends to `R[X]`, over any
commutative ring: compose it with the sum-zero projection at any index. -/
theorem dualRestrict_augmentationSubrepresentation_surjective (R : Type*) [CommRing R] :
    Function.Surjective (augmentationSubrepresentation R G X).toSubmodule.dualRestrict := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have : Subsingleton (MonoidAlgebra R X) :=
      ⟨fun v w => MonoidAlgebra.coeff_inj.mp (Finsupp.ext fun x => hX.elim x)⟩
    exact fun ψ ↦ ⟨0, LinearMap.ext fun v ↦ by rw [Subsingleton.elim v 0, map_zero, map_zero]⟩
  exact fun ψ ↦ ⟨ψ ∘ₗ augmentationProjection R G X x₀, LinearMap.ext fun v ↦ by
    rw [Submodule.dualRestrict_apply, LinearMap.comp_apply, augmentationProjection_coe]⟩

end TauCeti

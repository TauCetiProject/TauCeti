/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Augmentation.Basic
public import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# A module splitting of augmentation

Choosing a vector of coefficient sum one splits the augmentation sequence as modules.
The kernel of the projection is the span of the chosen vector.

For a basis vector, subtract the coefficient sum
at that index to project onto the sum-zero submodule. This projection is not generally
equivariant, since the chosen index need not be fixed. It gives a split presentation of the
augmentation module that remains exact after arbitrary extension of scalars. Over a commutative
ring it also shows that every linear form on the augmentation module extends to `R[X]`
(`TauCeti.dualRestrict_augmentationSubrepresentation_surjective`).
-/

public noncomputable section

namespace TauCeti

variable (R : Type*) [Ring R] (G X : Type*) [Monoid G] [MulAction G X]

/-- Project to the sum-zero module along a vector whose coefficient sum is one. -/
def augmentationProjectionAlong (z : MonoidAlgebra R X)
    (hz : (MonoidAlgebra.basis X R).sumCoords z = 1) :
    MonoidAlgebra R X →ₗ[R] (augmentationSubrepresentation R G X).toSubmodule :=
  (LinearMap.id - ((MonoidAlgebra.basis X R).sumCoords).smulRight z).codRestrict _ fun v => by
    simp only [toSubmodule_augmentationSubrepresentation, LinearMap.mem_ker]
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      map_sub, map_smul]
    simp [hz]

/-- The projection subtracts the coefficient sum times the chosen vector. -/
@[simp]
theorem coe_augmentationProjectionAlong (z : MonoidAlgebra R X)
    (hz : (MonoidAlgebra.basis X R).sumCoords z = 1) (v : MonoidAlgebra R X) :
    (augmentationProjectionAlong R G X z hz v : MonoidAlgebra R X) =
      v - (MonoidAlgebra.basis X R).sumCoords v • z :=
  (rfl)

/-- The projection along a vector of coefficient sum one retracts the inclusion. -/
@[simp]
theorem augmentationProjectionAlong_coe (z : MonoidAlgebra R X)
    (hz : (MonoidAlgebra.basis X R).sumCoords z = 1)
    (v : (augmentationSubrepresentation R G X).toSubmodule) :
    augmentationProjectionAlong R G X z hz v = v := by
  apply Subtype.ext
  simp [mem_augmentationSubrepresentation_iff.mp v.property]

/-- The kernel of the projection along `z` consists of the multiples of `z`. -/
theorem exact_toSpanSingleton_augmentationProjectionAlong (z : MonoidAlgebra R X)
    (hz : (MonoidAlgebra.basis X R).sumCoords z = 1) :
    Function.Exact (LinearMap.toSpanSingleton R _ z)
      (augmentationProjectionAlong R G X z hz) := by
  rw [LinearMap.exact_iff, augmentationProjectionAlong, LinearMap.ker_codRestrict,
    Module.Dual.ker_id_sub_smulRight _ hz, LinearMap.range_toSpanSingleton]

/-- Every sum-zero vector is in the image of the projection along `z`. -/
theorem augmentationProjectionAlong_surjective (z : MonoidAlgebra R X)
    (hz : (MonoidAlgebra.basis X R).sumCoords z = 1) :
    Function.Surjective (augmentationProjectionAlong R G X z hz) :=
  fun v => ⟨v.val, augmentationProjectionAlong_coe R G X z hz v⟩

/-- Project onto the sum-zero permutation module by subtracting the coefficient sum at `x₀`.
This is a module map, not in general an equivariant map: the chosen index need not be fixed. -/
def augmentationProjection (x₀ : X) : MonoidAlgebra R X →ₗ[R]
    (augmentationSubrepresentation R G X).toSubmodule :=
  augmentationProjectionAlong R G X (MonoidAlgebra.single x₀ 1) (by simp)

/-- The projection subtracts the coefficient sum times the basis vector at the chosen index. -/
@[simp]
theorem coe_augmentationProjection (x₀ : X) (v : MonoidAlgebra R X) :
    (augmentationProjection R G X x₀ v : MonoidAlgebra R X) =
      v - (MonoidAlgebra.basis X R).sumCoords v • MonoidAlgebra.single x₀ 1 :=
  (rfl)

/-- The sum-zero projection is a retraction of the augmentation inclusion. -/
@[simp]
theorem augmentationProjection_coe (x₀ : X)
    (v : (augmentationSubrepresentation R G X).toSubmodule) :
    augmentationProjection R G X x₀ v = v :=
  augmentationProjectionAlong_coe R G X (MonoidAlgebra.single x₀ 1) (by simp) v

/-- The kernel of the sum-zero projection consists of the multiples of the chosen basis vector. -/
theorem exact_toSpanSingleton_augmentationProjection (x₀ : X) :
    Function.Exact (LinearMap.toSpanSingleton R _ (MonoidAlgebra.single x₀ 1))
      (augmentationProjection R G X x₀) :=
  exact_toSpanSingleton_augmentationProjectionAlong R G X (MonoidAlgebra.single x₀ 1)
    (by simp)

/-- Every sum-zero vector is in the image of the projection. -/
theorem augmentationProjection_surjective (x₀ : X) :
    Function.Surjective (augmentationProjection R G X x₀) :=
  augmentationProjectionAlong_surjective R G X (MonoidAlgebra.single x₀ 1) (by simp)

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

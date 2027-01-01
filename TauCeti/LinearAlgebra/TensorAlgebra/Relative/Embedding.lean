/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.Relative.Basic
import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Embedding

/-!
# Embeddings and augmentation of a relative tensor algebra

The base and the generating bimodule embed even after imposing quadratic
relations. Applying this result with the zero relation submodule gives
injectivity in the relative tensor algebra itself.

The augmentation kills the generators and splits the base map. When the
generating bimodule is zero these maps are inverse algebra isomorphisms.
-/

public noncomputable section

namespace TauCeti.RelativeTensorAlgebra

variable (k S V : Type*) [CommRing k] [Ring S] [Algebra k S]
  [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]

/-- The base embeds in tensor length zero. -/
theorem base_injective : Function.Injective (base k S V) := by
  intro s t h
  let R : RelativeQuadraticAlgebra.Relations k S V := ⊥
  apply RelativeQuadraticAlgebra.base_injective R
  simpa only [RelativeQuadraticAlgebra.mk_base] using congrArg (RelativeQuadraticAlgebra.mk R) h

/-- The generating bimodule embeds in tensor length one. -/
theorem ι_injective : Function.Injective (ι k S V) := by
  intro x y h
  let R : RelativeQuadraticAlgebra.Relations k S V := ⊥
  apply RelativeQuadraticAlgebra.ι_injective R
  simpa only [RelativeQuadraticAlgebra.mk_ι] using congrArg (RelativeQuadraticAlgebra.mk R) h

/-- The augmentation fixes the base and sends every generator to zero. -/
def augmentation : RelativeTensorAlgebra k S V →ₐ[k] S :=
  lift (AlgHom.id k S) (0 : V →ₗ[k] S) (by simp) (by simp)

@[simp]
theorem augmentation_base (s : S) : augmentation k S V (base k S V s) = s := by
  simp [augmentation]

@[simp]
theorem augmentation_ι (x : V) : augmentation k S V (ι k S V x) = 0 := by
  simp [augmentation]

variable [Subsingleton V]

/-- With zero generating bimodule, augmentation identifies the relative tensor algebra
with its base. -/
def equivOfSubsingleton : RelativeTensorAlgebra k S V ≃ₐ[k] S := by
  refine AlgEquiv.ofAlgHom (augmentation k S V) (base k S V) ?_ ?_
  · exact AlgHom.ext (augmentation_base k S V)
  apply hom_ext
  · apply AlgHom.ext
    intro s
    simp
  · apply LinearMap.ext
    intro x
    rw [Subsingleton.elim x 0]
    simp

@[simp]
theorem equivOfSubsingleton_apply (x : RelativeTensorAlgebra k S V) :
    equivOfSubsingleton k S V x = augmentation k S V x := (rfl)

@[simp]
theorem equivOfSubsingleton_symm_apply (s : S) :
    (equivOfSubsingleton k S V).symm s = base k S V s := (rfl)

@[simp]
theorem base_augmentation (x : RelativeTensorAlgebra k S V) :
    base k S V (augmentation k S V x) = x := by
  simpa only [equivOfSubsingleton_apply, equivOfSubsingleton_symm_apply] using
    (equivOfSubsingleton k S V).symm_apply_apply x

end TauCeti.RelativeTensorAlgebra

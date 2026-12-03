/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic

/-!
# Marked étale deformations

An `EtaleDeformation` records an étale algebra together with an equivalence from its
base change to the quotient ring to the prescribed special fibre. The special fibre
is étale by `Algebra.Etale.baseChange` and `Algebra.Etale.of_equiv`.

`AlgEquiv.reduceMap` uses `Algebra.TensorProduct.lTensor` and `AlgEquiv.arrowCongr`
to reduce algebra maps using the specified markings.
-/

public section

open scoped TensorProduct

variable {B : Type*} [CommRing B]

namespace TauCeti

/-- A marked étale deformation of a `B ⧸ I`-algebra `D` is an étale `B`-algebra
with a specified `B ⧸ I`-algebra equivalence from its base change to `D`.
See [Stacks Project, Tag 04D1](https://stacks.math.columbia.edu/tag/04D1). -/
structure EtaleDeformation (I : Ideal B) (D : Type*) [CommRing D] [Algebra (B ⧸ I) D] where
  /-- The carrier of the étale lift. -/
  carrier : Type*
  [instCommRing : CommRing carrier]
  [instAlgebra : Algebra B carrier]
  [instEtale : Algebra.Etale B carrier]
  /-- The marking identifies the base change of the lift with the prescribed fibre `D`. -/
  marking : (B ⧸ I) ⊗[B] carrier ≃ₐ[B ⧸ I] D

namespace EtaleDeformation

attribute [instance] instCommRing instAlgebra instEtale

variable {I : Ideal B}

/-- The marked special fibre `D` of an étale deformation is étale over `B ⧸ I`. -/
theorem fibre_etale {D : Type*} [CommRing D] [Algebra (B ⧸ I) D]
    (X : EtaleDeformation I D) : Algebra.Etale (B ⧸ I) D :=
  Algebra.Etale.of_equiv X.marking

end EtaleDeformation

namespace AlgEquiv

section ReduceMap

variable {I : Ideal B} {E₁ E₂ : Type*} [Semiring E₁] [Semiring E₂] [Algebra B E₁] [Algebra B E₂]
  {D₁ D₂ : Type*} [Semiring D₁] [Semiring D₂] [Algebra (B ⧸ I) D₁] [Algebra (B ⧸ I) D₂]

/-- Reduce a `B`-algebra map `f` by base change to `B ⧸ I`, then conjugate by
the source and target markings `e₁` and `e₂`. No étaleness is needed for this operation. -/
def reduceMap (e₁ : (B ⧸ I) ⊗[B] E₁ ≃ₐ[B ⧸ I] D₁)
    (e₂ : (B ⧸ I) ⊗[B] E₂ ≃ₐ[B ⧸ I] D₂) (f : E₁ →ₐ[B] E₂) : D₁ →ₐ[B ⧸ I] D₂ :=
  e₁.arrowCongr e₂ (Algebra.TensorProduct.lTensor (B ⧸ I) f)

/-- On an element `x`, use the inverse source marking, the base-changed map `f`,
and then the target marking. -/
@[simp]
theorem reduceMap_apply (e₁ : (B ⧸ I) ⊗[B] E₁ ≃ₐ[B ⧸ I] D₁)
    (e₂ : (B ⧸ I) ⊗[B] E₂ ≃ₐ[B ⧸ I] D₂) (f : E₁ →ₐ[B] E₂) (x : D₁) :
    reduceMap e₁ e₂ f x =
      e₂ (Algebra.TensorProduct.lTensor (S := B ⧸ I) (B ⧸ I) f (e₁.symm x)) := by
  rw [reduceMap]
  exact DFunLike.congr_fun (AlgEquiv.arrowCongr_apply _ _ _) x

/-- With the same marking on both sides, the identity map reduces to the identity. -/
@[simp]
theorem reduceMap_id (e : (B ⧸ I) ⊗[B] E₁ ≃ₐ[B ⧸ I] D₁) :
    reduceMap e e (AlgHom.id B E₁) = AlgHom.id (B ⧸ I) D₁ := by
  ext x
  simp only [reduceMap_apply, Algebra.TensorProduct.map_id, AlgHom.id_apply,
    AlgEquiv.apply_symm_apply]

/-- Reduction commutes with composition when the intermediate marking agrees. -/
theorem reduceMap_comp {E₃ D₃ : Type*} [Semiring E₃] [Algebra B E₃]
    [Semiring D₃] [Algebra (B ⧸ I) D₃]
    (e₁ : (B ⧸ I) ⊗[B] E₁ ≃ₐ[B ⧸ I] D₁)
    (e₂ : (B ⧸ I) ⊗[B] E₂ ≃ₐ[B ⧸ I] D₂)
    (e₃ : (B ⧸ I) ⊗[B] E₃ ≃ₐ[B ⧸ I] D₃) (f : E₁ →ₐ[B] E₂) (g : E₂ →ₐ[B] E₃) :
    reduceMap e₁ e₃ (g.comp f) = (reduceMap e₂ e₃ g).comp (reduceMap e₁ e₂ f) := by
  have h : Algebra.TensorProduct.lTensor (S := B ⧸ I) (B ⧸ I) (g.comp f) =
      (Algebra.TensorProduct.lTensor (S := B ⧸ I) (B ⧸ I) g).comp
        (Algebra.TensorProduct.lTensor (S := B ⧸ I) (B ⧸ I) f) :=
    Algebra.TensorProduct.map_id_comp (S := B ⧸ I) (A := B ⧸ I) g f
  ext x
  simp only [reduceMap_apply, h, AlgHom.comp_apply, AlgEquiv.symm_apply_apply]

end ReduceMap

end AlgEquiv

end TauCeti

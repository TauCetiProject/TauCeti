/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.BalancedTensor
public import TauCeti.LowDimTopology.Bordered.TypeA.Basic
public import TauCeti.LowDimTopology.Bordered.TypeA.Homology

/-!
# The type `A` box tensor product of a differential module

Let `(A, d)` be a differential algebra with idempotents `ι s`, let `P` be a differential right
module over `A` and `N` a type `D` structure. Viewed as an `A∞` module, `P` is a type `A` module.
This file identifies its box tensor product with `N` with the ordinary tensor product over `A` of
`P` with the differential left module `A ⊠ N` induced by `N`
(`TauCeti.TypeDStructure.inducedModule`):

`P ⊠ N ≅ P ⊗_A (A ⊠ N)`,

as complexes. It is the identification of `TauCeti.LowDimTopology.Bordered.BalancedTensor`, read on
the type `A` box tensor product `TauCeti.TypeDStructure.typeABoxTensor`.

## Main definitions

* `TauCeti.TypeDStructure.typeABoxTensorEquivBalancedTensor`: `P ⊠ N ≃ P ⊗_A (A ⊠ N)` for a
  differential module `P` viewed as a type `A` module.

## Main results

* `TauCeti.TypeDStructure.typeABoxTensorEquivBalancedTensor_comp_typeABoxTensorDifferential`: the
  identification is an isomorphism of complexes.
* `TauCeti.TypeDStructure.lTensor_inducedHom_typeABoxTensorEquivBalancedTensor`: the
  identification is natural in the type `D` structure.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (the box tensor product as a model of the derived tensor product).
-/

public section

open MulOpposite

namespace TauCeti

namespace TypeDStructure

variable {R A : Type*} [CommRing R] [CharP R 2] [Ring A] [Algebra R A] {d : A →ₗ[R] A}
  {S : Type*} {ι : S → A} {X : Type*} [Fintype X] {N : TypeDStructure d ι X}
variable {P : Type*} [AddCommGroup P] [Module R P] [Module Aᵐᵒᵖ P] [SMulCommClass R Aᵐᵒᵖ P]
  [IsScalarTower R Aᵐᵒᵖ P] {dP : P →ₗ[R] P} (hP : IsUngradedDGRightModule d dP)

variable (N) in
/-- For a differential module `P`, viewed as a type `A` module, the box tensor product `P ⊠ N` is
the tensor product over `A` of `P` with the induced module `A ⊠ N`, when the `ι s` are idempotents.
This is `TauCeti.TypeDStructure.balancedTensorEquiv`, read on the type `A` box tensor product. -/
noncomputable def typeABoxTensorEquivBalancedTensor (hidem : ∀ s, IsIdempotentElem (ι s)) :
    N.typeABoxTensor hP.toUngradedAInfinityRightModule ≃ₗ[R]
      BalancedTensorProduct R A P N.inducedModule :=
  LinearEquiv.ofEq _ _ (typeABoxTensor_toUngradedAInfinityRightModule hP N) ≪≫ₗ
    (balancedTensorEquiv N P hidem).symm

/-- The identification sends a row vector `φ` to `∑ x, φ x ⊗ (1 ⊗ x)`. -/
theorem typeABoxTensorEquivBalancedTensor_apply [DecidableEq X]
    (hidem : ∀ s, IsIdempotentElem (ι s))
    (φ : N.typeABoxTensor hP.toUngradedAInfinityRightModule) :
    N.typeABoxTensorEquivBalancedTensor hP hidem φ =
      ∑ x, BalancedTensorProduct.tmul R A ((φ : X → P) x) (N.generator hidem x) := by
  rw [typeABoxTensorEquivBalancedTensor, LinearEquiv.trans_apply, balancedTensorEquiv_symm_apply,
    LinearEquiv.coe_ofEq_apply]

/-- The inverse of the identification on pure tensors, `p ⊗ ψ ↦ (x ↦ p * ψ x)`. -/
@[simp]
theorem coe_typeABoxTensorEquivBalancedTensor_symm_tmul (hidem : ∀ s, IsIdempotentElem (ι s))
    (p : P) (ψ : N.inducedModule) :
    ((N.typeABoxTensorEquivBalancedTensor hP hidem).symm (BalancedTensorProduct.tmul R A p ψ) :
        X → P) = fun x => op ((ψ : X → A) x) • p := by
  rw [typeABoxTensorEquivBalancedTensor, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply, coe_balancedTensorEquiv_tmul]

/-- The inverse of the identification is `TauCeti.TypeDStructure.balancedTensorEquiv` on
underlying row vectors. -/
theorem coe_typeABoxTensorEquivBalancedTensor_symm (hidem : ∀ s, IsIdempotentElem (ι s))
    (z : BalancedTensorProduct R A P N.inducedModule) :
    ((N.typeABoxTensorEquivBalancedTensor hP hidem).symm z : X → P) =
      balancedTensorEquiv N P hidem z := by
  rw [typeABoxTensorEquivBalancedTensor, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]

/-- The identification of `P ⊠ N` with `P ⊗_A (A ⊠ N)` is an isomorphism of complexes. -/
theorem typeABoxTensorEquivBalancedTensor_comp_typeABoxTensorDifferential [DecidableEq X]
    (hd : IsUngradedDGAlgebra d) (hidem : ∀ s, IsIdempotentElem (ι s)) (hι : ∀ s, d (ι s) = 0) :
    (N.typeABoxTensorEquivBalancedTensor hP hidem).toLinearMap ∘ₗ
        N.typeABoxTensorDifferential (hP.isStrictlyUnital_toUngradedAInfinityRightModule ι) hι =
      BalancedTensorProduct.ungradedDifferential hP.map_smul (inducedDifferential_smul hd hι) ∘ₗ
        (N.typeABoxTensorEquivBalancedTensor hP hidem).toLinearMap := by
  refine LinearMap.ext fun φ => (balancedTensorEquiv N P hidem).injective ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [balancedTensorEquiv_ungradedDifferential hd hidem hι hP]
  simp only [typeABoxTensorEquivBalancedTensor, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  refine Subtype.ext ?_
  rw [LinearEquiv.coe_ofEq_apply, coe_typeABoxTensorDifferential_apply,
    typeABoxDifferential_toUngradedAInfinityRightModule, coe_boxTensorDifferential_apply,
    LinearEquiv.coe_ofEq_apply]

/-- The identification of `P ⊠ N` with `P ⊗_A (A ⊠ N)` is natural in the type `D` structure: a
morphism `F` acts by `T_F` on the former and by `1 ⊗ F` on the latter. -/
theorem lTensor_inducedHom_typeABoxTensorEquivBalancedTensor [DecidableEq X] {X' : Type*}
    [Fintype X'] [DecidableEq X'] {N' : TypeDStructure d ι X'} {F : Matrix X X' A}
    (hidem : ∀ s, IsIdempotentElem (ι s)) (hι : ∀ s, d (ι s) = 0) (hF : F ∈ morphisms N N')
    (φ : N.typeABoxTensor hP.toUngradedAInfinityRightModule) :
    BalancedTensorProduct.lTensor R P (inducedHom N N' ⟨F, hF⟩)
        (N.typeABoxTensorEquivBalancedTensor hP hidem φ) =
      N'.typeABoxTensorEquivBalancedTensor hP hidem
        (typeABoxTensorMap N N' _ (hP.isStrictlyUnital_toUngradedAInfinityRightModule ι) hι
          (mul_idMorphism hF) φ) := by
  refine (balancedTensorEquiv N' P hidem).injective (Subtype.ext ?_)
  rw [coe_balancedTensorEquiv_map_inducedHom]
  simp only [typeABoxTensorEquivBalancedTensor, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.coe_ofEq_apply]
  rw [coe_typeABoxTensorMap_apply, typeABoxMap_toUngradedAInfinityRightModule]

end TypeDStructure

end TauCeti

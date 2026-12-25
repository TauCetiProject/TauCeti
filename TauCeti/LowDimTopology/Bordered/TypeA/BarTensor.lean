/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Ungraded.BarResolution.Normalized
public import TauCeti.LowDimTopology.Bordered.BalancedTensor
public import TauCeti.LowDimTopology.Bordered.TypeA.Invariance

/-!
# The box tensor product and the bar tensor product

Let `(A, d)` be a differential algebra with idempotent cycles `ι s`, over a ring of characteristic
two. For a strictly unital type `A` module `M` over `A` and a bounded type `D` structure `N`, this
file compares the box tensor product `M ⊠ N` with the bar model of the derived tensor product of
`M` with the differential left module `A ⊠ N` induced by `N`
(`TauCeti.TypeDStructure.inducedModule`):

`H(M ⊠ N) ≅ H(B M ⊗_A (A ⊠ N))`,

where `B M` is the normalized bar resolution of `M`
(`TauCeti.UngradedAInfinityRightModule.normalizedBarResolution`), a differential right module, and
the right-hand side carries the differential `D ⊗ 1 + 1 ⊗ ∂`
(`TauCeti.TypeDStructure.barTensorDifferential`).

The proof has two steps. The module `M` is homotopy equivalent to `B M` by strictly unital
morphisms and homotopies, so `M ⊠ N` and `B M ⊠ N` have isomorphic homologies
(`TauCeti.TypeDStructure.typeABoxTensorHomologyEquivOfHomOfIsBounded`). For a differential module
`P`, such as `B M`, the box tensor product `P ⊠ N` is isomorphic as a complex to the tensor product
`P ⊗_A (A ⊠ N)` (`TauCeti.TypeDStructure.typeABoxTensorEquivBalancedTensor`). The isomorphism is
induced by an explicit chain map, `φ ↦ ∑ₓ (T_s φ) x ⊗ (1 ⊗ x)` for the section `s : M → B M`.

Besides the strict unitality of `M` for the idempotents, the comparison uses that `1` is a strict
unit of `M` and that `m₂(m, 1) = m`. The former holds when `1` lies in the linear span of the
idempotents (`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.of_forall_mem_span`), for
example when finitely many idempotents have sum `1`.

## Main definitions

* `TauCeti.TypeDStructure.typeABoxTensorEquivBalancedTensor`: `P ⊠ N ≃ P ⊗_A (A ⊠ N)` for a
  differential module `P` viewed as a type `A` module.
* `TauCeti.TypeDStructure.barTensorDifferential`: the differential of `B M ⊗_A (A ⊠ N)`.
* `TauCeti.TypeDStructure.typeABoxTensorToBarTensor`: the comparison map
  `M ⊠ N → B M ⊗_A (A ⊠ N)`.
* `TauCeti.TypeDStructure.typeABoxTensorHomologyEquivBarTensor`: the isomorphism of homologies.

## Main results

* `TauCeti.TypeDStructure.typeABoxTensorToBarTensor_comp_typeABoxTensorDifferential`: the
  comparison map is a chain map.
* `TauCeti.TypeDStructure.coe_typeABoxTensorHomologyEquivBarTensor`: the isomorphism of homologies
  is induced by the comparison map.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (the box tensor product as a model of the derived tensor product).
-/

public section

open MulOpposite

namespace TauCeti

namespace TypeDStructure

variable {R A M : Type*} [CommRing R] [CharP R 2] [Ring A] [Algebra R A] [AddCommGroup M]
  [Module R M] {d : A →ₗ[R] A} {S : Type*} {ι : S → A} {X : Type*} [Fintype X]
  {N : TypeDStructure d ι X}

/-! ### Differential modules -/

section DG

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

end DG

/-! ### The comparison -/

variable {Mm : UngradedAInfinityRightModule d M} (hd : IsUngradedDGAlgebra d)
  (hidem : ∀ s, IsIdempotentElem (ι s)) (hι : ∀ s, d (ι s) = 0)

variable (N Mm) in
/-- The differential `D ⊗ 1 + 1 ⊗ ∂` of the **bar tensor product** `B M ⊗_A (A ⊠ N)` of the
normalized bar resolution of `M` with the module induced by `N`. -/
noncomputable def barTensorDifferential :
    Module.End R (BalancedTensorProduct R A (Mm.NormalizedBarCarrier ι) N.inducedModule) :=
  BalancedTensorProduct.ungradedDifferential
    (Mm.isUngradedDGRightModule_normalizedBarDifferential ι hd).map_smul
    (inducedDifferential_smul hd hι)

/-- The differential of the bar tensor product on pure tensors. -/
@[simp]
theorem barTensorDifferential_tmul (x : Mm.NormalizedBarCarrier ι) (ψ : N.inducedModule) :
    N.barTensorDifferential Mm hd hι (BalancedTensorProduct.tmul R A x ψ) =
      BalancedTensorProduct.tmul R A (Mm.normalizedBarDifferential ι hd x) ψ +
        BalancedTensorProduct.tmul R A x (N.inducedDifferential hd hι ψ) :=
  BalancedTensorProduct.ungradedDifferential_tmul _ _ x ψ

/-- The differential of the bar tensor product squares to zero. -/
theorem barTensorDifferential_comp_self :
    N.barTensorDifferential Mm hd hι ∘ₗ N.barTensorDifferential Mm hd hι = 0 :=
  BalancedTensorProduct.ungradedDifferential_comp_self _ _
    (Mm.isUngradedDGRightModule_normalizedBarDifferential ι hd).map_map
    (inducedDifferential_inducedDifferential hd hι)

variable [DecidableEq X] (hMm : Mm.IsStrictlyUnital ι) (hN : N.IsBounded)

variable (N) in
/-- The **comparison map** `M ⊠ N → B M ⊗_A (A ⊠ N)`: the map of box tensor products induced by the
section `M → B M`, followed by the identification of `B M ⊠ N` with `B M ⊗_A (A ⊠ N)`. -/
noncomputable def typeABoxTensorToBarTensor :
    N.typeABoxTensor Mm →ₗ[R]
      BalancedTensorProduct R A (Mm.NormalizedBarCarrier ι) N.inducedModule :=
  (N.typeABoxTensorEquivBalancedTensor
      (Mm.isUngradedDGRightModule_normalizedBarDifferential ι hd) hidem).toLinearMap ∘ₗ
    N.typeABoxTensorMapOfHom hMm (Mm.isStrictlyUnital_normalizedBarResolution hd ι) hι
      (Mm.isStrictlyUnital_normalizedBarSection hd)

/-- The comparison map sends `φ` to `∑ x, (T_s φ) x ⊗ (1 ⊗ x)`, for the section `s`. -/
theorem typeABoxTensorToBarTensor_apply (φ : N.typeABoxTensor Mm) :
    N.typeABoxTensorToBarTensor hd hidem hι hMm φ =
      ∑ x, BalancedTensorProduct.tmul R A
        (N.typeABoxMapOfHom (Mm.normalizedBarSection ι hd) φ x) (N.generator hidem x) := by
  rw [typeABoxTensorToBarTensor, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    typeABoxTensorEquivBalancedTensor_apply, coe_typeABoxTensorMapOfHom_apply]

include hN in
/-- The comparison map is a chain map when `N` is bounded. -/
theorem typeABoxTensorToBarTensor_comp_typeABoxTensorDifferential :
    N.typeABoxTensorToBarTensor hd hidem hι hMm ∘ₗ N.typeABoxTensorDifferential hMm hι =
      N.barTensorDifferential Mm hd hι ∘ₗ N.typeABoxTensorToBarTensor hd hidem hι hMm := by
  rw [typeABoxTensorToBarTensor, LinearMap.comp_assoc,
    typeABoxTensorMapOfHom_comp_typeABoxTensorDifferential_of_isBounded hMm
      (Mm.isStrictlyUnital_normalizedBarResolution hd ι) hι hN, ← LinearMap.comp_assoc]
  exact congrArg (· ∘ₗ _) (typeABoxTensorEquivBalancedTensor_comp_typeABoxTensorDifferential
    (Mm.isUngradedDGRightModule_normalizedBarDifferential ι hd) hd hidem hι)

variable (N) in
/-- **The box tensor product computes the bar tensor product.** Let `M` be a strictly unital type
`A` module and `N` a bounded type `D` structure, over a ring of characteristic two, with idempotent
cycles `ι s`, and suppose that `1` is also a strict unit of `M`, with `m₂(m, 1) = m`. Then the
homology of `M ⊠ N` is that of the tensor product over `A` of the normalized bar resolution of `M`
with the induced module `A ⊠ N`. When `1` lies in the span of the `ι s`, it is a strict unit by
`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.of_forall_mem_span`. -/
noncomputable def typeABoxTensorHomologyEquivBarTensor
    (hu : Mm.IsStrictlyUnital fun _ : Unit => (1 : A)) (hone : ∀ m, Mm.act 1 (fun _ => 1) m = m) :
    (N.typeABoxTensorDifferential hMm hι).homology
        (typeABoxTensorDifferential_comp_self_eq_zero_of_isBounded hMm hι hN) ≃ₗ[R]
      (N.barTensorDifferential Mm hd hι).homology (barTensorDifferential_comp_self hd hι) :=
  N.typeABoxTensorHomologyEquivOfHomOfIsBounded hMm
      (Mm.isStrictlyUnital_normalizedBarResolution hd ι) hι hN
      (Mm.isStrictlyUnital_normalizedBarSection hd)
      (UngradedAInfinityRightModule.isStrictlyUnital_normalizedBarAugmentation hd hMm)
      (H := .ofEq (UngradedAInfinityRightModule.normalizedBarAugmentation_comp_normalizedBarSection
        hd hMm hu hone))
      (UngradedAInfinityRightModuleHom.Homotopy.isStrictlyUnital_iff.mpr fun _ _ _ _ _ => by
        simp)
      (H' := UngradedAInfinityRightModule.normalizedBarHomotopy hd hMm)
      (UngradedAInfinityRightModule.isStrictlyUnital_normalizedBarHomotopy hd hMm) ≪≫ₗ
    (N.typeABoxTensorEquivBalancedTensor
      (Mm.isUngradedDGRightModule_normalizedBarDifferential ι hd) hidem).homologyEquiv _ _
      (typeABoxTensorEquivBalancedTensor_comp_typeABoxTensorDifferential _ hd hidem hι)

/-- The isomorphism of homologies is the map induced by the comparison map
`TauCeti.TypeDStructure.typeABoxTensorToBarTensor`. -/
theorem coe_typeABoxTensorHomologyEquivBarTensor
    (hu : Mm.IsStrictlyUnital fun _ : Unit => (1 : A)) (hone : ∀ m, Mm.act 1 (fun _ => 1) m = m) :
    ⇑(N.typeABoxTensorHomologyEquivBarTensor hd hidem hι hMm hN hu hone) =
      LinearMap.homologyMap (N.typeABoxTensorToBarTensor hd hidem hι hMm) _ _
        (typeABoxTensorToBarTensor_comp_typeABoxTensorDifferential hd hidem hι hMm hN) := by
  funext c
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [typeABoxTensorHomologyEquivBarTensor, LinearEquiv.trans_apply,
    coe_typeABoxTensorHomologyEquivOfHomOfIsBounded, LinearMap.homologyMap_mk,
    LinearMap.homologyMap_mk]
  exact LinearEquiv.homologyEquiv_mk _ _ _ _ _

end TypeDStructure

end TauCeti

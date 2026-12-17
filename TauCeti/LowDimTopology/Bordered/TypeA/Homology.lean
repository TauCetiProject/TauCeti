/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero
public import TauCeti.LowDimTopology.Bordered.TypeA.Morphism

/-!
# The homology of box tensor products over the idempotents

Let `M` be a strictly unital type `A` module whose operations `m_{k+1}` vanish for large `k`, over
a differential algebra whose idempotents are cycles, over a ring of characteristic two. Then the
box tensor differential on the box tensor product `M ⊗ N` over the idempotents
(`TauCeti.TypeDStructure.typeABoxTensorDifferential`) squares to zero for every type `D` structure
`N`, bounded or not, and `M ⊠ N` has a homology. This file collects how morphisms of type `D`
structures act on it.

* **Induced maps.** A morphism `F` from `N` to `N'` induces the map
  `T_F : M ⊗ N → M ⊗ N'` (`TauCeti.TypeDStructure.typeABoxTensorMap`), the restriction of
  `TauCeti.TypeDStructure.typeABoxMap`; it is a chain map when `F` is a homomorphism
  (`TauCeti.TypeDStructure.typeABoxTensorMap_comp_typeABoxTensorDifferential`).
* **Homotopy invariance.** If homomorphisms `P` from `N` to `N'` and `Q` back have `∂H = P Q + 1`,
  then `T_Q ∘ T_P` is chain homotopic to the identity of `M ⊗ N`
  (`TauCeti.TypeDStructure.exists_typeABoxTensorMap_comp_typeABoxTensorMap_sub_id`). So a homotopy
  equivalence of type `D` structures induces an isomorphism of the homologies of the box tensor
  products (`TauCeti.TypeDStructure.typeABoxTensorHomologyEquiv`), given by `T_P`.

## Main definitions

* `TauCeti.TypeDStructure.typeABoxTensorMap`: the map `T_F : M ⊗ N → M ⊗ N'`.
* `TauCeti.TypeDStructure.typeABoxTensorHomologyEquiv`: the isomorphism of homologies induced by a
  homotopy equivalence of type `D` structures.

## Main results

* `TauCeti.TypeDStructure.typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero` and
  `TauCeti.TypeDStructure.typeABoxTensorDifferential_comp_self_eq_zero_of_isBounded`: the box
  tensor differential over the idempotents squares to zero when the module, respectively the type
  `D` structure, is bounded.
* `TauCeti.TypeDStructure.typeABoxTensorMap_comp_typeABoxTensorDifferential`: homomorphisms induce
  chain maps.
* `TauCeti.TypeDStructure.exists_typeABoxTensorMap_comp_typeABoxTensorMap_sub_id`: homotopy
  equivalences induce chain homotopy equivalences.
* `TauCeti.TypeDStructure.coe_typeABoxTensorHomologyEquiv`,
  `TauCeti.TypeDStructure.coe_typeABoxTensorHomologyEquiv_symm`: the isomorphism and its inverse
  are induced by `T_P` and `T_Q`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (the box tensor product, its functoriality and its invariance under homotopy
  equivalence).
-/

public section

namespace TauCeti

namespace TypeDStructure

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  {d : A →ₗ[R] A} {S : Type*} {ι : S → A} {X X' : Type*} [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X'] {N : TypeDStructure d ι X} {N' : TypeDStructure d ι X'}
  {Mm : UngradedAInfinityRightModule d M} [CharP R 2] (hMm : Mm.IsStrictlyUnital ι)
  (hι : ∀ s, d (ι s) = 0) {K : ℕ} (hK : ∀ n, K ≤ n → Mm.act n = 0) {F : Matrix X X' A}
  {hF : F ∈ morphisms N N'} {P : Matrix X X' A} {Q : Matrix X' X A} {H : Matrix X X A}
  {H' : Matrix X' X' A}

variable (N N' Mm) in
/-- The map `T_F : M ⊗ N → M ⊗ N'` induced on the box tensor products over the idempotents by a
morphism `F` of type `D` structures, for a strictly unital module whose idempotents are cycles: the
restriction of `TauCeti.TypeDStructure.typeABoxMap`
(`TauCeti.TypeDStructure.typeABoxMap_mem_typeABoxTensor`). -/
noncomputable def typeABoxTensorMap (hF : F ∈ morphisms N N') :
    N.typeABoxTensor Mm →ₗ[R] N'.typeABoxTensor Mm :=
  (typeABoxMap N N' Mm F).restrict fun φ _ =>
    typeABoxMap_mem_typeABoxTensor hMm hι (mul_idMorphism hF) φ

@[simp]
theorem coe_typeABoxTensorMap_apply (φ : N.typeABoxTensor Mm) :
    (typeABoxTensorMap N N' Mm hMm hι hF φ : X' → M) = typeABoxMap N N' Mm F φ :=
  (rfl)

include hK in
/-- The box tensor differential of a strictly unital bounded module squares to zero on `M ⊗ N`, as
a linear map. -/
theorem typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero :
    N.typeABoxTensorDifferential hMm hι ∘ₗ N.typeABoxTensorDifferential hMm hι = 0 :=
  LinearMap.ext fun φ =>
    typeABoxTensorDifferential_typeABoxTensorDifferential_of_act_eq_zero hMm hι hK φ

/-- The box tensor differential with a bounded type `D` structure squares to zero on `M ⊗ N`, as a
linear map, whatever the operations of the strictly unital module. -/
theorem typeABoxTensorDifferential_comp_self_eq_zero_of_isBounded (hN : N.IsBounded) :
    N.typeABoxTensorDifferential hMm hι ∘ₗ N.typeABoxTensorDifferential hMm hι = 0 :=
  LinearMap.ext fun φ =>
    typeABoxTensorDifferential_typeABoxTensorDifferential_of_isBounded hMm hι hN φ

/-- The box tensor differential squares to zero on `M ⊗ N` when it squares to zero on all row
vectors, whether or not `M` or `N` is bounded. -/
theorem typeABoxTensorDifferential_comp_self_eq_zero_of_typeABoxDifferential_comp_self_eq_zero
    (h : N.typeABoxDifferential Mm ∘ₗ N.typeABoxDifferential Mm = 0) :
    N.typeABoxTensorDifferential hMm hι ∘ₗ N.typeABoxTensorDifferential hMm hι = 0 :=
  LinearMap.ext fun φ => Subtype.ext (by simpa using LinearMap.congr_fun h φ)

include hK in
/-- **A homomorphism induces a chain map of box tensor products over the idempotents**, for a
strictly unital bounded module: `T_F ∘ ∂ = ∂' ∘ T_F`. -/
theorem typeABoxTensorMap_comp_typeABoxTensorDifferential
    (hF' : morphismDifferential N N' F = 0) :
    typeABoxTensorMap N N' Mm hMm hι hF ∘ₗ N.typeABoxTensorDifferential hMm hι =
      N'.typeABoxTensorDifferential hMm hι ∘ₗ typeABoxTensorMap N N' Mm hMm hι hF :=
  LinearMap.ext fun φ => Subtype.ext <| by
    simp only [LinearMap.coe_comp, Function.comp_apply, coe_typeABoxTensorMap_apply,
      coe_typeABoxTensorDifferential_apply]
    exact (typeABoxDifferential_typeABoxMap_of_morphismDifferential_eq_zero_of_act_eq_zero N N' Mm
      hK hF' φ).symm

include hK in
/-- For a strictly unital bounded module, homomorphisms `P` and `Q` with `∂H = P Q + 1` induce
a composite `T_Q ∘ T_P` chain homotopic to the identity of `M ⊗ N`. It suffices that the target
idempotents fix the columns of `H`. -/
theorem exists_typeABoxTensorMap_comp_typeABoxTensorMap_sub_id (hP : P ∈ morphisms N N')
    (hP' : morphismDifferential N N' P = 0) (hQ : Q ∈ morphisms N' N)
    (hQ' : morphismDifferential N' N Q = 0) (hH : H * N.idMorphism = H)
    (hH' : morphismDifferential N N H = P * Q + N.idMorphism) :
    ∃ h : N.typeABoxTensor Mm →ₗ[R] N.typeABoxTensor Mm,
      typeABoxTensorMap N' N Mm hMm hι hQ ∘ₗ typeABoxTensorMap N N' Mm hMm hι hP - LinearMap.id =
        N.typeABoxTensorDifferential hMm hι ∘ₗ h + h ∘ₗ N.typeABoxTensorDifferential hMm hι := by
  refine ⟨(typeABoxCompHomotopy N N' N Mm P Q + typeABoxMap N N Mm H).restrict fun φ _ =>
      add_mem (typeABoxCompHomotopy_mem_typeABoxTensor hMm hι P (mul_idMorphism hQ) φ)
        (typeABoxMap_mem_typeABoxTensor hMm hι hH φ),
    LinearMap.ext fun φ => Subtype.ext ?_⟩
  have h := typeABoxMap_typeABoxMap_add_of_act_eq_zero hMm hK hP' hQ hQ' hH' φ.property
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
    Submodule.coe_sub, Submodule.coe_add, coe_typeABoxTensorMap_apply,
    coe_typeABoxTensorDifferential_apply, LinearMap.coe_restrict_apply]
  rw [sub_eq_add_neg, neg_eq_self_of_charTwo R (φ : X → M), h]

variable (N N' Mm) in
/-- **Homotopy equivalent type `D` structures have isomorphic box tensor homologies.** For a
strictly unital module whose operations `m_{k+1}` vanish for `k ≥ K` and whose idempotents are
cycles, over a ring of characteristic two, homomorphisms `P` from `N` to `N'` and `Q` from `N'` to
`N` with `∂H = P Q + 1` and `∂H' = Q P + 1` induce mutually inverse isomorphisms between the
homologies of `M ⊗ N` and `M ⊗ N'`, the class of `φ` going to the class of `T_P φ`. -/
noncomputable def typeABoxTensorHomologyEquiv (hP : P ∈ morphisms N N')
    (hP' : morphismDifferential N N' P = 0) (hQ : Q ∈ morphisms N' N)
    (hQ' : morphismDifferential N' N Q = 0) (hH : H ∈ morphisms N N)
    (hH₁ : morphismDifferential N N H = P * Q + N.idMorphism) (hH' : H' ∈ morphisms N' N')
    (hH₂ : morphismDifferential N' N' H' = Q * P + N'.idMorphism) :
    (N.typeABoxTensorDifferential hMm hι).homology
        (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK) ≃ₗ[R]
      (N'.typeABoxTensorDifferential hMm hι).homology
        (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK) :=
  LinearMap.homologyEquivOfHomotopy (typeABoxTensorMap N N' Mm hMm hι hP)
    (typeABoxTensorMap N' N Mm hMm hι hQ) _ _
    (typeABoxTensorMap_comp_typeABoxTensorDifferential hMm hι hK hP')
    (typeABoxTensorMap_comp_typeABoxTensorDifferential hMm hι hK hQ')
    (exists_typeABoxTensorMap_comp_typeABoxTensorMap_sub_id hMm hι hK hP hP' hQ hQ'
      (mul_idMorphism hH) hH₁)
    (exists_typeABoxTensorMap_comp_typeABoxTensorMap_sub_id hMm hι hK hQ hQ' hP hP'
      (mul_idMorphism hH') hH₂)

/-- The isomorphism of box tensor homologies induced by a homotopy equivalence is the map induced
on homology by `T_P`. -/
@[simp]
theorem coe_typeABoxTensorHomologyEquiv (hP : P ∈ morphisms N N')
    (hP' : morphismDifferential N N' P = 0) (hQ : Q ∈ morphisms N' N)
    (hQ' : morphismDifferential N' N Q = 0) (hH : H ∈ morphisms N N)
    (hH₁ : morphismDifferential N N H = P * Q + N.idMorphism) (hH' : H' ∈ morphisms N' N')
    (hH₂ : morphismDifferential N' N' H' = Q * P + N'.idMorphism) :
    ⇑(typeABoxTensorHomologyEquiv N N' Mm hMm hι hK hP hP' hQ hQ' hH hH₁ hH' hH₂) =
      LinearMap.homologyMap (typeABoxTensorMap N N' Mm hMm hι hP) _ _
        (typeABoxTensorMap_comp_typeABoxTensorDifferential hMm hι hK hP') :=
  funext fun c => LinearMap.homologyEquivOfHomotopy_apply _ _ _ _ _ _ _ _ c

/-- The inverse of the isomorphism of box tensor homologies induced by a homotopy equivalence is
the map induced on homology by `T_Q`. -/
@[simp]
theorem coe_typeABoxTensorHomologyEquiv_symm (hP : P ∈ morphisms N N')
    (hP' : morphismDifferential N N' P = 0) (hQ : Q ∈ morphisms N' N)
    (hQ' : morphismDifferential N' N Q = 0) (hH : H ∈ morphisms N N)
    (hH₁ : morphismDifferential N N H = P * Q + N.idMorphism) (hH' : H' ∈ morphisms N' N')
    (hH₂ : morphismDifferential N' N' H' = Q * P + N'.idMorphism) :
    ⇑(typeABoxTensorHomologyEquiv N N' Mm hMm hι hK hP hP' hQ hQ' hH hH₁ hH' hH₂).symm =
      LinearMap.homologyMap (typeABoxTensorMap N' N Mm hMm hι hQ) _ _
        (typeABoxTensorMap_comp_typeABoxTensorDifferential hMm hι hK hQ') :=
  funext fun c => LinearMap.homologyEquivOfHomotopy_symm_apply _ _ _ _ _ _ _ _ c

end TypeDStructure

end TauCeti

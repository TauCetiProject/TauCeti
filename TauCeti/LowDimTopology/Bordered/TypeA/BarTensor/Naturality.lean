/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Ungraded.BarResolution.Functoriality
public import TauCeti.LowDimTopology.Bordered.TypeA.BarTensor
public import TauCeti.LowDimTopology.Bordered.TypeA.Interchange

/-!
# Naturality of the comparison of the box and bar tensor products

Let `M` be a strictly unital type `A` module and `N` a bounded type `D` structure over a
differential algebra with idempotent cycles, over a ring of characteristic two. The homology of
the box tensor product `M ⊠ N` is that of the bar tensor product `B M ⊗_A (A ⊠ N)`
(`TauCeti.TypeDStructure.typeABoxTensorHomologyEquivBarTensor`), by the map induced by the
comparison map `TauCeti.TypeDStructure.typeABoxTensorToBarTensor`. This file shows that the
isomorphism is natural in `M` and in `N`.

* **In the type `A` module.** A strictly unital morphism `f : M → M'` induces the map `T_f` of box
  tensor products and the map `B f ⊗ 1` of bar tensor products, for the map `B f` of normalized bar
  resolutions (`TauCeti.UngradedAInfinityRightModuleHom.normalizedBarMap`). Since `B f ∘ s = s ∘ f`
  for the sections `s`, the comparison maps commute with these strictly
  (`TauCeti.TypeDStructure.rTensor_normalizedBarMap_comp_typeABoxTensorToBarTensor`).
* **In the type `D` structure.** A homomorphism `F` from `N` to `N'` induces the map `T_F` of box
  tensor products and the map `1 ⊗ F` of bar tensor products, for the map of induced modules
  `A ⊠ N → A ⊠ N'` (`TauCeti.TypeDStructure.inducedHom`). The comparison map is `T_s` followed by
  an isomorphism natural in `N`, and `T_s` commutes with the maps induced by `F` only up to the
  interchange homotopy (`TauCeti.TypeDStructure.typeABoxTensorInterchange`). So the comparison maps
  commute with `T_F` and `1 ⊗ F` up to an explicit chain homotopy
  (`TauCeti.TypeDStructure.lTensor_inducedHom_comp_typeABoxTensorToBarTensor_sub`).

## Main results

* `TauCeti.TypeDStructure.typeABoxTensorHomologyEquivBarTensor_homologyMap_typeABoxTensorMapOfHom`:
  naturality of the isomorphism of homologies in the type `A` module.
* `TauCeti.TypeDStructure.typeABoxTensorHomologyEquivBarTensor_homologyMap_typeABoxTensorMap`:
  naturality of the isomorphism of homologies in the type `D` structure.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (the box tensor product as a model of the derived tensor product, and its
  functoriality).
-/

public section

namespace TauCeti

namespace TypeDStructure

variable {R A M M' : Type*} [CommRing R] [CharP R 2] [Ring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [AddCommGroup M'] [Module R M'] {d : A →ₗ[R] A} {S : Type*} {ι : S → A}
  {X X' : Type*} [Fintype X] [Fintype X'] {N : TypeDStructure d ι X} {N' : TypeDStructure d ι X'}
  {Mm : UngradedAInfinityRightModule d M} {Mm' : UngradedAInfinityRightModule d M'}
  {f : UngradedAInfinityRightModuleHom Mm Mm'} {F : Matrix X X' A} (hd : IsUngradedDGAlgebra d)
  (hidem : ∀ s, IsIdempotentElem (ι s)) (hι : ∀ s, d (ι s) = 0)

/-! ### Naturality in the type `A` module -/

section Module

variable (hf : f.IsStrictlyUnital ι)

/-- The map `B f ⊗ 1` of bar tensor products induced by a strictly unital morphism is a chain
map. -/
theorem rTensor_normalizedBarMap_comp_barTensorDifferential :
    BalancedTensorProduct.rTensor R N.inducedModule (f.normalizedBarMap hf) ∘ₗ
        N.barTensorDifferential Mm hd hι =
      N.barTensorDifferential Mm' hd hι ∘ₗ
        BalancedTensorProduct.rTensor R N.inducedModule (f.normalizedBarMap hf) :=
  BalancedTensorProduct.hom_ext fun x ψ => by
    simp [UngradedAInfinityRightModuleHom.normalizedBarMap_normalizedBarDifferential]

variable [DecidableEq X] (hMm : Mm.IsStrictlyUnital ι) (hMm' : Mm'.IsStrictlyUnital ι)
  (hN : N.IsBounded)

include hN in
/-- **The comparison map is natural in the type `A` module**: `(B f ⊗ 1) ∘ T = T' ∘ T_f` for the
comparison maps `T` and `T'` of `M` and `M'` with a bounded type `D` structure. -/
theorem rTensor_normalizedBarMap_comp_typeABoxTensorToBarTensor :
    BalancedTensorProduct.rTensor R N.inducedModule (f.normalizedBarMap hf) ∘ₗ
        N.typeABoxTensorToBarTensor hd hidem hι hMm =
      N.typeABoxTensorToBarTensor hd hidem hι hMm' ∘ₗ
        N.typeABoxTensorMapOfHom hMm hMm' hι hf := by
  refine LinearMap.ext fun φ => ?_
  -- `T_{B f} ∘ T_s = T_{B f ∘ s} = T_{s ∘ f} = T_s ∘ T_f`, and `T_{B f}` applies `B f` entrywise.
  have h : N.typeABoxMapOfHom (Mm'.normalizedBarSection ι hd) (N.typeABoxMapOfHom f φ) =
      fun x => f.normalizedBarMap hf
        (N.typeABoxMapOfHom (Mm.normalizedBarSection ι hd) (φ : X → M) x) := by
    rw [← typeABoxMapOfHom_toUngradedAInfinityRightModuleHom
        (Mm.isUngradedDGRightModule_normalizedBarDifferential ι hd) _ _ _
        (UngradedAInfinityRightModuleHom.normalizedBarMap_normalizedBarDifferential hf hd),
      ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← typeABoxMapOfHom_comp_of_isBounded _ _ _ hN,
      ← typeABoxMapOfHom_comp_of_isBounded _ _ _ hN,
      UngradedAInfinityRightModuleHom.normalizedBarMap_comp_normalizedBarSection]
  simp [typeABoxTensorToBarTensor_apply, h]

/-- **The isomorphism `H(M ⊠ N) ≅ H(B M ⊗_A (A ⊠ N))` is natural in the type `A` module**: it
carries the map induced by `T_f` to the map induced by `B f ⊗ 1`. -/
theorem typeABoxTensorHomologyEquivBarTensor_homologyMap_typeABoxTensorMapOfHom
    (hu : Mm.IsStrictlyUnital fun _ : Unit => (1 : A)) (hone : ∀ m, Mm.act 1 (fun _ => 1) m = m)
    (hu' : Mm'.IsStrictlyUnital fun _ : Unit => (1 : A))
    (hone' : ∀ m, Mm'.act 1 (fun _ => 1) m = m)
    (c : (N.typeABoxTensorDifferential hMm hι).homology
      (typeABoxTensorDifferential_comp_self_eq_zero_of_isBounded hMm hι hN)) :
    N.typeABoxTensorHomologyEquivBarTensor hd hidem hι hMm' hN hu' hone'
        (LinearMap.homologyMap (N.typeABoxTensorMapOfHom hMm hMm' hι hf) _ _
          (typeABoxTensorMapOfHom_comp_typeABoxTensorDifferential_of_isBounded hMm hMm' hι hN hf)
          c) =
      LinearMap.homologyMap
        (BalancedTensorProduct.rTensor R N.inducedModule (f.normalizedBarMap hf))
        (barTensorDifferential_comp_self hd hι) (barTensorDifferential_comp_self hd hι)
        (rTensor_normalizedBarMap_comp_barTensorDifferential hd hι hf)
        (N.typeABoxTensorHomologyEquivBarTensor hd hidem hι hMm hN hu hone c) := by
  rw [coe_typeABoxTensorHomologyEquivBarTensor, coe_typeABoxTensorHomologyEquivBarTensor,
    LinearMap.homologyMap_homologyMap]
  exact (LinearMap.homologyMap_homologyMap_of_comp_eq
    (rTensor_normalizedBarMap_comp_typeABoxTensorToBarTensor hd hidem hι hf hMm hMm' hN) c).symm

end Module

/-! ### Naturality in the type `D` structure -/

section TypeD

variable (hF : F ∈ morphisms N N')

include hidem in
/-- The map `1 ⊗ F` of bar tensor products induced by a homomorphism of type `D` structures is a
chain map. -/
theorem lTensor_inducedHom_comp_barTensorDifferential (hF' : morphismDifferential N N' F = 0) :
    BalancedTensorProduct.lTensor R (Mm.NormalizedBarCarrier ι) (inducedHom N N' ⟨F, hF⟩) ∘ₗ
        N.barTensorDifferential Mm hd hι =
      N'.barTensorDifferential Mm hd hι ∘ₗ
        BalancedTensorProduct.lTensor R (Mm.NormalizedBarCarrier ι) (inducedHom N N' ⟨F, hF⟩) := by
  have h (ψ : N.inducedModule) : inducedHom N N' ⟨F, hF⟩ (N.inducedDifferential hd hι ψ) =
      N'.inducedDifferential hd hι (inducedHom N N' ⟨F, hF⟩ ψ) :=
    ((morphismDifferential_eq_zero_iff hd hidem hι ⟨F, hF⟩).mp hF' ψ).symm
  exact BalancedTensorProduct.hom_ext fun x ψ => by simp [h]

variable [DecidableEq X] [DecidableEq X'] (hMm : Mm.IsStrictlyUnital ι) (hN : N.IsBounded)
  (hN' : N'.IsBounded) (hF' : morphismDifferential N N' F = 0)

/-- For a differential module `P`, the identification of `P ⊠ N` with `P ⊗_A (A ⊠ N)` is natural in
the type `D` structure: a morphism `F` acts by `T_F` on the former and by `1 ⊗ F` on the latter. -/
theorem lTensor_inducedHom_typeABoxTensorEquivBalancedTensor {P : Type*} [AddCommGroup P]
    [Module R P] [Module Aᵐᵒᵖ P] [SMulCommClass R Aᵐᵒᵖ P] [IsScalarTower R Aᵐᵒᵖ P] {dP : P →ₗ[R] P}
    (hP : IsUngradedDGRightModule d dP)
    (φ : N.typeABoxTensor hP.toUngradedAInfinityRightModule) :
    BalancedTensorProduct.lTensor R P (inducedHom N N' ⟨F, hF⟩)
        (N.typeABoxTensorEquivBalancedTensor hP hidem φ) =
      N'.typeABoxTensorEquivBalancedTensor hP hidem
        (typeABoxTensorMap N N' _ (hP.isStrictlyUnital_toUngradedAInfinityRightModule ι) hι
          (mul_idMorphism hF) φ) := by
  rw [← LinearEquiv.symm_apply_eq, typeABoxTensorEquivBalancedTensor_apply]
  refine Subtype.ext (funext fun y => ?_)
  rw [coe_typeABoxTensorMap_apply, typeABoxMap_toUngradedAInfinityRightModule]
  refine Eq.trans ?_ (continuationMap_apply (R := R) (M := P) F φ y).symm
  simp [coe_inducedHom_generator, -coe_inducedHom_apply]

include hN hN' hF' in
/-- **The comparison map is natural in the type `D` structure up to chain homotopy**:
`(1 ⊗ F) ∘ T - T' ∘ T_F = D ∘ K + K ∘ ∂` for the comparison maps `T` and `T'` of `M` with bounded
type `D` structures `N` and `N'`, where `K` is the interchange homotopy of the section `M → B M`
and `F`, read in the bar tensor product. -/
theorem lTensor_inducedHom_comp_typeABoxTensorToBarTensor_sub :
    BalancedTensorProduct.lTensor R (Mm.NormalizedBarCarrier ι) (inducedHom N N' ⟨F, hF⟩) ∘ₗ
          N.typeABoxTensorToBarTensor hd hidem hι hMm -
        N'.typeABoxTensorToBarTensor hd hidem hι hMm ∘ₗ
          typeABoxTensorMap N N' Mm hMm hι (mul_idMorphism hF) =
      N'.barTensorDifferential Mm hd hι ∘ₗ
          ((N'.typeABoxTensorEquivBalancedTensor
              (Mm.isUngradedDGRightModule_normalizedBarDifferential ι hd) hidem).toLinearMap ∘ₗ
            typeABoxTensorInterchange N N' hMm (Mm.isStrictlyUnital_normalizedBarResolution hd ι) hι
              (Mm.isStrictlyUnital_normalizedBarSection hd) (mul_idMorphism hF)) +
        ((N'.typeABoxTensorEquivBalancedTensor
              (Mm.isUngradedDGRightModule_normalizedBarDifferential ι hd) hidem).toLinearMap ∘ₗ
            typeABoxTensorInterchange N N' hMm (Mm.isStrictlyUnital_normalizedBarResolution hd ι) hι
              (Mm.isStrictlyUnital_normalizedBarSection hd) (mul_idMorphism hF)) ∘ₗ
          N.typeABoxTensorDifferential hMm hι := by
  have hP := Mm.isUngradedDGRightModule_normalizedBarDifferential ι hd
  have hK := typeABoxTensorMap_comp_typeABoxTensorMapOfHom_sub_of_isBounded hMm
    (Mm.isStrictlyUnital_normalizedBarResolution hd ι) hι
    (Mm.isStrictlyUnital_normalizedBarSection hd) (mul_idMorphism hF) hN hN' hF'
  have hE := typeABoxTensorEquivBalancedTensor_comp_typeABoxTensorDifferential (N := N') hP hd
    hidem hι
  rw [typeABoxTensorToBarTensor_def, typeABoxTensorToBarTensor_def, barTensorDifferential_def,
    ← LinearMap.comp_assoc _ _ (BalancedTensorProduct.ungradedDifferential _ _), ← hE,
    LinearMap.comp_assoc, LinearMap.comp_assoc, LinearMap.comp_assoc, ← LinearMap.comp_add, ← hK,
    LinearMap.comp_sub]
  congr 1
  exact LinearMap.ext fun φ => lTensor_inducedHom_typeABoxTensorEquivBalancedTensor hidem hι hF hP _

/-- **The isomorphism `H(M ⊠ N) ≅ H(B M ⊗_A (A ⊠ N))` is natural in the type `D` structure**: it
carries the map induced by `T_F` to the map induced by `1 ⊗ F`. -/
theorem typeABoxTensorHomologyEquivBarTensor_homologyMap_typeABoxTensorMap
    (hu : Mm.IsStrictlyUnital fun _ : Unit => (1 : A)) (hone : ∀ m, Mm.act 1 (fun _ => 1) m = m)
    (c : (N.typeABoxTensorDifferential hMm hι).homology
      (typeABoxTensorDifferential_comp_self_eq_zero_of_isBounded hMm hι hN)) :
    N'.typeABoxTensorHomologyEquivBarTensor hd hidem hι hMm hN' hu hone
        (LinearMap.homologyMap (typeABoxTensorMap N N' Mm hMm hι (mul_idMorphism hF)) _ _
          (typeABoxTensorMap_comp_typeABoxTensorDifferential_of_isBounded hMm hι hN hN'
            (mul_idMorphism hF) hF') c) =
      LinearMap.homologyMap
        (BalancedTensorProduct.lTensor R (Mm.NormalizedBarCarrier ι) (inducedHom N N' ⟨F, hF⟩))
        (barTensorDifferential_comp_self hd hι) (barTensorDifferential_comp_self hd hι)
        (lTensor_inducedHom_comp_barTensorDifferential hd hidem hι hF hF')
        (N.typeABoxTensorHomologyEquivBarTensor hd hidem hι hMm hN hu hone c) := by
  rw [coe_typeABoxTensorHomologyEquivBarTensor, coe_typeABoxTensorHomologyEquivBarTensor,
    LinearMap.homologyMap_homologyMap, LinearMap.homologyMap_homologyMap]
  exact congr($(LinearMap.homologyMap_eq_of_sub_eq _ _ _ _ _ _ _
    (lTensor_inducedHom_comp_typeABoxTensorToBarTensor_sub hd hidem hι hF hMm hN hN' hF')) c).symm

end TypeD

end TypeDStructure

end TauCeti

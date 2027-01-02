/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.BarResolution.Normalized
public import TauCeti.LowDimTopology.Bordered.TypeA.BarTensor
public import TauCeti.LowDimTopology.Bordered.TypeAA.BalancedTensor
public import TauCeti.LowDimTopology.Bordered.TypeAA.Invariance

/-!
# The box tensor product of a type `AA` bimodule and the bar tensor product

Let `(A, dA)` and `(B, dB)` be differential algebras over a ring of characteristic two, with
idempotent cycles `ι s` in `A`, let `M` be a strictly unital type `AA` bimodule `_B M_A` and `N` a
bounded type `D` structure over `A`. The bar tensor product `Bar M ⊗_A (A ⊠ N)` of the normalized
bar resolution of `M` (`TauCeti.UngradedAInfinityBimodule.normalizedBarResolution`) with the
differential left module induced by `N` is a model of the derived tensor product of `M` and `N`, and
the left operations of `M` make it an `A∞` module over `Bᵐᵒᵖ`
(`TauCeti.TypeDStructure.typeAABarTensorModule`). This file compares it with the box tensor product
over the idempotents: when `1` is a strict unit of `M` acting as the identity,

`M ⊗_I N ≃ Bar M ⊗_A (A ⊠ N)`

are homotopy equivalent `A∞` modules over `Bᵐᵒᵖ`. The isomorphism of homologies
`TauCeti.TypeDStructure.typeABoxTensorHomologyEquivBarTensor` is the corresponding statement for the
underlying right module of `M`, without the left operations.

The equivalence `T : M ⊗_I N → Bar M ⊗_A (A ⊠ N)` is the morphism induced by the section
`M → Bar M` followed by the strict isomorphism `Bar M ⊗_I N ≅ Bar M ⊗_A (A ⊠ N)` for the right
differential graded bimodule `Bar M`, and its inverse `U` is the inverse isomorphism followed by the
morphism induced by the augmentation `Bar M → M`. Then `U ∘ T` is the identity, and, with no
condition on `1`, `T ∘ U` is homotopic to the identity.

## Main definitions

* `TauCeti.TypeDStructure.typeAABarTensorModule`: the `A∞` module `Bar M ⊗_A (A ⊠ N)` over `Bᵐᵒᵖ`.
* `TauCeti.TypeDStructure.typeAABoxTensorToBarTensor`,
  `TauCeti.TypeDStructure.barTensorToTypeAABoxTensor`: the morphisms `T` and `U`.
* `TauCeti.TypeDStructure.typeAABarTensorHomotopy`: the homotopy between `T ∘ U` and the identity.

## Main results

* `TauCeti.TypeDStructure.typeAABarTensorModule_act_zero`: the operation `m₁` is the differential of
  the bar tensor product of the underlying right module of `M` with `N`.
* `TauCeti.TypeDStructure.barTensorToTypeAABoxTensor_comp_typeAABoxTensorToBarTensor`: `U ∘ T` is
  the identity.
* `TauCeti.TypeDStructure.isStrictlyUnital_typeAABoxTensorToBarTensor`,
  `TauCeti.TypeDStructure.isStrictlyUnital_barTensorToTypeAABoxTensor` and
  `TauCeti.TypeDStructure.isStrictlyUnital_typeAABarTensorHomotopy`: the equivalence is strictly
  unital for the units of `B`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of type `AA` bimodules with type `D` structures, and their comparison with
  the `A∞` tensor product).
-/

public section

open MulOpposite

namespace TauCeti

open UngradedAInfinityBimodule

namespace TypeDStructure

variable {R A B M : Type*} [CommRing R] [CharP R 2] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S T : Type*} {ι : S → A}
  {ιB : T → B} {X : Type*} [Fintype X] (N : TypeDStructure dA ι X)
  {Mm : UngradedAInfinityBimodule dB dA M} (hMm : Mm.IsStrictlyUnital ιB ι)
  (hd : IsUngradedDGAlgebra dA) (hι : ∀ s, dA (ι s) = 0)

/-! ### The bar tensor product -/

/-- The **bar tensor product `Bar M ⊗_A (A ⊠ N)`**, as an `A∞` module over `Bᵐᵒᵖ`: the tensor
product over `A` of the normalized bar resolution of a type `AA` bimodule `M` with the differential
left module induced by a type `D` structure `N`. -/
noncomputable abbrev typeAABarTensorModule :
    UngradedAInfinityRightModule ((opLinearEquiv R).conj dB)
      (BalancedTensorProduct R A (Mm.toRightModule.NormalizedBarCarrier ι) N.inducedModule) :=
  balancedTensor (isRightDG_normalizedBarResolution hMm hd) (N.inducedDifferential_smul hd hι)
    (N.inducedDifferential_inducedDifferential hd hι)

/-- The operation `m₁` of the bar tensor product of `M` and `N` is the differential of the bar
tensor product of the underlying right module of `M` with `N`. -/
theorem typeAABarTensorModule_act_zero (c : Fin 0 → Bᵐᵒᵖ) :
    (N.typeAABarTensorModule hMm hd hι).act 0 c =
      N.barTensorDifferential Mm.toRightModule hd hι :=
  BalancedTensorProduct.hom_ext fun x ψ => by
    rw [balancedTensor_act_tmul, normalizedBarResolution_act_zero_right, normalizedBarLeftAct_zero,
      barTensorDifferential_tmul, ite_eq_left rfl]

/-- The bar tensor product is strictly unital for the units of `B`. -/
theorem isStrictlyUnital_typeAABarTensorModule :
    (N.typeAABarTensorModule hMm hd hι).IsStrictlyUnital fun s => op (ιB s) :=
  (isStrictlyUnital_normalizedBarResolution hMm hd ι).balancedTensor _ _ _

/-! ### The homotopy equivalence -/

variable {N} [DecidableEq X] (hN : N.IsBounded) (hidem : ∀ s, IsIdempotentElem (ι s))

/-- **The comparison morphism `T : M ⊗_I N → Bar M ⊗_A (A ⊠ N)`** of `A∞` modules over `Bᵐᵒᵖ`, for a
bounded `N`: the morphism induced by the section `M → Bar M`, followed by the isomorphism
`Bar M ⊗_I N ≅ Bar M ⊗_A (A ⊠ N)`. -/
noncomputable def typeAABoxTensorToBarTensor :
    UngradedAInfinityRightModuleHom (N.typeAABoxTensorModule Mm (.inl hN) hMm hι)
      (N.typeAABarTensorModule hMm hd hι) :=
  (N.typeAABoxTensorToBalancedTensor (isRightDG_normalizedBarResolution hMm hd)
    (isStrictlyUnital_normalizedBarResolution hMm hd ι) hd hidem hι (.inl hN)).comp
  (N.typeAABoxTensorModuleHom (normalizedBarSection hMm hd) (.inl hN) (.inl hN) (.inl hN) hMm
    (isStrictlyUnital_normalizedBarResolution hMm hd ι) hι
    (isStrictlyUnital_normalizedBarSection hMm hd))

/-- The components of the comparison morphism are those induced by the section `s`, read in the
tensor product over `A`:
`T_{n+1}(φ, c₁, …, cₙ) = ∑ x, ((s ⊠ N)_{n+1}(unop cₙ, …, unop c₁, φ)) x ⊗ (1 ⊗ x)`. -/
theorem typeAABoxTensorToBarTensor_map_apply (n : ℕ) (c : Fin n → Bᵐᵒᵖ)
    (φ : N.typeABoxTensor Mm.toRightModule) :
    (typeAABoxTensorToBarTensor hMm hd hι hN hidem).map n c φ =
      ∑ x, BalancedTensorProduct.tmul R A
        (N.typeAABoxMap (normalizedBarSection hMm hd) n (fun l => unop (c (Fin.rev l))) φ x)
        (N.generator hidem x) := by
  rw [typeAABoxTensorToBarTensor, typeAABoxTensorToBalancedTensor_comp_map_apply,
    typeAABoxTensorEquivBalancedTensor_apply, coe_typeAABoxTensorModuleHom_map_apply]

/-- **The comparison morphism `U : Bar M ⊗_A (A ⊠ N) → M ⊗_I N`** of `A∞` modules over `Bᵐᵒᵖ`, for a
bounded `N`: the isomorphism `Bar M ⊗_A (A ⊠ N) ≅ Bar M ⊗_I N`, followed by the morphism induced by
the augmentation `Bar M → M`. -/
noncomputable def barTensorToTypeAABoxTensor :
    UngradedAInfinityRightModuleHom (N.typeAABarTensorModule hMm hd hι)
      (N.typeAABoxTensorModule Mm (.inl hN) hMm hι) :=
  (N.typeAABoxTensorModuleHom (normalizedBarAugmentation hMm hd) (.inl hN) (.inl hN) (.inl hN)
    (isStrictlyUnital_normalizedBarResolution hMm hd ι) hMm hι
    (isStrictlyUnital_normalizedBarAugmentation hMm hd)).comp
  (N.balancedTensorToTypeAABoxTensor (isRightDG_normalizedBarResolution hMm hd)
    (isStrictlyUnital_normalizedBarResolution hMm hd ι) hd hidem hι (.inl hN))

/-- The components of `U` are those induced by the augmentation, on the row vector in `Bar M`
corresponding to an element of the tensor product over `A`. -/
theorem coe_barTensorToTypeAABoxTensor_map_apply (n : ℕ) (c : Fin n → Bᵐᵒᵖ)
    (z : BalancedTensorProduct R A (Mm.toRightModule.NormalizedBarCarrier ι) N.inducedModule) :
    ((barTensorToTypeAABoxTensor hMm hd hι hN hidem).map n c z : X → M) =
      N.typeAABoxMap (normalizedBarAugmentation hMm hd) n (fun l => unop (c (Fin.rev l)))
        ((N.typeAABoxTensorEquivBalancedTensor (isRightDG_normalizedBarResolution hMm hd)
          hidem).symm z) := by
  rw [barTensorToTypeAABoxTensor, comp_balancedTensorToTypeAABoxTensor_map_apply,
    coe_typeAABoxTensorModuleHom_map_apply]

/-- **The composite `M ⊗_I N → Bar M ⊗_A (A ⊠ N) → M ⊗_I N` is the identity** when `1` is a strict
unit of `M` for the right action and acts on `M` as the identity. -/
theorem barTensorToTypeAABoxTensor_comp_typeAABoxTensorToBarTensor
    (hu : Mm.IsStrictlyUnital ιB fun _ : Unit => (1 : A))
    (hone : ∀ m, Mm.act 0 1 Fin.elim0 (fun _ => 1) m = m) :
    (barTensorToTypeAABoxTensor hMm hd hι hN hidem).comp
        (typeAABoxTensorToBarTensor hMm hd hι hN hidem) =
      .id (N.typeAABoxTensorModule Mm (.inl hN) hMm hι) := by
  rw [barTensorToTypeAABoxTensor, typeAABoxTensorToBarTensor,
    UngradedAInfinityRightModuleHom.comp_assoc, ← UngradedAInfinityRightModuleHom.comp_assoc _ _
      (N.balancedTensorToTypeAABoxTensor _ _ hd hidem hι _),
    balancedTensorToTypeAABoxTensor_comp_typeAABoxTensorToBalancedTensor,
    UngradedAInfinityRightModuleHom.id_comp,
    ← typeAABoxTensorModuleHom_comp (hgf := .inl hN)]
  simp only [normalizedBarAugmentation_comp_normalizedBarSection hMm hd hu hone,
    typeAABoxTensorModuleHom_id]

/-- **The composite `Bar M ⊗_A (A ⊠ N) → M ⊗_I N → Bar M ⊗_A (A ⊠ N)` is homotopic to the
identity**, through the morphism induced by the homotopy of the normalized bar resolution
(`TauCeti.UngradedAInfinityBimodule.normalizedBarHomotopy`), conjugated by the isomorphism
`Bar M ⊗_I N ≅ Bar M ⊗_A (A ⊠ N)`. -/
noncomputable def typeAABarTensorHomotopy :
    UngradedAInfinityRightModuleHom.Homotopy
      ((typeAABoxTensorToBarTensor hMm hd hι hN hidem).comp
        (barTensorToTypeAABoxTensor hMm hd hι hN hidem))
      (.id (N.typeAABarTensorModule hMm hd hι)) :=
  have hQ := isRightDG_normalizedBarResolution hMm hd
  have hQu := isStrictlyUnital_normalizedBarResolution hMm hd ι
  ((UngradedAInfinityRightModuleHom.Homotopy.ofEq (by
      simp only [typeAABoxTensorToBarTensor, barTensorToTypeAABoxTensor,
        UngradedAInfinityRightModuleHom.comp_assoc])).trans
    (((N.typeAABoxTensorModuleHomotopyId (normalizedBarHomotopy hMm hd) (.inl hN) (.inl hN)
        (.inl hN) (.inl hN) (.inl hN) hQu hMm hι (isStrictlyUnital_normalizedBarAugmentation hMm hd)
        (isStrictlyUnital_normalizedBarSection hMm hd)
        (isStrictlyUnital_normalizedBarHomotopy hMm hd)).compLeft
      (N.balancedTensorToTypeAABoxTensor hQ hQu hd hidem hι (.inl hN))).compRight
        (N.typeAABoxTensorToBalancedTensor hQ hQu hd hidem hι (.inl hN)))).trans
    (.ofEq (by rw [UngradedAInfinityRightModuleHom.id_comp,
      typeAABoxTensorToBalancedTensor_comp_balancedTensorToTypeAABoxTensor]))

/-- The components of the homotopy between `T ∘ U` and the identity are those induced by the
homotopy `h` of the normalized bar resolution, conjugated by the isomorphism
`Bar M ⊗_I N ≅ Bar M ⊗_A (A ⊠ N)`: they send `z` to
`∑ x, ((h ⊠ N)_{n+1}(unop cₙ, …, unop c₁, φ)) x ⊗ (1 ⊗ x)`, where `φ` is the row vector of `z`. -/
theorem typeAABarTensorHomotopy_map_apply (n : ℕ) (c : Fin n → Bᵐᵒᵖ)
    (z : BalancedTensorProduct R A (Mm.toRightModule.NormalizedBarCarrier ι) N.inducedModule) :
    (typeAABarTensorHomotopy hMm hd hι hN hidem).map n c z =
      ∑ x, BalancedTensorProduct.tmul R A
        (N.typeAABoxHomotopyMap (normalizedBarHomotopy hMm hd) n (fun l => unop (c (Fin.rev l)))
          ((N.typeAABoxTensorEquivBalancedTensor (isRightDG_normalizedBarResolution hMm hd)
            hidem).symm z) x)
        (N.generator hidem x) := by
  simp only [typeAABarTensorHomotopy, UngradedAInfinityRightModuleHom.Homotopy.trans_map,
    UngradedAInfinityRightModuleHom.Homotopy.ofEq_map, Pi.zero_apply, zero_add, add_zero]
  rw [UngradedAInfinityRightModuleHom.Homotopy.compRight_map,
    UngradedAInfinityRightModuleHom.compMap_apply_of_map_add_one_eq_zero_left _ _
      (N.typeAABoxTensorToBalancedTensor_map_add_one _ _ hd hidem hι _),
    typeAABoxTensorToBalancedTensor_map_zero, UngradedAInfinityRightModuleHom.Homotopy.compLeft_map,
    UngradedAInfinityRightModuleHom.compMap_apply_of_map_add_one_eq_zero_right _ _
      (N.balancedTensorToTypeAABoxTensor_map_add_one _ _ hd hidem hι _),
    balancedTensorToTypeAABoxTensor_map_zero, typeAABoxTensorEquivBalancedTensor_apply,
    coe_typeAABoxTensorModuleHomotopyId_map_apply]

/-! ### Strict units -/

/-- The comparison morphism `M ⊗_I N → Bar M ⊗_A (A ⊠ N)` is strictly unital for the units of
`B`. -/
theorem isStrictlyUnital_typeAABoxTensorToBarTensor :
    (typeAABoxTensorToBarTensor hMm hd hι hN hidem).IsStrictlyUnital fun s => op (ιB s) :=
  (UngradedAInfinityRightModuleHom.isStrictlyUnital_of_map_add_one_eq_zero
    (N.typeAABoxTensorToBalancedTensor_map_add_one _ _ hd hidem hι _)).comp
    (N.isStrictlyUnital_typeAABoxTensorModuleHom _ _ _ _ _ _ hι _)

/-- The comparison morphism `Bar M ⊗_A (A ⊠ N) → M ⊗_I N` is strictly unital for the units of
`B`. -/
theorem isStrictlyUnital_barTensorToTypeAABoxTensor :
    (barTensorToTypeAABoxTensor hMm hd hι hN hidem).IsStrictlyUnital fun s => op (ιB s) :=
  (N.isStrictlyUnital_typeAABoxTensorModuleHom _ _ _ _ _ _ hι _).comp
    (UngradedAInfinityRightModuleHom.isStrictlyUnital_of_map_add_one_eq_zero
      (N.balancedTensorToTypeAABoxTensor_map_add_one _ _ hd hidem hι _))

/-- The homotopy between `Bar M ⊗_A (A ⊠ N) → M ⊗_I N → Bar M ⊗_A (A ⊠ N)` and the identity is
strictly unital for the units of `B`. -/
theorem isStrictlyUnital_typeAABarTensorHomotopy :
    (typeAABarTensorHomotopy hMm hd hι hN hidem).IsStrictlyUnital fun s => op (ιB s) :=
  UngradedAInfinityRightModuleHom.Homotopy.isStrictlyUnital_iff.mpr fun n c l s hl => by
    refine LinearMap.ext fun z => ?_
    have hb : unop (c (Fin.rev (Fin.rev l))) = ιB s := by rw [Fin.rev_rev, hl, unop_op]
    rw [typeAABarTensorHomotopy_map_apply, typeAABoxHomotopyMap_def,
      ((isStrictlyUnital_normalizedBarHomotopy hMm hd).matrix X).twistedLeftMap_eq_zero N.coeff
        (l := Fin.rev l) hb]
    simp

end TypeDStructure

end TauCeti

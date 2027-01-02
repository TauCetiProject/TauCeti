/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.BarResolution.Functoriality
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

The equivalence is natural in `M`. A strictly unital morphism `f : M → M'` of type `AA` bimodules
induces the morphism `f ⊠_I N` of box tensor products and the morphism `Bar f ⊗ 1` of bar tensor
products (`TauCeti.TypeDStructure.typeAABarTensorModuleHom`), functorially, and
`(Bar f ⊗ 1) ∘ T = T' ∘ (f ⊠_I N)`. When `1` is a strict unit of `M'` acting as the identity, `U`
and `U'` commute with the induced morphisms up to homotopy.

## Main definitions

* `TauCeti.TypeDStructure.typeAABarTensorModule`: the `A∞` module `Bar M ⊗_A (A ⊠ N)` over `Bᵐᵒᵖ`.
* `TauCeti.TypeDStructure.typeAABoxTensorToBarTensor`,
  `TauCeti.TypeDStructure.barTensorToTypeAABoxTensor`: the morphisms `T` and `U`.
* `TauCeti.TypeDStructure.typeAABarTensorHomotopy`: the homotopy between `T ∘ U` and the identity.
* `TauCeti.TypeDStructure.typeAABarTensorModuleHom`: the morphism `Bar f ⊗ 1`.
* `TauCeti.TypeDStructure.barTensorToTypeAABoxTensorNaturalityHomotopy`: the homotopy between
  `(f ⊠_I N) ∘ U` and `U' ∘ (Bar f ⊗ 1)`.

## Main results

* `TauCeti.TypeDStructure.typeAABarTensorModule_act_zero`: the operation `m₁` is the differential of
  the bar tensor product of the underlying right module of `M` with `N`.
* `TauCeti.TypeDStructure.barTensorToTypeAABoxTensor_comp_typeAABoxTensorToBarTensor`: `U ∘ T` is
  the identity.
* `TauCeti.TypeDStructure.isStrictlyUnital_typeAABoxTensorToBarTensor`,
  `TauCeti.TypeDStructure.isStrictlyUnital_barTensorToTypeAABoxTensor` and
  `TauCeti.TypeDStructure.isStrictlyUnital_typeAABarTensorHomotopy`: the equivalence is strictly
  unital for the units of `B`.
* `TauCeti.TypeDStructure.typeAABarTensorModuleHom_id` and
  `TauCeti.TypeDStructure.typeAABarTensorModuleHom_comp`: the bar tensor product with `N` is
  functorial in the type `AA` bimodule.
* `TauCeti.TypeDStructure.typeAABarTensorModuleHom_comp_typeAABoxTensorToBarTensor`: the comparison
  `T` is natural in the type `AA` bimodule.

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

/-! ### Functoriality of the bar tensor product in the type `AA` bimodule -/

section Functoriality

open UngradedAInfinityBimoduleHom

variable {M' M'' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']
  {Mm' : UngradedAInfinityBimodule dB dA M'} {Mm'' : UngradedAInfinityBimodule dB dA M''}
  (hMm' : Mm'.IsStrictlyUnital ιB ι) (hMm'' : Mm''.IsStrictlyUnital ιB ι)
  {f : UngradedAInfinityBimoduleHom Mm Mm'} (hf : f.IsStrictlyUnital ιB ι)

/-- **The morphism `Bar f ⊗ 1 : Bar M ⊗_A (A ⊠ N) → Bar M' ⊗_A (A ⊠ N)`** of bar tensor products
induced by a strictly unital morphism `f : M → M'` of type `AA` bimodules, through the morphism
`Bar f` of normalized bar resolutions
(`TauCeti.UngradedAInfinityBimoduleHom.normalizedBarMap`). -/
noncomputable def typeAABarTensorModuleHom :
    UngradedAInfinityRightModuleHom (N.typeAABarTensorModule hMm hd hι)
      (N.typeAABarTensorModule hMm' hd hι) :=
  balancedRTensor (isRightDG_normalizedBarResolution hMm hd)
    (isRightDG_normalizedBarResolution hMm' hd) (N.inducedDifferential_smul hd hι)
    (N.inducedDifferential_inducedDifferential hd hι)
    (normalizedBarMap_map_add_one_right hMm hMm' hd hf)

/-- The components of `Bar f ⊗ 1` on pure tensors:
`(Bar f ⊗ 1)_{n+1}(z ⊗ ψ, c₁, …, cₙ) = (Bar f)_{n,1,0}(unop cₙ, …, unop c₁, z) ⊗ ψ`. -/
@[simp]
theorem typeAABarTensorModuleHom_map_tmul (n : ℕ) (c : Fin n → Bᵐᵒᵖ)
    (z : Mm.toRightModule.NormalizedBarCarrier ι) (ψ : N.inducedModule) :
    (N.typeAABarTensorModuleHom hMm hd hι hMm' hf).map n c (BalancedTensorProduct.tmul R A z ψ) =
      BalancedTensorProduct.tmul R A ((normalizedBarMap hMm hMm' hd hf).map n 0
        (fun l => unop (c (Fin.rev l))) Fin.elim0 z) ψ :=
  balancedRTensor_map_tmul ..

/-- The identity morphism induces the identity of the bar tensor product. -/
@[simp]
theorem typeAABarTensorModuleHom_id
    (h : (UngradedAInfinityBimoduleHom.id Mm).IsStrictlyUnital ιB ι) :
    N.typeAABarTensorModuleHom hMm hd hι hMm h = .id (N.typeAABarTensorModule hMm hd hι) := by
  simp only [typeAABarTensorModuleHom, normalizedBarMap_id, balancedRTensor_id]

/-- The morphism of bar tensor products induced by a composite is the composite of the induced
morphisms. -/
theorem typeAABarTensorModuleHom_comp {g : UngradedAInfinityBimoduleHom Mm' Mm''}
    (hg : g.IsStrictlyUnital ιB ι) :
    N.typeAABarTensorModuleHom hMm hd hι hMm'' (hg.comp hf) =
      (N.typeAABarTensorModuleHom hMm' hd hι hMm'' hg).comp
        (N.typeAABarTensorModuleHom hMm hd hι hMm' hf) := by
  simp only [typeAABarTensorModuleHom, normalizedBarMap_comp hMm hMm' hMm'' hd hf hg]
  exact balancedRTensor_comp ..

/-- The morphism `Bar f ⊗ 1` is strictly unital for the units of `B`. -/
theorem isStrictlyUnital_typeAABarTensorModuleHom :
    (N.typeAABarTensorModuleHom hMm hd hι hMm' hf).IsStrictlyUnital fun s => op (ιB s) :=
  (isStrictlyUnital_normalizedBarMap hMm hMm' hd hf ι).balancedRTensor ..

end Functoriality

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

/-! ### Naturality in the type `AA` bimodule -/

section Naturality

open UngradedAInfinityBimoduleHom

variable {M' : Type*} [AddCommGroup M'] [Module R M'] {Mm' : UngradedAInfinityBimodule dB dA M'}
  (hMm' : Mm'.IsStrictlyUnital ιB ι) {f : UngradedAInfinityBimoduleHom Mm Mm'}
  (hf : f.IsStrictlyUnital ιB ι)

/-- **The comparison `T : M ⊗_I N → Bar M ⊗_A (A ⊠ N)` is natural in the type `AA` bimodule**: for
a strictly unital morphism `f : M → M'`, `(Bar f ⊗ 1) ∘ T = T' ∘ (f ⊠_I N)` as morphisms of `A∞`
modules over `Bᵐᵒᵖ`. -/
theorem typeAABarTensorModuleHom_comp_typeAABoxTensorToBarTensor :
    (N.typeAABarTensorModuleHom hMm hd hι hMm' hf).comp
        (typeAABoxTensorToBarTensor hMm hd hι hN hidem) =
      (typeAABoxTensorToBarTensor hMm' hd hι hN hidem).comp
        (N.typeAABoxTensorModuleHom f (.inl hN) (.inl hN) (.inl hN) hMm hMm' hι hf) := by
  rw [typeAABoxTensorToBarTensor, typeAABoxTensorToBarTensor, typeAABarTensorModuleHom,
    ← UngradedAInfinityRightModuleHom.comp_assoc,
    N.balancedRTensor_comp_typeAABoxTensorToBalancedTensor (h' := .inl hN)
      (hQu' := isStrictlyUnital_normalizedBarResolution hMm' hd ι)
      (hfu := isStrictlyUnital_normalizedBarMap hMm hMm' hd hf ι),
    UngradedAInfinityRightModuleHom.comp_assoc, UngradedAInfinityRightModuleHom.comp_assoc,
    ← typeAABoxTensorModuleHom_comp (hgf := .inl hN),
    ← typeAABoxTensorModuleHom_comp (hgf := .inl hN)]
  simp only [normalizedBarMap_comp_normalizedBarSection]

/-- **The comparison `U : Bar M ⊗_A (A ⊠ N) → M ⊗_I N` is natural in the type `AA` bimodule up to
homotopy**: for a strictly unital morphism `f : M → M'`, `(f ⊠_I N) ∘ U` is homotopic to
`U' ∘ (Bar f ⊗ 1)`, when `1` is a strict unit of `M'` for the right action and acts on `M'` as the
identity. Since `U' ∘ T'` is the identity and `T` is natural, `(f ⊠_I N) ∘ U` is
`U' ∘ (Bar f ⊗ 1) ∘ (T ∘ U)`, and the homotopy is that between `T ∘ U` and the identity followed by
`U' ∘ (Bar f ⊗ 1)`. -/
noncomputable def barTensorToTypeAABoxTensorNaturalityHomotopy
    (hu : Mm'.IsStrictlyUnital ιB fun _ : Unit => (1 : A))
    (hone : ∀ m, Mm'.act 0 1 Fin.elim0 (fun _ => 1) m = m) :
    UngradedAInfinityRightModuleHom.Homotopy
      ((N.typeAABoxTensorModuleHom f (.inl hN) (.inl hN) (.inl hN) hMm hMm' hι hf).comp
        (barTensorToTypeAABoxTensor hMm hd hι hN hidem))
      ((barTensorToTypeAABoxTensor hMm' hd hι hN hidem).comp
        (N.typeAABarTensorModuleHom hMm hd hι hMm' hf)) :=
  ((UngradedAInfinityRightModuleHom.Homotopy.ofEq (by
      rw [← UngradedAInfinityRightModuleHom.comp_assoc (typeAABoxTensorToBarTensor ..),
        UngradedAInfinityRightModuleHom.comp_assoc (N.typeAABarTensorModuleHom ..),
        typeAABarTensorModuleHom_comp_typeAABoxTensorToBarTensor,
        ← UngradedAInfinityRightModuleHom.comp_assoc (typeAABoxTensorToBarTensor ..),
        barTensorToTypeAABoxTensor_comp_typeAABoxTensorToBarTensor hMm' hd hι hN hidem hu hone,
        UngradedAInfinityRightModuleHom.id_comp])).trans
    ((typeAABarTensorHomotopy hMm hd hι hN hidem).compRight
      ((barTensorToTypeAABoxTensor hMm' hd hι hN hidem).comp
        (N.typeAABarTensorModuleHom hMm hd hι hMm' hf)))).trans
    (.ofEq (UngradedAInfinityRightModuleHom.comp_id _))

/-- The components of the homotopy between `(f ⊠_I N) ∘ U` and `U' ∘ (Bar f ⊗ 1)` are the composite
terms of `U' ∘ (Bar f ⊗ 1)` after the homotopy between `T ∘ U` and the identity. -/
theorem barTensorToTypeAABoxTensorNaturalityHomotopy_map
    (hu : Mm'.IsStrictlyUnital ιB fun _ : Unit => (1 : A))
    (hone : ∀ m, Mm'.act 0 1 Fin.elim0 (fun _ => 1) m = m) :
    (barTensorToTypeAABoxTensorNaturalityHomotopy hMm hd hι hN hidem hMm' hf hu hone).map =
      UngradedAInfinityRightModuleHom.compMap
        ((barTensorToTypeAABoxTensor hMm' hd hι hN hidem).comp
          (N.typeAABarTensorModuleHom hMm hd hι hMm' hf)).map
        (typeAABarTensorHomotopy hMm hd hι hN hidem).map := by
  funext n
  simp only [barTensorToTypeAABoxTensorNaturalityHomotopy,
    UngradedAInfinityRightModuleHom.Homotopy.trans_map,
    UngradedAInfinityRightModuleHom.Homotopy.ofEq_map, Pi.zero_apply, zero_add, add_zero,
    UngradedAInfinityRightModuleHom.Homotopy.compRight_map]

/-- The homotopy between `(f ⊠_I N) ∘ U` and `U' ∘ (Bar f ⊗ 1)` is strictly unital for the units of
`B`. -/
theorem isStrictlyUnital_barTensorToTypeAABoxTensorNaturalityHomotopy
    (hu : Mm'.IsStrictlyUnital ιB fun _ : Unit => (1 : A))
    (hone : ∀ m, Mm'.act 0 1 Fin.elim0 (fun _ => 1) m = m) :
    (barTensorToTypeAABoxTensorNaturalityHomotopy hMm hd hι hN hidem hMm' hf hu
      hone).IsStrictlyUnital fun s => op (ιB s) := by
  have h := (isStrictlyUnital_typeAABarTensorHomotopy hMm hd hι hN hidem).compRight
    ((isStrictlyUnital_barTensorToTypeAABoxTensor hMm' hd hι hN hidem).comp
      (N.isStrictlyUnital_typeAABarTensorModuleHom hMm hd hι hMm' hf))
  rw [UngradedAInfinityRightModuleHom.Homotopy.isStrictlyUnital_iff] at h ⊢
  rwa [barTensorToTypeAABoxTensorNaturalityHomotopy_map,
    ← UngradedAInfinityRightModuleHom.Homotopy.compRight_map]

end Naturality

end TypeDStructure

end TauCeti

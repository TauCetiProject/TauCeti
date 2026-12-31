/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeA.BarTensor
public import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA.Tensor.BalancedTensor
public import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA.Tensor.BarResolution

/-!
# The box tensor product with a type `DA` bimodule computes the bar tensor product

Let `(A, dA)` and `(B, dB)` be differential algebras over a ring of characteristic two, with
idempotent cycles `ιB s` in `B`. Let `P = ^B P_A` be a left bounded type `DA` bimodule and `M` a
strictly unital type `A` module over `B`, with no bound on its operations. The **bar tensor
product** of `M` and `P` is the ordinary tensor product over `B`

`Bar M ⊗_B (B ⊠ P)`

of the normalized bar resolution of `M`, a differential right `B`-module, with the bimodule `B ⊠ P`
induced by `P` (`TauCeti.TypeDAStructure.inducedModule`). It is an `A∞` right module over `A`
(`TauCeti.TypeDAStructure.barTensorModule`). This file compares it with the box tensor product over
the idempotents: when `1` is a strict unit of `M` acting as the identity,

`M ⊠_I P ≃ Bar M ⊗_B (B ⊠ P)`

are homotopy equivalent `A∞` modules over `A`, not only complexes with isomorphic homology.

The equivalence `T : M ⊠_I P → Bar M ⊗_B (B ⊠ P)` is the morphism induced by the section
`M → Bar M` followed by the strict isomorphism `Bar M ⊠_I P ≅ Bar M ⊗_B (B ⊠ P)` for the
differential module `Bar M`, and its inverse `U` is the inverse isomorphism followed by the morphism
induced by the augmentation `Bar M → M`. Then `U ∘ T` is the identity
(`TauCeti.TypeDAStructure.barTensorToTypeABoxTensor_comp_typeABoxTensorToBarTensor`), and, with no
condition on `1`, `T ∘ U` is homotopic to the identity
(`TauCeti.TypeDAStructure.barTensorHomotopy`). The equivalence is strictly natural in `M` for the
maps of bar resolutions induced by strictly unital morphisms
(`TauCeti.TypeDAStructure.balancedRTensor_normalizedBarMap_comp_typeABoxTensorToBarTensor`).

For a type `D` structure in place of `P`, the corresponding comparison is the isomorphism of
homologies `TauCeti.TypeDStructure.typeABoxTensorHomologyEquivBarTensor`. The operation `m₁` of the
bar tensor product of `M` and `P` is the differential of the bar tensor product of `M` with the type
`D` structure underlying `P` (`TauCeti.TypeDAStructure.barTensorModule_act_zero`).

## Main definitions

* `TauCeti.TypeDAStructure.barTensorModule`: the `A∞` module `Bar M ⊗_B (B ⊠ P)` over `A`.
* `TauCeti.TypeDAStructure.typeABoxTensorToBarTensor`,
  `TauCeti.TypeDAStructure.barTensorToTypeABoxTensor`: the morphisms `T` and `U`.
* `TauCeti.TypeDAStructure.barTensorHomotopy`: the homotopy between `T ∘ U` and the identity.

## Main results

* `TauCeti.TypeDAStructure.barTensorToTypeABoxTensor_comp_typeABoxTensorToBarTensor`: `U ∘ T` is
  the identity.
* `TauCeti.TypeDAStructure.balancedRTensor_normalizedBarMap_comp_typeABoxTensorToBarTensor`: `T` is
  natural in the type `A` module.
* `TauCeti.TypeDAStructure.isStrictlyUnital_typeABoxTensorToBarTensor`,
  `TauCeti.TypeDAStructure.isStrictlyUnital_barTensorToTypeABoxTensor` and
  `TauCeti.TypeDAStructure.isStrictlyUnital_barTensorHomotopy`: the equivalence is strictly unital
  for the idempotents of `A` when `P` is.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products under one-sided boundedness, and their comparison with the `A∞` tensor
  product).
-/

public section

namespace TauCeti

open UngradedAInfinityRightModule

namespace TypeDAStructure

variable {R A B : Type*} [CommRing R] [CharP R 2] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ιB : S → B} {Y : Type*} [Fintype Y]
  {P : TypeDAStructure dA dB ιB Y} {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] {Mm : UngradedAInfinityRightModule dB M} {Mm' : UngradedAInfinityRightModule dB M'}

section BarTensorModule

variable (P Mm) (hdB : IsUngradedDGAlgebra dB) (hdι : ∀ s, dB (ιB s) = 0)

/-- The **bar tensor product `Bar M ⊗_B (B ⊠ P)`**, as an `A∞` right module over `A`: the tensor
product over `B` of the normalized bar resolution of a type `A` module `M` with the bimodule induced
by a type `DA` bimodule `P`. -/
noncomputable abbrev barTensorModule :
    UngradedAInfinityRightModule dA
      (BalancedTensorProduct R B (Mm.NormalizedBarCarrier ιB) P.toTypeD.inducedModule) :=
  balancedTensor (Mm.isUngradedDGRightModule_normalizedBarDifferential ιB hdB)
    (P.isLeftDG_inducedModule hdB hdι)

/-- The operation `m₁` of the bar tensor product of `M` and `P` is the differential of the bar
tensor product of `M` with the type `D` structure underlying `P`. -/
theorem barTensorModule_act_zero (a : Fin 0 → A) :
    (P.barTensorModule Mm hdB hdι).act 0 a = P.toTypeD.barTensorDifferential Mm hdB hdι :=
  BalancedTensorProduct.hom_ext fun x ψ => by simp [add_comm]

end BarTensorModule

variable [DecidableEq Y] (hP : P.IsLeftBounded) (hdB : IsUngradedDGAlgebra dB)
  (hidem : ∀ s, IsIdempotentElem (ιB s)) (hMu : Mm.IsStrictlyUnital ιB)
  (hMu' : Mm'.IsStrictlyUnital ιB) (hdι : ∀ s, dB (ιB s) = 0)

/-! ### The homotopy equivalence -/

/-- **The comparison morphism `T : M ⊠_I P → Bar M ⊗_B (B ⊠ P)`** of `A∞` modules over `A`, for a
left bounded `P`: the morphism induced by the section `M → Bar M`, followed by the isomorphism
`Bar M ⊠_I P ≅ Bar M ⊗_B (B ⊠ P)`. -/
noncomputable def typeABoxTensorToBarTensor :
    UngradedAInfinityRightModuleHom (P.typeABoxTensorModule hMu hdι (.inl hP))
      (P.barTensorModule Mm hdB hdι) :=
  (P.typeABoxTensorToBalancedTensor (Mm.isUngradedDGRightModule_normalizedBarDifferential ιB hdB)
    hdB hidem hdι (.inl hP)).comp (typeABoxTensorBarSection hP hdB hMu hdι)

/-- The components of the comparison morphism are those induced by the section `s`, read in the
tensor product over `B`: `T_{n+1}(ψ, a) = ∑ y, ((s ⊠ P)_{n+1}(ψ, a)) y ⊗ (1 ⊗ y)`. -/
theorem typeABoxTensorToBarTensor_map_apply (n : ℕ) (a : Fin n → A) (ψ : P.typeABoxTensor Mm) :
    (typeABoxTensorToBarTensor hP hdB hidem hMu hdι).map n a ψ =
      ∑ y, BalancedTensorProduct.tmul R B
        (P.typeABoxMapOfHom (Mm.normalizedBarSection ιB hdB) n a ψ y)
        (P.toTypeD.generator hidem y) := by
  rw [typeABoxTensorToBarTensor, typeABoxTensorToBalancedTensor_comp_map_apply,
    typeABoxTensorEquivBalancedTensor_apply, coe_typeABoxTensorBarSection_map_apply]

/-- **The comparison morphism `U : Bar M ⊗_B (B ⊠ P) → M ⊠_I P`** of `A∞` modules over `A`, for a
left bounded `P`: the isomorphism `Bar M ⊗_B (B ⊠ P) ≅ Bar M ⊠_I P`, followed by the morphism
induced by the augmentation `Bar M → M`. -/
noncomputable def barTensorToTypeABoxTensor :
    UngradedAInfinityRightModuleHom (P.barTensorModule Mm hdB hdι)
      (P.typeABoxTensorModule hMu hdι (.inl hP)) :=
  (typeABoxTensorBarAugmentation hP hdB hMu hdι).comp
    (P.balancedTensorToTypeABoxTensor
      (Mm.isUngradedDGRightModule_normalizedBarDifferential ιB hdB) hdB hidem hdι (.inl hP))

/-- The components of `U` are those induced by the augmentation, on the row vector in `Bar M`
corresponding to an element of the tensor product over `B`. -/
theorem coe_barTensorToTypeABoxTensor_map_apply (n : ℕ) (a : Fin n → A)
    (z : BalancedTensorProduct R B (Mm.NormalizedBarCarrier ιB) P.toTypeD.inducedModule) :
    ((barTensorToTypeABoxTensor hP hdB hidem hMu hdι).map n a z : Y → M) =
      P.typeABoxMapOfHom (normalizedBarAugmentation hdB hMu) n a
        ((P.typeABoxTensorEquivBalancedTensor
          (Mm.isUngradedDGRightModule_normalizedBarDifferential ιB hdB) hidem).symm z) := by
  rw [barTensorToTypeABoxTensor, comp_balancedTensorToTypeABoxTensor_map_apply,
    coe_typeABoxTensorBarAugmentation_map_apply]

/-- **The composite `M ⊠_I P → Bar M ⊗_B (B ⊠ P) → M ⊠_I P` is the identity** when `1` is a strict
unit of `M` and acts on `M` as the identity. The first condition holds when `1` lies in the span of
the idempotents `ιB s`
(`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.of_forall_mem_span`). -/
theorem barTensorToTypeABoxTensor_comp_typeABoxTensorToBarTensor
    (hu : Mm.IsStrictlyUnital fun _ : Unit => (1 : B)) (hone : ∀ m, Mm.act 1 (fun _ => 1) m = m) :
    (barTensorToTypeABoxTensor hP hdB hidem hMu hdι).comp
        (typeABoxTensorToBarTensor hP hdB hidem hMu hdι) =
      .id (P.typeABoxTensorModule hMu hdι (.inl hP)) := by
  rw [barTensorToTypeABoxTensor, typeABoxTensorToBarTensor,
    UngradedAInfinityRightModuleHom.comp_assoc, ← UngradedAInfinityRightModuleHom.comp_assoc _ _
      (P.balancedTensorToTypeABoxTensor _ hdB hidem hdι _),
    balancedTensorToTypeABoxTensor_comp_typeABoxTensorToBalancedTensor,
    UngradedAInfinityRightModuleHom.id_comp,
    typeABoxTensorBarAugmentation_comp_typeABoxTensorBarSection hP hdB hMu hdι hu hone]

/-- **The composite `Bar M ⊗_B (B ⊠ P) → M ⊠_I P → Bar M ⊗_B (B ⊠ P)` is homotopic to the
identity**, through the homotopy of the normalized bar resolution
(`TauCeti.TypeDAStructure.typeABoxTensorBarHomotopy`), conjugated by the isomorphism
`Bar M ⊠_I P ≅ Bar M ⊗_B (B ⊠ P)`. -/
noncomputable def barTensorHomotopy :
    UngradedAInfinityRightModuleHom.Homotopy
      ((typeABoxTensorToBarTensor hP hdB hidem hMu hdι).comp
        (barTensorToTypeABoxTensor hP hdB hidem hMu hdι))
      (.id (P.barTensorModule Mm hdB hdι)) :=
  have hN := Mm.isUngradedDGRightModule_normalizedBarDifferential ιB hdB
  ((UngradedAInfinityRightModuleHom.Homotopy.ofEq (by
      simp only [typeABoxTensorToBarTensor, barTensorToTypeABoxTensor,
        UngradedAInfinityRightModuleHom.comp_assoc])).trans
    (((typeABoxTensorBarHomotopy hP hdB hMu hdι).compLeft
      (P.balancedTensorToTypeABoxTensor hN hdB hidem hdι (.inl hP))).compRight
        (P.typeABoxTensorToBalancedTensor hN hdB hidem hdι (.inl hP)))).trans
    (.ofEq (by rw [UngradedAInfinityRightModuleHom.id_comp,
      typeABoxTensorToBalancedTensor_comp_balancedTensorToTypeABoxTensor]))

/-- The components of the homotopy between `T ∘ U` and the identity are those of
`TauCeti.TypeDAStructure.typeABoxTensorBarHomotopy`, conjugated by the isomorphism
`Bar M ⊠_I P ≅ Bar M ⊗_B (B ⊠ P)`. -/
theorem barTensorHomotopy_map_apply (n : ℕ) (a : Fin n → A)
    (z : BalancedTensorProduct R B (Mm.NormalizedBarCarrier ιB) P.toTypeD.inducedModule) :
    (barTensorHomotopy hP hdB hidem hMu hdι).map n a z =
      P.typeABoxTensorEquivBalancedTensor
        (Mm.isUngradedDGRightModule_normalizedBarDifferential ιB hdB) hidem
        ((typeABoxTensorBarHomotopy hP hdB hMu hdι).map n a
          ((P.typeABoxTensorEquivBalancedTensor
            (Mm.isUngradedDGRightModule_normalizedBarDifferential ιB hdB) hidem).symm z)) := by
  simp only [barTensorHomotopy, UngradedAInfinityRightModuleHom.Homotopy.trans_map,
    UngradedAInfinityRightModuleHom.Homotopy.ofEq_map, Pi.zero_apply, zero_add, add_zero]
  rw [UngradedAInfinityRightModuleHom.Homotopy.compRight_map,
    UngradedAInfinityRightModuleHom.compMap_apply_of_map_add_one_eq_zero_left _ _
      (P.typeABoxTensorToBalancedTensor_map_add_one _ hdB hidem hdι _),
    typeABoxTensorToBalancedTensor_map_zero, UngradedAInfinityRightModuleHom.Homotopy.compLeft_map,
    UngradedAInfinityRightModuleHom.compMap_apply_of_map_add_one_eq_zero_right _ _
      (P.balancedTensorToTypeABoxTensor_map_add_one _ hdB hidem hdι _),
    balancedTensorToTypeABoxTensor_map_zero]

/-! ### Strict units -/

section StrictUnit

variable {T : Type*} [DecidableEq T] {ιA : T → A} {idemA : Y → T}

/-- The bar tensor product is strictly unital for the idempotents of `A` when `P` is. -/
theorem isStrictlyUnital_barTensorModule (hPu : P.IsStrictlyUnital ιA idemA) :
    (P.barTensorModule Mm hdB hdι).IsStrictlyUnital ιA :=
  (P.isStrictlyUnital_inducedModule hdB hdι hPu).balancedTensor _ _

/-- The comparison morphism `M ⊠_I P → Bar M ⊗_B (B ⊠ P)` is strictly unital for the idempotents of
`A` when `P` is. -/
theorem isStrictlyUnital_typeABoxTensorToBarTensor (hPu : P.IsStrictlyUnital ιA idemA) :
    (typeABoxTensorToBarTensor hP hdB hidem hMu hdι).IsStrictlyUnital ιA :=
  (UngradedAInfinityRightModuleHom.isStrictlyUnital_of_map_add_one_eq_zero
    (P.typeABoxTensorToBalancedTensor_map_add_one _ hdB hidem hdι _)).comp
    (isStrictlyUnital_typeABoxTensorBarSection hP hdB hMu hdι hPu)

/-- The comparison morphism `Bar M ⊗_B (B ⊠ P) → M ⊠_I P` is strictly unital for the idempotents of
`A` when `P` is. -/
theorem isStrictlyUnital_barTensorToTypeABoxTensor (hPu : P.IsStrictlyUnital ιA idemA) :
    (barTensorToTypeABoxTensor hP hdB hidem hMu hdι).IsStrictlyUnital ιA :=
  (isStrictlyUnital_typeABoxTensorBarAugmentation hP hdB hMu hdι hPu).comp
    (UngradedAInfinityRightModuleHom.isStrictlyUnital_of_map_add_one_eq_zero
      (P.balancedTensorToTypeABoxTensor_map_add_one _ hdB hidem hdι _))

/-- The homotopy between `Bar M ⊗_B (B ⊠ P) → M ⊠_I P → Bar M ⊗_B (B ⊠ P)` and the identity is
strictly unital for the idempotents of `A` when `P` is. -/
theorem isStrictlyUnital_barTensorHomotopy (hPu : P.IsStrictlyUnital ιA idemA) :
    (barTensorHomotopy hP hdB hidem hMu hdι).IsStrictlyUnital ιA :=
  UngradedAInfinityRightModuleHom.Homotopy.isStrictlyUnital_iff.mpr fun n a i t hi => by
    refine LinearMap.ext fun z => ?_
    rw [barTensorHomotopy_map_apply,
      (isStrictlyUnital_typeABoxTensorBarHomotopy hP hdB hMu hdι hPu).map_eq_zero hi]
    simp

end StrictUnit

/-! ### Naturality in the type `A` module -/

/-- **The comparison `M ⊠_I P → Bar M ⊗_B (B ⊠ P)` is natural in the type `A` module**: for a
strictly unital morphism `f` from `M` to `M'`, with induced map `Bar f` of normalized bar
resolutions, `(Bar f ⊗ 1) ∘ T = T' ∘ (f ⊠_I P)`. -/
theorem balancedRTensor_normalizedBarMap_comp_typeABoxTensorToBarTensor
    {f : UngradedAInfinityRightModuleHom Mm Mm'} (hf : f.IsStrictlyUnital ιB) :
    (UngradedAInfinityRightModuleHom.balancedRTensor
        (Mm.isUngradedDGRightModule_normalizedBarDifferential ιB hdB)
        (Mm'.isUngradedDGRightModule_normalizedBarDifferential ιB hdB)
        (P.isLeftDG_inducedModule hdB hdι) (f.normalizedBarMap hf)
        (UngradedAInfinityRightModuleHom.normalizedBarMap_normalizedBarDifferential hf hdB)).comp
          (typeABoxTensorToBarTensor hP hdB hidem hMu hdι) =
      (typeABoxTensorToBarTensor hP hdB hidem hMu' hdι).comp
        (P.typeABoxTensorHom f hMu hMu' hdι hf (.inl hP) (.inl hP) (.inl hP)) := by
  rw [typeABoxTensorToBarTensor, typeABoxTensorToBarTensor,
    ← UngradedAInfinityRightModuleHom.comp_assoc,
    P.balancedRTensor_comp_typeABoxTensorToBalancedTensor _ _ hdB hidem hdι (.inl hP) (.inl hP) _ _
      (.inl hP),
    UngradedAInfinityRightModuleHom.comp_assoc, UngradedAInfinityRightModuleHom.comp_assoc,
    typeABoxTensorHom_normalizedBarMap_comp_typeABoxTensorBarSection hP hdB hMu hdι hMu' hf]

end TypeDAStructure

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeA.BalancedTensor
public import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA.Tensor.Hom
public import TauCeti.LowDimTopology.Bordered.TypeDA.InducedModule

/-!
# The box tensor product of a differential module with a type `DA` bimodule

Let `(A, dA)` and `(B, dB)` be differential algebras over a ring of characteristic two, with
idempotent cycles `ιB s` in `B`, let `(M, dM)` be a differential right `B`-module and `P = ^B P_A` a
type `DA` bimodule. Viewed as an `A∞` module, `M` is a type `A` module, and its box tensor product
over the idempotents `M ⊠_I P` (`TauCeti.TypeDAStructure.typeABoxTensorModule`) is the ordinary
tensor product over `B` of `M` with the bimodule `B ⊠ P` induced by `P`
(`TauCeti.TypeDAStructure.inducedModule`):

`M ⊠_I P ≅ M ⊗_B (B ⊠ P)`, `ψ ↦ ∑ y, ψ y ⊗ (1 ⊗ y)`,

as `A∞` right modules over `A`: the linear equivalence
`TauCeti.TypeDAStructure.typeABoxTensorEquivBalancedTensor` intertwines all the operations
(`TauCeti.TypeDAStructure.typeABoxTensorEquivBalancedTensor_act`), so it and its inverse are strict
morphisms, inverse to each other. No boundedness of `P` is needed, as a differential module has no
operations beyond `m₂`. The identification is natural in `M`
(`TauCeti.TypeDAStructure.balancedRTensor_comp_typeABoxTensorToBalancedTensor`).

As a linear map this is the identification
`TauCeti.TypeDStructure.typeABoxTensorEquivBalancedTensor` for the type `D` structure underlying
`P`, which already identifies the operations `m₁`.

## Main definitions

* `TauCeti.TypeDAStructure.typeABoxTensorEquivBalancedTensor`: the equivalence
  `M ⊠_I P ≃ M ⊗_B (B ⊠ P)`.
* `TauCeti.TypeDAStructure.typeABoxTensorToBalancedTensor`,
  `TauCeti.TypeDAStructure.balancedTensorToTypeABoxTensor`: the equivalence and its inverse as
  strict morphisms of `A∞` modules.

## Main results

* `TauCeti.TypeDAStructure.typeABoxTensorEquivBalancedTensor_act`: the equivalence intertwines the
  operations.
* `TauCeti.TypeDAStructure.balancedRTensor_comp_typeABoxTensorToBalancedTensor`: naturality in the
  differential module.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2
  (box tensor products with type `DA` bimodules as models of derived tensor products).
-/

public section

open MulOpposite

namespace TauCeti

open UngradedAInfinityRightModule

namespace TypeDAStructure

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ιB : S → B} {Y : Type*} [Fintype Y]
  (P : TypeDAStructure dA dB ιB Y)

/-- The row vectors of `M ⊠_I P` are those of the box tensor product of `M` with the type `D`
structure underlying `P`. -/
theorem typeABoxTensor_eq_toTypeD {M : Type*} [AddCommGroup M] [Module R M]
    (Mm : UngradedAInfinityRightModule dB M) :
    P.typeABoxTensor Mm = P.toTypeD.typeABoxTensor Mm := by
  ext ψ
  rw [mem_typeABoxTensor_iff, TypeDStructure.mem_typeABoxTensor_iff, toTypeD_idem]

variable [CharP R 2] {M M' : Type*} [AddCommGroup M] [Module R M] [Module Bᵐᵒᵖ M]
  [SMulCommClass R Bᵐᵒᵖ M] [IsScalarTower R Bᵐᵒᵖ M] [AddCommGroup M'] [Module R M']
  [Module Bᵐᵒᵖ M'] [SMulCommClass R Bᵐᵒᵖ M'] [IsScalarTower R Bᵐᵒᵖ M'] {dM : M →ₗ[R] M}
  {dM' : M' →ₗ[R] M'} (hM : IsUngradedDGRightModule dB dM) (hM' : IsUngradedDGRightModule dB dM')

/-! ### The identification -/

/-- For a differential module `M`, viewed as a type `A` module, the box tensor product `M ⊠_I P` is
the tensor product over `B` of `M` with the bimodule `B ⊠ P`, when the `ιB s` are idempotents:
`ψ ↦ ∑ y, ψ y ⊗ (1 ⊗ y)`, with inverse `m ⊗ ψ ↦ (y ↦ m * ψ y)`. -/
noncomputable def typeABoxTensorEquivBalancedTensor (hidem : ∀ s, IsIdempotentElem (ιB s)) :
    P.typeABoxTensor hM.toUngradedAInfinityRightModule ≃ₗ[R]
      BalancedTensorProduct R B M P.toTypeD.inducedModule :=
  LinearEquiv.ofEq _ _ (P.typeABoxTensor_eq_toTypeD _) ≪≫ₗ
    P.toTypeD.typeABoxTensorEquivBalancedTensor hM hidem

/-- The identification sends a row vector `ψ` to `∑ y, ψ y ⊗ (1 ⊗ y)`. -/
theorem typeABoxTensorEquivBalancedTensor_apply [DecidableEq Y]
    (hidem : ∀ s, IsIdempotentElem (ιB s))
    (ψ : P.typeABoxTensor hM.toUngradedAInfinityRightModule) :
    P.typeABoxTensorEquivBalancedTensor hM hidem ψ =
      ∑ y, BalancedTensorProduct.tmul R B ((ψ : Y → M) y) (P.toTypeD.generator hidem y) := by
  rw [typeABoxTensorEquivBalancedTensor, LinearEquiv.trans_apply,
    TypeDStructure.typeABoxTensorEquivBalancedTensor_apply, LinearEquiv.coe_ofEq_apply]

/-- The inverse of the identification on pure tensors, `m ⊗ ψ ↦ (y ↦ m * ψ y)`. -/
@[simp]
theorem coe_typeABoxTensorEquivBalancedTensor_symm_tmul (hidem : ∀ s, IsIdempotentElem (ιB s))
    (m : M) (ψ : P.toTypeD.inducedModule) :
    ((P.typeABoxTensorEquivBalancedTensor hM hidem).symm (BalancedTensorProduct.tmul R B m ψ) :
        Y → M) = fun y => op ((ψ : Y → B) y) • m := by
  rw [typeABoxTensorEquivBalancedTensor, LinearEquiv.symm_trans_apply, LinearEquiv.ofEq_symm,
    LinearEquiv.coe_ofEq_apply, TypeDStructure.coe_typeABoxTensorEquivBalancedTensor_symm_tmul]

variable [DecidableEq Y] (hdB : IsUngradedDGAlgebra dB) (hidem : ∀ s, IsIdempotentElem (ιB s))
  (hdι : ∀ s, dB (ιB s) = 0)
  (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → hM.toUngradedAInfinityRightModule.act k = 0)
  (h' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → hM'.toUngradedAInfinityRightModule.act k = 0)

/-- For a differential module `M`, the operations of `M ⊠_I P` are those of
`TauCeti.TypeDAStructure.boxModule`: `m₁ ψ = dM ψ + ψ ⬝ δ₀` and `m_{n+1}(ψ, a) = ψ ⬝ δₙ(a)`. -/
theorem coe_typeABoxTensorModule_toUngradedAInfinityRightModule_act_apply (n : ℕ) (a : Fin n → A)
    (ψ : P.typeABoxTensor hM.toUngradedAInfinityRightModule) :
    ((P.typeABoxTensorModule (hM.isStrictlyUnital_toUngradedAInfinityRightModule ιB) hdι h).act
        n a ψ : Y → M) = (P.boxModule hM).act n a ψ := by
  rw [coe_typeABoxTensorModule_act_apply, ← typeABoxModule_toUngradedAInfinityRightModule,
    typeABoxModule_act]

/-- The inverse of the identification intertwines the operations of `M ⊗_B (B ⊠ P)` and
`M ⊠_I P`. -/
theorem typeABoxTensorEquivBalancedTensor_symm_act (n : ℕ) (a : Fin n → A)
    (z : BalancedTensorProduct R B M P.toTypeD.inducedModule) :
    (P.typeABoxTensorEquivBalancedTensor hM hidem).symm
        ((balancedTensor hM (P.isLeftDG_inducedModule hdB hdι)).act n a z) =
      (P.typeABoxTensorModule (hM.isStrictlyUnital_toUngradedAInfinityRightModule ιB) hdι h).act n a
        ((P.typeABoxTensorEquivBalancedTensor hM hidem).symm z) := by
  induction z using BalancedTensorProduct.induction_on with
  | ha z z' hz hz' => simp only [map_add, hz, hz']
  | ht m ψ =>
    refine Subtype.ext (funext fun y => ?_)
    rw [coe_typeABoxTensorModule_toUngradedAInfinityRightModule_act_apply, balancedTensor_act_tmul]
    simp only [map_add, apply_ite (P.typeABoxTensorEquivBalancedTensor hM hidem).symm, map_zero,
      Submodule.coe_add, Pi.add_apply, coe_typeABoxTensorEquivBalancedTensor_symm_tmul,
      coe_inducedModule_act_apply, boxModule_act_apply,
      continuationMap_apply (R := R) (M := B) (P.coeff n a),
      continuationMap_apply (R := R) (M := M) (P.coeff n a), op_smul_eq_mul, op_add, add_smul,
      Finset.op_sum, Finset.sum_smul, smul_smul, ← op_mul]
    split_ifs
    · simp only [coe_typeABoxTensorEquivBalancedTensor_symm_tmul, hM.map_smul]
      abel
    · simp

/-- **The identification intertwines the operations** of `M ⊠_I P` and `M ⊗_B (B ⊠ P)`. -/
theorem typeABoxTensorEquivBalancedTensor_act (n : ℕ) (a : Fin n → A)
    (ψ : P.typeABoxTensor hM.toUngradedAInfinityRightModule) :
    P.typeABoxTensorEquivBalancedTensor hM hidem
        ((P.typeABoxTensorModule (hM.isStrictlyUnital_toUngradedAInfinityRightModule ιB) hdι h).act
          n a ψ) =
      (balancedTensor hM (P.isLeftDG_inducedModule hdB hdι)).act n a
        (P.typeABoxTensorEquivBalancedTensor hM hidem ψ) := by
  rw [← LinearEquiv.eq_symm_apply, P.typeABoxTensorEquivBalancedTensor_symm_act hM hdB hidem hdι h,
    LinearEquiv.symm_apply_apply]

/-! ### The identification as a strict isomorphism of `A∞` modules -/

/-- The **strict morphism `M ⊠_I P → M ⊗_B (B ⊠ P)`** of `A∞` modules over `A`, for a differential
module `M`. -/
noncomputable def typeABoxTensorToBalancedTensor :
    UngradedAInfinityRightModuleHom
      (P.typeABoxTensorModule (hM.isStrictlyUnital_toUngradedAInfinityRightModule ιB) hdι h)
      (balancedTensor hM (P.isLeftDG_inducedModule hdB hdι)) :=
  .ofLinearMap _ _ (P.typeABoxTensorEquivBalancedTensor hM hidem).toLinearMap
    (P.typeABoxTensorEquivBalancedTensor_act hM hdB hidem hdι h)

@[simp]
theorem typeABoxTensorToBalancedTensor_map_zero (a : Fin 0 → A)
    (ψ : P.typeABoxTensor hM.toUngradedAInfinityRightModule) :
    (P.typeABoxTensorToBalancedTensor hM hdB hidem hdι h).map 0 a ψ =
      P.typeABoxTensorEquivBalancedTensor hM hidem ψ :=
  UngradedAInfinityRightModuleHom.ofLinearMap_map_zero ..

@[simp]
theorem typeABoxTensorToBalancedTensor_map_add_one (n : ℕ) :
    (P.typeABoxTensorToBalancedTensor hM hdB hidem hdι h).map (n + 1) = 0 :=
  UngradedAInfinityRightModuleHom.ofLinearMap_map_add_one ..

/-- The **strict morphism `M ⊗_B (B ⊠ P) → M ⊠_I P`** of `A∞` modules over `A`, for a differential
module `M`. -/
noncomputable def balancedTensorToTypeABoxTensor :
    UngradedAInfinityRightModuleHom (balancedTensor hM (P.isLeftDG_inducedModule hdB hdι))
      (P.typeABoxTensorModule (hM.isStrictlyUnital_toUngradedAInfinityRightModule ιB) hdι h) :=
  .ofLinearMap _ _ (P.typeABoxTensorEquivBalancedTensor hM hidem).symm.toLinearMap
    (P.typeABoxTensorEquivBalancedTensor_symm_act hM hdB hidem hdι h)

@[simp]
theorem balancedTensorToTypeABoxTensor_map_zero (a : Fin 0 → A)
    (z : BalancedTensorProduct R B M P.toTypeD.inducedModule) :
    (P.balancedTensorToTypeABoxTensor hM hdB hidem hdι h).map 0 a z =
      (P.typeABoxTensorEquivBalancedTensor hM hidem).symm z :=
  UngradedAInfinityRightModuleHom.ofLinearMap_map_zero ..

@[simp]
theorem balancedTensorToTypeABoxTensor_map_add_one (n : ℕ) :
    (P.balancedTensorToTypeABoxTensor hM hdB hidem hdι h).map (n + 1) = 0 :=
  UngradedAInfinityRightModuleHom.ofLinearMap_map_add_one ..

/-- The components of a morphism into `M ⊠_I P` followed by `M ⊠_I P → M ⊗_B (B ⊠ P)` are the images
of its components under the identification. -/
@[simp]
theorem typeABoxTensorToBalancedTensor_comp_map_apply {L : Type*} [AddCommGroup L] [Module R L]
    {Lm : UngradedAInfinityRightModule dA L}
    (f : UngradedAInfinityRightModuleHom Lm
      (P.typeABoxTensorModule (hM.isStrictlyUnital_toUngradedAInfinityRightModule ιB) hdι h))
    (n : ℕ) (a : Fin n → A) (x : L) :
    ((P.typeABoxTensorToBalancedTensor hM hdB hidem hdι h).comp f).map n a x =
      P.typeABoxTensorEquivBalancedTensor hM hidem (f.map n a x) :=
  UngradedAInfinityRightModuleHom.ofLinearMap_comp_map_apply ..

/-- The components of `M ⊗_B (B ⊠ P) → M ⊠_I P` followed by a morphism `f` are those of `f`,
evaluated through the identification. -/
@[simp]
theorem comp_balancedTensorToTypeABoxTensor_map_apply {L : Type*} [AddCommGroup L] [Module R L]
    {Lm : UngradedAInfinityRightModule dA L}
    (f : UngradedAInfinityRightModuleHom
      (P.typeABoxTensorModule (hM.isStrictlyUnital_toUngradedAInfinityRightModule ιB) hdι h) Lm)
    (n : ℕ) (a : Fin n → A) (z : BalancedTensorProduct R B M P.toTypeD.inducedModule) :
    (f.comp (P.balancedTensorToTypeABoxTensor hM hdB hidem hdι h)).map n a z =
      f.map n a ((P.typeABoxTensorEquivBalancedTensor hM hidem).symm z) :=
  UngradedAInfinityRightModuleHom.comp_ofLinearMap_map_apply ..

/-- The composite `M ⊠_I P → M ⊗_B (B ⊠ P) → M ⊠_I P` is the identity. -/
@[simp]
theorem balancedTensorToTypeABoxTensor_comp_typeABoxTensorToBalancedTensor :
    (P.balancedTensorToTypeABoxTensor hM hdB hidem hdι h).comp
        (P.typeABoxTensorToBalancedTensor hM hdB hidem hdι h) = .id _ :=
  UngradedAInfinityRightModuleHom.ofLinearMap_comp_ofLinearMap_eq_id _ _
    (P.typeABoxTensorEquivBalancedTensor hM hidem).symm_apply_apply

/-- The composite `M ⊗_B (B ⊠ P) → M ⊠_I P → M ⊗_B (B ⊠ P)` is the identity. -/
@[simp]
theorem typeABoxTensorToBalancedTensor_comp_balancedTensorToTypeABoxTensor :
    (P.typeABoxTensorToBalancedTensor hM hdB hidem hdι h).comp
        (P.balancedTensorToTypeABoxTensor hM hdB hidem hdι h) = .id _ :=
  UngradedAInfinityRightModuleHom.ofLinearMap_comp_ofLinearMap_eq_id _ _
    (P.typeABoxTensorEquivBalancedTensor hM hidem).apply_symm_apply

/-! ### Naturality in the differential module -/

/-- **The identification `M ⊠_I P ≅ M ⊗_B (B ⊠ P)` is natural in the differential module**: for a
map `f : M → M'` of differential modules, it carries `f ⊠_I P` to `f ⊗ 1`. -/
theorem balancedRTensor_comp_typeABoxTensorToBalancedTensor (f : M →ₗ[Bᵐᵒᵖ] M')
    (hf : ∀ m, f (dM m) = dM' (f m))
    (hf' : P.IsLeftBounded ∨
      ∃ K, ∀ k, K ≤ k → (hM.toUngradedAInfinityRightModuleHom hM' f hf).map k = 0) :
    (UngradedAInfinityRightModuleHom.balancedRTensor hM hM' (P.isLeftDG_inducedModule hdB hdι) f
        hf).comp (P.typeABoxTensorToBalancedTensor hM hdB hidem hdι h) =
      (P.typeABoxTensorToBalancedTensor hM' hdB hidem hdι h').comp
        (P.typeABoxTensorHom (hM.toUngradedAInfinityRightModuleHom hM' f hf)
          (hM.isStrictlyUnital_toUngradedAInfinityRightModule ιB)
          (hM'.isStrictlyUnital_toUngradedAInfinityRightModule ιB) hdι
          (hM.isStrictlyUnital_toUngradedAInfinityRightModuleHom hM' f hf) h h' hf') := by
  ext n a ψ
  have hT := P.typeABoxMapOfHom_apply_of_map_add_one_eq_zero
    (hM.toUngradedAInfinityRightModuleHom_map_add_one hM' f hf) h h' n a ψ
  rw [typeABoxTensorToBalancedTensor_comp_map_apply, typeABoxTensorToBalancedTensor,
    UngradedAInfinityRightModuleHom.comp_ofLinearMap_map_apply]
  simp only [LinearEquiv.coe_toLinearMap, typeABoxTensorEquivBalancedTensor_apply,
    coe_typeABoxTensorHom_map_apply, hT]
  cases n <;> simp

end TypeDAStructure

end TauCeti

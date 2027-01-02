/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.BalancedTensor
public import TauCeti.LowDimTopology.Bordered.TypeA.BalancedTensor
public import TauCeti.LowDimTopology.Bordered.TypeAA.Invariance

/-!
# The box tensor product of a right differential graded type `AA` bimodule

Let `(A, dA)` and `(B, dB)` be differential algebras over a ring of characteristic two, with
idempotent cycles `ι s` in `A`. Let `N` be a type `D` structure over `A` and `Q` a strictly unital
type `AA` bimodule `_B Q_A` whose right structure is that of a differential module
(`TauCeti.UngradedAInfinityBimodule.IsRightDG`). The sums over paths in the box tensor product
`Q ⊗_I N` (`TauCeti.TypeDStructure.typeAABoxTensorModule`) then have at most two terms. The
finiteness hypothesis of that construction, that `N` is bounded or that for each number of left
inputs the operations of `Q` vanish from some number of right inputs on, always holds through its
second alternative (`TauCeti.UngradedAInfinityBimodule.IsRightDG.act_eq_zero`), so `N` need not be
bounded; the statements below accept any proof `h` of it. This file identifies `Q ⊗_I N` with the
ordinary tensor product over `A` of `Q` with the differential left module `A ⊠ N` induced by `N`:

`Q ⊗_I N ≅ Q ⊗_A (A ⊠ N)`,

by a strict isomorphism of `A∞` modules over `Bᵐᵒᵖ`. On the underlying complexes it is the
identification `TauCeti.TypeDStructure.typeABoxTensorEquivBalancedTensor` for the underlying
differential right module of `Q`.

The identification is natural in `Q` for the morphisms `f` of bimodules whose components with a
right input vanish: it carries `f ⊠_I N` to the morphism `f ⊗ 1`
(`TauCeti.UngradedAInfinityBimoduleHom.balancedRTensor`).

## Main definitions

* `TauCeti.TypeDStructure.typeAABoxTensorEquivBalancedTensor`: the identification, a linear
  equivalence.
* `TauCeti.TypeDStructure.typeAABoxTensorToBalancedTensor` and
  `TauCeti.TypeDStructure.balancedTensorToTypeAABoxTensor`: the strict morphisms of `A∞` modules
  over `Bᵐᵒᵖ` given by the identification and its inverse.

## Main results

* `TauCeti.TypeDStructure.typeAABoxTensorEquivBalancedTensor_act`: the identification commutes with
  the operations.
* `TauCeti.TypeDStructure.balancedRTensor_comp_typeAABoxTensorToBalancedTensor`: the identification
  is natural in `Q`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of type `AA` bimodules with type `D` structures).
-/

public section

open Finset MulOpposite

namespace TauCeti

open UngradedAInfinityBimodule (balancedTensor balancedTensor_act_tmul balancedTensor_act_zero)

namespace TypeDStructure

variable {R A B Q : Type*} [CommRing R] [CharP R 2] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup Q] [Module R Q] [Module Aᵐᵒᵖ Q] [IsScalarTower R Aᵐᵒᵖ Q] {dA : A →ₗ[R] A}
  {dB : B →ₗ[R] B} {S T : Type*} {ι : S → A} {ιB : T → B} {X : Type*} [Fintype X]
  (N : TypeDStructure dA ι X) {Qm : UngradedAInfinityBimodule dB dA Q} (hQ : Qm.IsRightDG)

omit [CharP R 2] [IsScalarTower R Aᵐᵒᵖ Q] in
include hQ in
/-- The operations of `Q ⊠ N` with left inputs are those of `Q` applied to the components of a row
vector, when `Q` is right differential graded: only the constant paths contribute. -/
theorem typeAABoxAct_apply_of_isRightDG [DecidableEq X] {i : ℕ} (hi : i ≠ 0) (b : Fin i → B)
    (φ : X → Q) (x : X) : N.typeAABoxAct Qm i b φ x = Qm.act i 0 b Fin.elim0 (φ x) := by
  rw [N.typeAABoxAct_apply_eq_sum_of_act_eq_zero Qm (K := 1)
    (fun n hn => hQ.act_eq_zero (by omega) (by omega)), sum_range_one,
    ← (Equiv.funUnique (Fin 1) X).symm.sum_comp, Fintype.sum_eq_single x fun y hy => by simp [hy]]
  simp [Subsingleton.elim (fun _ : Fin 0 => N.coeff _ _) Fin.elim0]

/-- **The identification `Q ⊗_I N ≃ Q ⊗_A (A ⊠ N)`** for a right differential graded type `AA`
bimodule `Q`, when the `ι s` are idempotents. -/
noncomputable def typeAABoxTensorEquivBalancedTensor (hidem : ∀ s, IsIdempotentElem (ι s)) :
    N.typeABoxTensor Qm.toRightModule ≃ₗ[R] BalancedTensorProduct R A Q N.inducedModule :=
  LinearEquiv.ofEq _ _ (by rw [hQ.toRightModule_eq]) ≪≫ₗ
    N.typeABoxTensorEquivBalancedTensor hQ.isUngradedDGRightModule hidem

/-- The identification sends a row vector `φ` to `∑ x, φ x ⊗ (1 ⊗ x)`. -/
theorem typeAABoxTensorEquivBalancedTensor_apply [DecidableEq X]
    (hidem : ∀ s, IsIdempotentElem (ι s)) (φ : N.typeABoxTensor Qm.toRightModule) :
    N.typeAABoxTensorEquivBalancedTensor hQ hidem φ =
      ∑ x, BalancedTensorProduct.tmul R A ((φ : X → Q) x) (N.generator hidem x) := by
  rw [typeAABoxTensorEquivBalancedTensor, LinearEquiv.trans_apply,
    typeABoxTensorEquivBalancedTensor_apply, LinearEquiv.coe_ofEq_apply]

/-- The inverse of the identification on pure tensors, `q ⊗ ψ ↦ (x ↦ q * ψ x)`. -/
@[simp]
theorem coe_typeAABoxTensorEquivBalancedTensor_symm_tmul (hidem : ∀ s, IsIdempotentElem (ι s))
    (q : Q) (ψ : N.inducedModule) :
    ((N.typeAABoxTensorEquivBalancedTensor hQ hidem).symm (BalancedTensorProduct.tmul R A q ψ) :
        X → Q) = fun x => op ((ψ : X → A) x) • q := by
  rw [typeAABoxTensorEquivBalancedTensor, LinearEquiv.symm_trans_apply, LinearEquiv.ofEq_symm,
    LinearEquiv.coe_ofEq_apply, coe_typeABoxTensorEquivBalancedTensor_symm_tmul]

/-- The inverse of the identification is `TauCeti.TypeDStructure.balancedTensorEquiv` on
underlying row vectors. -/
theorem coe_typeAABoxTensorEquivBalancedTensor_symm (hidem : ∀ s, IsIdempotentElem (ι s))
    (z : BalancedTensorProduct R A Q N.inducedModule) :
    ((N.typeAABoxTensorEquivBalancedTensor hQ hidem).symm z : X → Q) =
      balancedTensorEquiv N Q hidem z := by
  rw [typeAABoxTensorEquivBalancedTensor, LinearEquiv.symm_trans_apply, LinearEquiv.ofEq_symm,
    LinearEquiv.coe_ofEq_apply, coe_typeABoxTensorEquivBalancedTensor_symm]

variable [DecidableEq X] (hQu : Qm.IsStrictlyUnital ιB ι) (hd : IsUngradedDGAlgebra dA)
  (hidem : ∀ s, IsIdempotentElem (ι s)) (hι : ∀ s, dA (ι s) = 0)
  (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Qm.act i n = 0)

/-- **The identification `Q ⊗_I N ≅ Q ⊗_A (A ⊠ N)` commutes with all the operations** of `A∞`
modules over `Bᵐᵒᵖ`. -/
theorem typeAABoxTensorEquivBalancedTensor_act (n : ℕ) (c : Fin n → Bᵐᵒᵖ)
    (φ : N.typeABoxTensor Qm.toRightModule) :
    N.typeAABoxTensorEquivBalancedTensor hQ hidem
        ((N.typeAABoxTensorModule Qm h hQu hι).act n c φ) =
      (balancedTensor hQ (N.inducedDifferential_smul hd hι)
        (N.inducedDifferential_inducedDifferential hd hι)).act n c
          (N.typeAABoxTensorEquivBalancedTensor hQ hidem φ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hc := congr($(typeABoxTensorEquivBalancedTensor_comp_typeABoxTensorDifferential (N := N)
      hQ.isUngradedDGRightModule hd hidem hι)
        (LinearEquiv.ofEq _ _ (by rw [hQ.toRightModule_eq]) φ))
    rw [balancedTensor_act_zero, typeAABoxTensorEquivBalancedTensor, LinearEquiv.trans_apply,
      LinearEquiv.trans_apply]
    refine Eq.trans (congrArg _ (Subtype.ext ?_)) hc
    rw [LinearEquiv.coe_ofEq_apply, coe_typeAABoxTensorModule_act_apply, typeAABoxAct_zero,
      coe_typeABoxTensorDifferential_apply, LinearEquiv.coe_ofEq_apply]
    exact congrArg (N.typeABoxDifferential · (φ : X → Q)) hQ.toRightModule_eq
  · rw [typeAABoxTensorEquivBalancedTensor_apply, typeAABoxTensorEquivBalancedTensor_apply, map_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [balancedTensor_act_tmul, ite_eq_right hn, add_zero, coe_typeAABoxTensorModule_act_apply,
      N.typeAABoxAct_apply_of_isRightDG hQ hn]

/-- The inverse identification commutes with all the operations. -/
theorem typeAABoxTensorEquivBalancedTensor_symm_act (n : ℕ) (c : Fin n → Bᵐᵒᵖ)
    (z : BalancedTensorProduct R A Q N.inducedModule) :
    (N.typeAABoxTensorEquivBalancedTensor hQ hidem).symm
        ((balancedTensor hQ (N.inducedDifferential_smul hd hι)
          (N.inducedDifferential_inducedDifferential hd hι)).act n c z) =
      (N.typeAABoxTensorModule Qm h hQu hι).act n c
        ((N.typeAABoxTensorEquivBalancedTensor hQ hidem).symm z) := by
  rw [LinearEquiv.symm_apply_eq, N.typeAABoxTensorEquivBalancedTensor_act hQ hQu hd hidem hι h,
    LinearEquiv.apply_symm_apply]

/-- The **strict morphism `Q ⊗_I N → Q ⊗_A (A ⊠ N)`** of `A∞` modules over `Bᵐᵒᵖ`, for a right
differential graded type `AA` bimodule `Q`. -/
noncomputable def typeAABoxTensorToBalancedTensor :
    UngradedAInfinityRightModuleHom (N.typeAABoxTensorModule Qm h hQu hι)
      (balancedTensor hQ (N.inducedDifferential_smul hd hι)
        (N.inducedDifferential_inducedDifferential hd hι)) :=
  .ofLinearMap _ _ (N.typeAABoxTensorEquivBalancedTensor hQ hidem).toLinearMap
    (N.typeAABoxTensorEquivBalancedTensor_act hQ hQu hd hidem hι h)

/-- The component of `Q ⊗_I N → Q ⊗_A (A ⊠ N)` with no algebra input is the identification. -/
@[simp]
theorem typeAABoxTensorToBalancedTensor_map_zero (c : Fin 0 → Bᵐᵒᵖ)
    (φ : N.typeABoxTensor Qm.toRightModule) :
    (N.typeAABoxTensorToBalancedTensor hQ hQu hd hidem hι h).map 0 c φ =
      N.typeAABoxTensorEquivBalancedTensor hQ hidem φ :=
  UngradedAInfinityRightModuleHom.ofLinearMap_map_zero ..

/-- The higher components of `Q ⊗_I N → Q ⊗_A (A ⊠ N)` vanish. -/
@[simp]
theorem typeAABoxTensorToBalancedTensor_map_add_one (n : ℕ) :
    (N.typeAABoxTensorToBalancedTensor hQ hQu hd hidem hι h).map (n + 1) = 0 :=
  UngradedAInfinityRightModuleHom.ofLinearMap_map_add_one ..

/-- The **strict morphism `Q ⊗_A (A ⊠ N) → Q ⊗_I N`** of `A∞` modules over `Bᵐᵒᵖ`, for a right
differential graded type `AA` bimodule `Q`. -/
noncomputable def balancedTensorToTypeAABoxTensor :
    UngradedAInfinityRightModuleHom (balancedTensor hQ (N.inducedDifferential_smul hd hι)
        (N.inducedDifferential_inducedDifferential hd hι))
      (N.typeAABoxTensorModule Qm h hQu hι) :=
  .ofLinearMap _ _ (N.typeAABoxTensorEquivBalancedTensor hQ hidem).symm.toLinearMap
    (N.typeAABoxTensorEquivBalancedTensor_symm_act hQ hQu hd hidem hι h)

/-- The component of `Q ⊗_A (A ⊠ N) → Q ⊗_I N` with no algebra input is the inverse
identification. -/
@[simp]
theorem balancedTensorToTypeAABoxTensor_map_zero (c : Fin 0 → Bᵐᵒᵖ)
    (z : BalancedTensorProduct R A Q N.inducedModule) :
    (N.balancedTensorToTypeAABoxTensor hQ hQu hd hidem hι h).map 0 c z =
      (N.typeAABoxTensorEquivBalancedTensor hQ hidem).symm z :=
  UngradedAInfinityRightModuleHom.ofLinearMap_map_zero ..

/-- The higher components of `Q ⊗_A (A ⊠ N) → Q ⊗_I N` vanish. -/
@[simp]
theorem balancedTensorToTypeAABoxTensor_map_add_one (n : ℕ) :
    (N.balancedTensorToTypeAABoxTensor hQ hQu hd hidem hι h).map (n + 1) = 0 :=
  UngradedAInfinityRightModuleHom.ofLinearMap_map_add_one ..

/-- The components of a morphism into `Q ⊗_I N` followed by the identification with
`Q ⊗_A (A ⊠ N)`. -/
@[simp]
theorem typeAABoxTensorToBalancedTensor_comp_map_apply {L : Type*} [AddCommGroup L] [Module R L]
    {Lm : UngradedAInfinityRightModule ((opLinearEquiv R).conj dB) L}
    (f : UngradedAInfinityRightModuleHom Lm (N.typeAABoxTensorModule Qm h hQu hι)) (n : ℕ)
    (c : Fin n → Bᵐᵒᵖ) (x : L) :
    ((N.typeAABoxTensorToBalancedTensor hQ hQu hd hidem hι h).comp f).map n c x =
      N.typeAABoxTensorEquivBalancedTensor hQ hidem (f.map n c x) :=
  UngradedAInfinityRightModuleHom.ofLinearMap_comp_map_apply ..

/-- The components of the identification of `Q ⊗_A (A ⊠ N)` with `Q ⊗_I N` followed by a
morphism. -/
@[simp]
theorem comp_balancedTensorToTypeAABoxTensor_map_apply {L : Type*} [AddCommGroup L] [Module R L]
    {Lm : UngradedAInfinityRightModule ((opLinearEquiv R).conj dB) L}
    (f : UngradedAInfinityRightModuleHom (N.typeAABoxTensorModule Qm h hQu hι) Lm) (n : ℕ)
    (c : Fin n → Bᵐᵒᵖ) (z : BalancedTensorProduct R A Q N.inducedModule) :
    (f.comp (N.balancedTensorToTypeAABoxTensor hQ hQu hd hidem hι h)).map n c z =
      f.map n c ((N.typeAABoxTensorEquivBalancedTensor hQ hidem).symm z) :=
  UngradedAInfinityRightModuleHom.comp_ofLinearMap_map_apply ..

/-- The composite `Q ⊗_I N → Q ⊗_A (A ⊠ N) → Q ⊗_I N` is the identity. -/
@[simp]
theorem balancedTensorToTypeAABoxTensor_comp_typeAABoxTensorToBalancedTensor :
    (N.balancedTensorToTypeAABoxTensor hQ hQu hd hidem hι h).comp
        (N.typeAABoxTensorToBalancedTensor hQ hQu hd hidem hι h) = .id _ :=
  UngradedAInfinityRightModuleHom.ofLinearMap_comp_ofLinearMap_eq_id _ _
    (N.typeAABoxTensorEquivBalancedTensor hQ hidem).symm_apply_apply

/-- The composite `Q ⊗_A (A ⊠ N) → Q ⊗_I N → Q ⊗_A (A ⊠ N)` is the identity. -/
@[simp]
theorem typeAABoxTensorToBalancedTensor_comp_balancedTensorToTypeAABoxTensor :
    (N.typeAABoxTensorToBalancedTensor hQ hQu hd hidem hι h).comp
        (N.balancedTensorToTypeAABoxTensor hQ hQu hd hidem hι h) = .id _ :=
  UngradedAInfinityRightModuleHom.ofLinearMap_comp_ofLinearMap_eq_id _ _
    (N.typeAABoxTensorEquivBalancedTensor hQ hidem).apply_symm_apply

/-! ### Naturality in the bimodule -/

variable {Q' : Type*} [AddCommGroup Q'] [Module R Q'] {Qm' : UngradedAInfinityBimodule dB dA Q'}
  {f : UngradedAInfinityBimoduleHom Qm Qm'} (hf : ∀ i j, f.map i (j + 1) = 0)

omit [CharP R 2] [Module Aᵐᵒᵖ Q] [IsScalarTower R Aᵐᵒᵖ Q] in
include hf in
/-- The components of `f ⊠ N` are those of `f` applied to the components of a row vector, when the
components of `f` with a right input vanish: only the constant paths contribute. -/
theorem typeAABoxMap_apply_of_map_add_one_right (i : ℕ) (b : Fin i → B) (φ : X → Q) (x : X) :
    N.typeAABoxMap f i b φ x = f.map i 0 b Fin.elim0 (φ x) := by
  rw [N.typeAABoxMap_apply_eq_sum_of_map_eq_zero f (K := 1) fun n hn => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact hf i n,
    sum_range_one, ← (Equiv.funUnique (Fin 1) X).symm.sum_comp,
    Fintype.sum_eq_single x fun y hy => by simp [hy]]
  simp [Subsingleton.elim (fun _ : Fin 0 => N.coeff _ _) Fin.elim0]

variable [Module Aᵐᵒᵖ Q'] [IsScalarTower R Aᵐᵒᵖ Q'] (hQ' : Qm'.IsRightDG)
  (hQu' : Qm'.IsStrictlyUnital ιB ι) (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Qm'.act i n = 0)

/-- **The identification `Q ⊗_I N ≅ Q ⊗_A (A ⊠ N)` is natural in the bimodule**: for a strictly
unital morphism `f : Q → Q'` of right differential graded type `AA` bimodules whose components with
a right input vanish, it carries `f ⊠_I N` to `f ⊗ 1`. -/
theorem balancedRTensor_comp_typeAABoxTensorToBalancedTensor (hfu : f.IsStrictlyUnital ιB ι) :
    (UngradedAInfinityBimoduleHom.balancedRTensor hQ hQ' (N.inducedDifferential_smul hd hι)
        (N.inducedDifferential_inducedDifferential hd hι) hf).comp
        (N.typeAABoxTensorToBalancedTensor hQ hQu hd hidem hι h) =
      (N.typeAABoxTensorToBalancedTensor hQ' hQu' hd hidem hι h').comp
        (N.typeAABoxTensorModuleHom f h h' (.inr fun i => ⟨1, fun n hn => by
          obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
          exact hf i n⟩) hQu hQu' hι hfu) := by
  ext n c φ
  rw [typeAABoxTensorToBalancedTensor_comp_map_apply, typeAABoxTensorToBalancedTensor,
    UngradedAInfinityRightModuleHom.comp_ofLinearMap_map_apply, LinearEquiv.coe_toLinearMap,
    typeAABoxTensorEquivBalancedTensor_apply, typeAABoxTensorEquivBalancedTensor_apply, map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [UngradedAInfinityBimoduleHom.balancedRTensor_map_tmul,
    coe_typeAABoxTensorModuleHom_map_apply, N.typeAABoxMap_apply_of_map_add_one_right hf]

end TypeDStructure

end TauCeti

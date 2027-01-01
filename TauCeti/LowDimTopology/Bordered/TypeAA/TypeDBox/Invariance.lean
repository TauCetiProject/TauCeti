/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Hom.Opposite
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Restriction.Ungraded.Hom
public import TauCeti.LowDimTopology.Bordered.TypeAA.Invariance
public import TauCeti.LowDimTopology.Bordered.TypeAA.TensorHom
public import TauCeti.LowDimTopology.Bordered.TypeAA.TypeDBox

/-!
# Homotopy invariance of the box tensor product `Q ⊠ M`

Let `M` be a strictly unital type `AA` bimodule `_B M_A` over a ring of characteristic two and `Q` a
type `D` structure over `Bᵐᵒᵖ` whose idempotents are cycles. The box tensor product `Q ⊗_I M` over
the idempotents is a type `A` module over `A` (`TauCeti.TypeDStructure.boxTypeAATensorModule`). This
file shows that it is homotopy invariant in both factors. Together with the invariance of the box
tensor product `M ⊗_I N` with a type `D` structure `N` over `A`
(`TauCeti.TypeDStructure.typeAABoxTensorHomotopyId`,
`TauCeti.TypeDStructure.typeAABoxTensorModuleHomotopyId`), this covers both sides of `M`: a type
`AA` bimodule is the invariant of a bordered three-manifold with two boundary components, and either
of them can be glued first.

The module `Q ⊗_I M` is the box tensor product `M^op ⊗_I Q` of the opposite bimodule
`_{Aᵐᵒᵖ} M_{Bᵐᵒᵖ}` with `Q`, a module over `Aᵐᵒᵖᵐᵒᵖ`, read over `A`. So the morphisms and homotopies
below are those of `M^op ⊗_I Q`, restricted along `AlgEquiv.opOp`
(`TauCeti.UngradedAInfinityRightModuleHom.restrictScalars`).

**Invariance in `Q`.** A homomorphism `F` from `Q` to `Q'` induces a morphism `F ⊠ id_M` from
`Q ⊗_I M` to `Q' ⊗_I M`, a morphism `H` with `∂H = F + G` a homotopy, and the morphism induced by
`F G` is homotopic to the composite of those induced by `F` and `G`. So a homotopy equivalence of
type `D` structures induces a homotopy equivalence `Q ⊗_I M ≃ Q' ⊗_I M` of `A∞` modules over `A`
(`TauCeti.TypeDStructure.boxTypeAATensorHomotopyId`). The only finiteness hypothesis is that the
type `D` structures are bounded, or that the operations of `M` vanish from some number of left
inputs on, for each number of right inputs.

**Invariance in `M`.** A strictly unital morphism `f` from `M` to `M'` induces a morphism
`id_Q ⊠ f` from `Q ⊗_I M` to `Q ⊗_I M'`, functorially, and a strictly unital homotopy induces a
homotopy. So a homotopy equivalence of strictly unital type `AA` bimodules, given by strictly unital
morphisms and homotopies, induces a homotopy equivalence `Q ⊗_I M ≃ Q ⊗_I M'`
(`TauCeti.TypeDStructure.boxTypeAATensorModuleHomotopyId`). Here `Q` is bounded, or the operations
and components vanish from some number of left inputs on, for each number of right inputs.

## Main definitions

* `TauCeti.TypeDStructure.boxTypeAATensorHom`: the morphism `F ⊠ id_M` from `Q ⊗_I M` to
  `Q' ⊗_I M`.
* `TauCeti.TypeDStructure.boxTypeAATensorHomotopy`: the homotopy induced by a morphism `H` with
  `∂H = F + G`.
* `TauCeti.TypeDStructure.boxTypeAATensorCompHomotopy`: the homotopy between the composite of the
  morphisms induced by `F` and `G` and the morphism induced by `F G`.
* `TauCeti.TypeDStructure.boxTypeAATensorHomotopyId`: homotopy invariance in `Q`.
* `TauCeti.TypeDStructure.boxTypeAATensorModuleHom`: the morphism `id_Q ⊠ f` from `Q ⊗_I M` to
  `Q ⊗_I M'`.
* `TauCeti.TypeDStructure.boxTypeAATensorModuleHomotopy`: the homotopy induced by a homotopy of
  morphisms of type `AA` bimodules.
* `TauCeti.TypeDStructure.boxTypeAATensorModuleHomotopyId`: homotopy invariance in `M`.

## Main results

* `TauCeti.TypeDStructure.boxTypeAATensorHom_idMorphism`: the identity morphism of `Q` induces the
  identity morphism.
* `TauCeti.TypeDStructure.boxTypeAATensorModuleHom_id` and
  `TauCeti.TypeDStructure.boxTypeAATensorModuleHom_comp`: functoriality in `M`.
* `TauCeti.TypeDStructure.isStrictlyUnital_boxTypeAATensorHom` and
  `TauCeti.TypeDStructure.isStrictlyUnital_boxTypeAATensorModuleHom`: the induced morphisms are
  strictly unital, and so is the homotopy induced by a strictly unital homotopy of morphisms of type
  `AA` bimodules (`TauCeti.TypeDStructure.isStrictlyUnital_boxTypeAATensorModuleHomotopy`).

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of type `AA` bimodules with type `D` structures, and their invariance under
  homotopy equivalences of either factor).
-/

public section

open MulOpposite

namespace TauCeti

namespace TypeDStructure

variable {R A B M : Type*} [CommRing R] [CharP R 2] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ι : S → A}
  {S' : Type*} {ιB : S' → Bᵐᵒᵖ} {Y : Type*} [Fintype Y] [DecidableEq Y]

omit [CharP R 2] in
/-- The idempotents of a type `D` structure over `Bᵐᵒᵖ` are cycles for `op ∘ dB ∘ unop` when their
opposites are cycles for `dB`. -/
private theorem conj_opLinearEquiv_eq_zero (hιB : ∀ s, dB (unop (ιB s)) = 0) (s : S') :
    (opLinearEquiv R).conj dB (ιB s) = 0 := by
  simp [LinearEquiv.conj_apply_apply, hιB s]

/-! ### Morphisms and homotopies induced by those of type `D` structures -/

section TypeD

variable {Y' : Type*} [Fintype Y'] [DecidableEq Y']
  {Q : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y}
  {Q' : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y'} {Mm : UngradedAInfinityBimodule dB dA M}

/-- **A homomorphism of type `D` structures induces a morphism `F ⊠ id_M` from `Q ⊗_I M` to
`Q' ⊗_I M`.** Here `M` is a strictly unital type `AA` bimodule `_B M_A` over a ring of
characteristic two, `Q` and `Q'` are type `D` structures over `Bᵐᵒᵖ` whose idempotents are cycles,
and `F` is a matrix with `∂F = 0` whose columns are fixed by the idempotents of `Q'`. The type `D`
structures are bounded or, for each number of right inputs, the operations of `M` vanish from some
number of left inputs on. -/
noncomputable def boxTypeAATensorHom {F : Matrix Y Y' Bᵐᵒᵖ} (hF : F * Q'.idMorphism = F)
    (hF' : morphismDifferential Q Q' F = 0)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (h' : Q'.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (hMm : Mm.IsStrictlyUnital (fun s => unop (ιB s)) ι) (hιB : ∀ s, dB (unop (ιB s)) = 0) :
    UngradedAInfinityRightModuleHom (Q.boxTypeAATensorModule Mm h hMm hιB)
      (Q'.boxTypeAATensorModule Mm h' hMm hιB) :=
  (typeAABoxTensorHom Q Q' Mm.op F hF hF' (h.imp_right Mm.exists_op_act_eq_zero)
    (h'.imp_right Mm.exists_op_act_eq_zero) hMm.op (conj_opLinearEquiv_eq_zero hιB)).restrictScalars
      (conj_conj_opLinearEquiv_opOp dA) (Q.boxTypeAATensorModule_act Mm h hMm hιB)
      (Q'.boxTypeAATensorModule_act Mm h' hMm hιB)

/-- The component `f_{n+1}(·, a₁, …, aₙ)` of `F ⊠ id_M` is the component of the morphism of box
tensor products `M^op ⊠ Q → M^op ⊠ Q'` induced by `F`, on the left inputs `op aₙ, …, op a₁`. -/
@[simp]
theorem coe_boxTypeAATensorHom_map_apply {F : Matrix Y Y' Bᵐᵒᵖ} (hF : F * Q'.idMorphism = F)
    (hF' : morphismDifferential Q Q' F = 0)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (h' : Q'.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (hMm : Mm.IsStrictlyUnital (fun s => unop (ιB s)) ι) (hιB : ∀ s, dB (unop (ιB s)) = 0)
    (n : ℕ) (a : Fin n → A) (φ : Q.typeABoxTensor Mm.op.toRightModule) :
    ((boxTypeAATensorHom hF hF' h h' hMm hιB).map n a φ : Y' → M) =
      typeAABoxMapAct Q Q' Mm.op F n (fun l => op (a (Fin.rev l))) φ := by
  rw [boxTypeAATensorHom, UngradedAInfinityRightModuleHom.restrictScalars_map_apply,
    coe_typeAABoxTensorHom_map_apply]
  simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.opOp_apply, unop_op]

/-- The morphism `F ⊠ id_M` is strictly unital for the units `ι s` of `A`. -/
theorem isStrictlyUnital_boxTypeAATensorHom {F : Matrix Y Y' Bᵐᵒᵖ} (hF : F * Q'.idMorphism = F)
    (hF' : morphismDifferential Q Q' F = 0)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (h' : Q'.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (hMm : Mm.IsStrictlyUnital (fun s => unop (ιB s)) ι) (hιB : ∀ s, dB (unop (ιB s)) = 0) :
    (boxTypeAATensorHom hF hF' h h' hMm hιB).IsStrictlyUnital ι :=
  (isStrictlyUnital_typeAABoxTensorHom Q Q' Mm.op F hF hF' _ _ hMm.op _).restrictScalars _ _ _

/-- **Homotopic homomorphisms of type `D` structures induce homotopic morphisms** from `Q ⊗_I M` to
`Q' ⊗_I M`: for matrices `F`, `G` and `H` whose columns are fixed by the idempotents of `Q'`, with
`∂F = 0`, `∂G = 0` and `∂H = F + G`, the matrix `H` induces a homotopy between `F ⊠ id_M` and
`G ⊠ id_M`. -/
noncomputable def boxTypeAATensorHomotopy {F G : Matrix Y Y' Bᵐᵒᵖ} (hF : F * Q'.idMorphism = F)
    (hF' : morphismDifferential Q Q' F = 0) (hG : G * Q'.idMorphism = G)
    (hG' : morphismDifferential Q Q' G = 0)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (h' : Q'.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (hMm : Mm.IsStrictlyUnital (fun s => unop (ιB s)) ι) (hιB : ∀ s, dB (unop (ιB s)) = 0)
    (H : Matrix Y Y' Bᵐᵒᵖ) (hH : morphismDifferential Q Q' H = F + G)
    (hHm : H * Q'.idMorphism = H) :
    UngradedAInfinityRightModuleHom.Homotopy (boxTypeAATensorHom hF hF' h h' hMm hιB)
      (boxTypeAATensorHom hG hG' h h' hMm hιB) :=
  (typeAABoxTensorHomotopy hF hF' hG hG' (h.imp_right Mm.exists_op_act_eq_zero)
    (h'.imp_right Mm.exists_op_act_eq_zero) hMm.op (conj_opLinearEquiv_eq_zero hιB) H hH
      hHm).restrictScalars _ _ _

/-- The component `h_{n+1}(·, a₁, …, aₙ)` of the homotopy induced by `H` on `Q ⊗_I M` is that of
the homotopy induced by `H` on `M^op ⊠ Q`, on the left inputs `op aₙ, …, op a₁`. -/
@[simp]
theorem coe_boxTypeAATensorHomotopy_map_apply {F G : Matrix Y Y' Bᵐᵒᵖ}
    (hF : F * Q'.idMorphism = F) (hF' : morphismDifferential Q Q' F = 0)
    (hG : G * Q'.idMorphism = G) (hG' : morphismDifferential Q Q' G = 0)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (h' : Q'.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (hMm : Mm.IsStrictlyUnital (fun s => unop (ιB s)) ι) (hιB : ∀ s, dB (unop (ιB s)) = 0)
    (H : Matrix Y Y' Bᵐᵒᵖ) (hH : morphismDifferential Q Q' H = F + G)
    (hHm : H * Q'.idMorphism = H) (n : ℕ) (a : Fin n → A)
    (φ : Q.typeABoxTensor Mm.op.toRightModule) :
    ((boxTypeAATensorHomotopy hF hF' hG hG' h h' hMm hιB H hH hHm).map n a φ : Y' → M) =
      typeAABoxMapAct Q Q' Mm.op H n (fun l => op (a (Fin.rev l))) φ := by
  rw [boxTypeAATensorHomotopy, UngradedAInfinityRightModuleHom.Homotopy.restrictScalars_map_apply,
    coe_typeAABoxTensorHomotopy_map_apply]
  simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.opOp_apply, unop_op]

/-- **The identity morphism of `Q` induces the identity morphism of `Q ⊗_I M`.** -/
theorem boxTypeAATensorHom_idMorphism (hid : Q.idMorphism * Q.idMorphism = Q.idMorphism)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (hMm : Mm.IsStrictlyUnital (fun s => unop (ιB s)) ι) (hιB : ∀ s, dB (unop (ιB s)) = 0) :
    boxTypeAATensorHom hid (morphismDifferential_idMorphism Q fun s => by
        simp [LinearEquiv.conj_apply_apply, hιB s]) h h hMm hιB =
      UngradedAInfinityRightModuleHom.id (Q.boxTypeAATensorModule Mm h hMm hιB) := by
  rw [boxTypeAATensorHom, typeAABoxTensorHom_idMorphism,
    UngradedAInfinityRightModuleHom.restrictScalars_id]

/-- **Composites of homomorphisms of type `D` structures induce composites of morphisms, up to
homotopy.** For matrices `F` from `Q` to `Q'` and `G` from `Q'` to `Q''` with `∂F = 0`, `∂G = 0` and
`∂(F G) = 0`, whose columns are fixed by the idempotents of their targets, the composite
`(G ⊠ id_M) ∘ (F ⊠ id_M)` is homotopic to `(F G) ⊠ id_M`. -/
noncomputable def boxTypeAATensorCompHomotopy {Y'' : Type*} [Fintype Y''] [DecidableEq Y'']
    {Q'' : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y''} {F : Matrix Y Y' Bᵐᵒᵖ}
    {G : Matrix Y' Y'' Bᵐᵒᵖ} (hF : F * Q'.idMorphism = F)
    (hF' : morphismDifferential Q Q' F = 0) (hG : G * Q''.idMorphism = G)
    (hG' : morphismDifferential Q' Q'' G = 0) (hFG' : morphismDifferential Q Q'' (F * G) = 0)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (h' : Q'.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (h'' : Q''.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (hMm : Mm.IsStrictlyUnital (fun s => unop (ιB s)) ι) (hιB : ∀ s, dB (unop (ιB s)) = 0) :
    UngradedAInfinityRightModuleHom.Homotopy
      ((boxTypeAATensorHom hG hG' h' h'' hMm hιB).comp (boxTypeAATensorHom hF hF' h h' hMm hιB))
      (boxTypeAATensorHom (F := F * G) (by rw [Matrix.mul_assoc, hG]) hFG' h h'' hMm hιB) :=
  (typeAABoxTensorCompHomotopy hF hF' hG hG' hFG' (h.imp_right Mm.exists_op_act_eq_zero)
    (h'.imp_right Mm.exists_op_act_eq_zero) (h''.imp_right Mm.exists_op_act_eq_zero) hMm.op
      (conj_opLinearEquiv_eq_zero hιB)).restrictScalarsComp _ _ _ _

/-- The component `k_{n+1}(·, a₁, …, aₙ)` of the homotopy between `(G ⊠ id_M) ∘ (F ⊠ id_M)` and
`(F G) ⊠ id_M` is that of the homotopy for `M^op ⊠ Q`, on the left inputs `op aₙ, …, op a₁`. -/
@[simp]
theorem coe_boxTypeAATensorCompHomotopy_map_apply {Y'' : Type*} [Fintype Y''] [DecidableEq Y'']
    {Q'' : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y''} {F : Matrix Y Y' Bᵐᵒᵖ}
    {G : Matrix Y' Y'' Bᵐᵒᵖ} (hF : F * Q'.idMorphism = F)
    (hF' : morphismDifferential Q Q' F = 0) (hG : G * Q''.idMorphism = G)
    (hG' : morphismDifferential Q' Q'' G = 0) (hFG' : morphismDifferential Q Q'' (F * G) = 0)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (h' : Q'.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (h'' : Q''.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (hMm : Mm.IsStrictlyUnital (fun s => unop (ιB s)) ι) (hιB : ∀ s, dB (unop (ιB s)) = 0)
    (n : ℕ) (a : Fin n → A) (φ : Q.typeABoxTensor Mm.op.toRightModule) :
    ((boxTypeAATensorCompHomotopy hF hF' hG hG' hFG' h h' h'' hMm hιB).map n a φ : Y'' → M) =
      typeAABoxCompHomotopyAct Q Q' Q'' Mm.op F G n (fun l => op (a (Fin.rev l))) φ := by
  rw [boxTypeAATensorCompHomotopy,
    UngradedAInfinityRightModuleHom.Homotopy.restrictScalarsComp_map_apply,
    coe_typeAABoxTensorCompHomotopy_map_apply]
  simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.opOp_apply, unop_op]

/-- **Homotopy invariance of `Q ⊗_I M` in the type `D` structure.** Over a ring of characteristic
two, let `B` be a differential algebra, `M` a strictly unital type `AA` bimodule `_B M_A`, and let
`F` from `Q` to `Q'` and `G` from `Q'` to `Q` be matrices with `∂F = 0` and `∂G = 0` and `H` a
matrix from `Q` to itself with `∂H = F G + 1`, all with columns fixed by the idempotents of their
targets, which are cycles. If `Q` and `Q'` are bounded, or if, for each number of right inputs, the
operations of `M` vanish from some number of left inputs on, then the composite
`(G ⊠ id_M) ∘ (F ⊠ id_M)` is homotopic to the identity of `Q ⊗_I M`. Applied also with the roles of
`Q` and `Q'` exchanged, a homotopy equivalence of type `D` structures induces a homotopy equivalence
`Q ⊗_I M ≃ Q' ⊗_I M` of `A∞` modules over `A`. -/
noncomputable def boxTypeAATensorHomotopyId {F : Matrix Y Y' Bᵐᵒᵖ} {G : Matrix Y' Y Bᵐᵒᵖ}
    (hF : F * Q'.idMorphism = F) (hF' : morphismDifferential Q Q' F = 0)
    (hG : G * Q.idMorphism = G) (hG' : morphismDifferential Q' Q G = 0)
    (hd : IsUngradedDGAlgebra dB)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (h' : Q'.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (hMm : Mm.IsStrictlyUnital (fun s => unop (ιB s)) ι) (hιB : ∀ s, dB (unop (ιB s)) = 0)
    (H : Matrix Y Y Bᵐᵒᵖ) (hH : H * Q.idMorphism = H)
    (hH' : morphismDifferential Q Q H = F * G + Q.idMorphism) :
    UngradedAInfinityRightModuleHom.Homotopy
      ((boxTypeAATensorHom hG hG' h' h hMm hιB).comp (boxTypeAATensorHom hF hF' h h' hMm hιB))
      (UngradedAInfinityRightModuleHom.id (Q.boxTypeAATensorModule Mm h hMm hιB)) :=
  ((typeAABoxTensorHomotopyId hF hF' hG hG' hd.op (h.imp_right Mm.exists_op_act_eq_zero)
    (h'.imp_right Mm.exists_op_act_eq_zero) hMm.op (conj_opLinearEquiv_eq_zero hιB) H hH
      hH').restrictScalarsComp (conj_conj_opLinearEquiv_opOp dA)
        (Q.boxTypeAATensorModule_act Mm h hMm hιB) (Q'.boxTypeAATensorModule_act Mm h' hMm hιB)
        (Q.boxTypeAATensorModule_act Mm h hMm hιB)).trans <|
    UngradedAInfinityRightModuleHom.Homotopy.ofEq
      (UngradedAInfinityRightModuleHom.restrictScalars_id _ _)

/-- The component `h_{n+1}(·, a₁, …, aₙ)` of the homotopy between `(G ⊠ id_M) ∘ (F ⊠ id_M)` and the
identity of `Q ⊗_I M` is the sum of the component of the homotopy between
`(G ⊠ id_M) ∘ (F ⊠ id_M)` and `(F G) ⊠ id_M` and the component induced by `H`. -/
@[simp]
theorem coe_boxTypeAATensorHomotopyId_map_apply {F : Matrix Y Y' Bᵐᵒᵖ} {G : Matrix Y' Y Bᵐᵒᵖ}
    (hF : F * Q'.idMorphism = F) (hF' : morphismDifferential Q Q' F = 0)
    (hG : G * Q.idMorphism = G) (hG' : morphismDifferential Q' Q G = 0)
    (hd : IsUngradedDGAlgebra dB)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (h' : Q'.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (hMm : Mm.IsStrictlyUnital (fun s => unop (ιB s)) ι) (hιB : ∀ s, dB (unop (ιB s)) = 0)
    (H : Matrix Y Y Bᵐᵒᵖ) (hH : H * Q.idMorphism = H)
    (hH' : morphismDifferential Q Q H = F * G + Q.idMorphism) (n : ℕ) (a : Fin n → A)
    (φ : Q.typeABoxTensor Mm.op.toRightModule) :
    ((boxTypeAATensorHomotopyId hF hF' hG hG' hd h h' hMm hιB H hH hH').map n a φ : Y → M) =
      typeAABoxCompHomotopyAct Q Q' Q Mm.op F G n (fun l => op (a (Fin.rev l))) φ +
        typeAABoxMapAct Q Q Mm.op H n (fun l => op (a (Fin.rev l))) φ := by
  simp [boxTypeAATensorHomotopyId]

end TypeD

/-! ### Morphisms and homotopies induced by those of type `AA` bimodules -/

section TypeAA

variable {M' : Type*} [AddCommGroup M'] [Module R M']
  (Q : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y) {Mm : UngradedAInfinityBimodule dB dA M}
  {Mm' : UngradedAInfinityBimodule dB dA M'}

/-- **A strictly unital morphism of type `AA` bimodules induces a morphism `id_Q ⊠ f` from
`Q ⊗_I M` to `Q ⊗_I M'`.** Here `M` and `M'` are strictly unital type `AA` bimodules over a ring of
characteristic two and `Q` a type `D` structure over `Bᵐᵒᵖ` whose idempotents are cycles. Either `Q`
is bounded or, for each number of right inputs, the operations of `M` and `M'` and the components of
`f` vanish from some number of left inputs on. -/
noncomputable def boxTypeAATensorModuleHom (f : UngradedAInfinityBimoduleHom Mm Mm')
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (h' : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm'.act n j = 0)
    (hf : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → f.map n j = 0)
    (hMm : Mm.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hMm' : Mm'.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hιB : ∀ s, dB (unop (ιB s)) = 0) (hfu : f.IsStrictlyUnital (fun s => unop (ιB s)) ι) :
    UngradedAInfinityRightModuleHom (Q.boxTypeAATensorModule Mm h hMm hιB)
      (Q.boxTypeAATensorModule Mm' h' hMm' hιB) :=
  (Q.typeAABoxTensorModuleHom f.op (h.imp_right Mm.exists_op_act_eq_zero)
    (h'.imp_right Mm'.exists_op_act_eq_zero) (hf.imp_right f.exists_op_map_eq_zero) hMm.op hMm'.op
      (conj_opLinearEquiv_eq_zero hιB) hfu.op).restrictScalars (conj_conj_opLinearEquiv_opOp dA)
        (Q.boxTypeAATensorModule_act Mm h hMm hιB) (Q.boxTypeAATensorModule_act Mm' h' hMm' hιB)

/-- The component `f_{n+1}(·, a₁, …, aₙ)` of `id_Q ⊠ f` is the component of the morphism
`M^op ⊠ Q → M'^op ⊠ Q` induced by the opposite of `f`, on the left inputs `op aₙ, …, op a₁`. -/
@[simp]
theorem coe_boxTypeAATensorModuleHom_map_apply (f : UngradedAInfinityBimoduleHom Mm Mm')
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (h' : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm'.act n j = 0)
    (hf : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → f.map n j = 0)
    (hMm : Mm.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hMm' : Mm'.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hιB : ∀ s, dB (unop (ιB s)) = 0) (hfu : f.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (n : ℕ) (a : Fin n → A) (φ : Q.typeABoxTensor Mm.op.toRightModule) :
    ((Q.boxTypeAATensorModuleHom f h h' hf hMm hMm' hιB hfu).map n a φ : Y → M') =
      Q.typeAABoxMap f.op n (fun l => op (a (Fin.rev l))) φ := by
  rw [boxTypeAATensorModuleHom, UngradedAInfinityRightModuleHom.restrictScalars_map_apply,
    coe_typeAABoxTensorModuleHom_map_apply]
  simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.opOp_apply, unop_op]

/-- The morphism `id_Q ⊠ f` is strictly unital for the units `ι s` of `A`. -/
theorem isStrictlyUnital_boxTypeAATensorModuleHom (f : UngradedAInfinityBimoduleHom Mm Mm')
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (h' : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm'.act n j = 0)
    (hf : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → f.map n j = 0)
    (hMm : Mm.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hMm' : Mm'.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hιB : ∀ s, dB (unop (ιB s)) = 0) (hfu : f.IsStrictlyUnital (fun s => unop (ιB s)) ι) :
    (Q.boxTypeAATensorModuleHom f h h' hf hMm hMm' hιB hfu).IsStrictlyUnital ι :=
  (Q.isStrictlyUnital_typeAABoxTensorModuleHom f.op _ _ _ hMm.op hMm'.op _ hfu.op).restrictScalars
    _ _ _

/-- **The identity morphism of `M` induces the identity morphism of `Q ⊗_I M`.** -/
@[simp]
theorem boxTypeAATensorModuleHom_id
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (hid : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → (UngradedAInfinityBimoduleHom.id Mm).map n j = 0)
    (hMm : Mm.IsStrictlyUnital (fun s => unop (ιB s)) ι) (hιB : ∀ s, dB (unop (ιB s)) = 0) :
    Q.boxTypeAATensorModuleHom (UngradedAInfinityBimoduleHom.id Mm) h h hid hMm hMm hιB
        (UngradedAInfinityBimoduleHom.isStrictlyUnital_id Mm) =
      UngradedAInfinityRightModuleHom.id (Q.boxTypeAATensorModule Mm h hMm hιB) := by
  simp only [boxTypeAATensorModuleHom, UngradedAInfinityBimoduleHom.op_id,
    typeAABoxTensorModuleHom_id, UngradedAInfinityRightModuleHom.restrictScalars_id]

/-- **The morphism induced by a composite is the composite of the induced morphisms**, for strictly
unital morphisms `f` from `M` to `M'` and `g` from `M'` to `M''`. -/
theorem boxTypeAATensorModuleHom_comp {M'' : Type*} [AddCommGroup M''] [Module R M'']
    {Mm'' : UngradedAInfinityBimodule dB dA M''} (g : UngradedAInfinityBimoduleHom Mm' Mm'')
    (f : UngradedAInfinityBimoduleHom Mm Mm')
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (h' : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm'.act n j = 0)
    (h'' : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm''.act n j = 0)
    (hf : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → f.map n j = 0)
    (hg : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → g.map n j = 0)
    (hgf : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → (g.comp f).map n j = 0)
    (hMm : Mm.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hMm' : Mm'.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hMm'' : Mm''.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hιB : ∀ s, dB (unop (ιB s)) = 0) (hfu : f.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hgu : g.IsStrictlyUnital (fun s => unop (ιB s)) ι) :
    Q.boxTypeAATensorModuleHom (g.comp f) h h'' hgf hMm hMm'' hιB (hgu.comp hfu) =
      (Q.boxTypeAATensorModuleHom g h' h'' hg hMm' hMm'' hιB hgu).comp
        (Q.boxTypeAATensorModuleHom f h h' hf hMm hMm' hιB hfu) := by
  simp only [boxTypeAATensorModuleHom, UngradedAInfinityBimoduleHom.op_comp]
  rw [Q.typeAABoxTensorModuleHom_comp g.op f.op,
    UngradedAInfinityRightModuleHom.restrictScalars_comp]

/-- **A strictly unital homotopy induces a homotopy** between the morphisms from `Q ⊗_I M` to
`Q ⊗_I M'` induced by strictly unital morphisms `f` and `g`. -/
noncomputable def boxTypeAATensorModuleHomotopy {f g : UngradedAInfinityBimoduleHom Mm Mm'}
    (H : UngradedAInfinityBimoduleHom.Homotopy f g)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (h' : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm'.act n j = 0)
    (hf : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → f.map n j = 0)
    (hg : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → g.map n j = 0)
    (hH : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → H.map n j = 0)
    (hMm : Mm.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hMm' : Mm'.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hιB : ∀ s, dB (unop (ιB s)) = 0) (hfu : f.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hgu : g.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hHu : H.IsStrictlyUnital (fun s => unop (ιB s)) ι) :
    UngradedAInfinityRightModuleHom.Homotopy
      (Q.boxTypeAATensorModuleHom f h h' hf hMm hMm' hιB hfu)
      (Q.boxTypeAATensorModuleHom g h h' hg hMm hMm' hιB hgu) :=
  (Q.typeAABoxTensorModuleHomotopy H.op (h.imp_right Mm.exists_op_act_eq_zero)
    (h'.imp_right Mm'.exists_op_act_eq_zero) (hf.imp_right f.exists_op_map_eq_zero)
    (hg.imp_right g.exists_op_map_eq_zero) (hH.imp_right H.exists_op_map_eq_zero) hMm.op hMm'.op
    (conj_opLinearEquiv_eq_zero hιB) hfu.op hgu.op hHu.op).restrictScalars _ _ _

/-- The component `h_{n+1}(·, a₁, …, aₙ)` of the homotopy induced by `H` on `Q ⊗_I M` is that of
the homotopy induced on `M^op ⊠ Q` by the opposite of `H`, on the left inputs `op aₙ, …, op a₁`. -/
@[simp]
theorem coe_boxTypeAATensorModuleHomotopy_map_apply {f g : UngradedAInfinityBimoduleHom Mm Mm'}
    (H : UngradedAInfinityBimoduleHom.Homotopy f g)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (h' : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm'.act n j = 0)
    (hf : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → f.map n j = 0)
    (hg : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → g.map n j = 0)
    (hH : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → H.map n j = 0)
    (hMm : Mm.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hMm' : Mm'.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hιB : ∀ s, dB (unop (ιB s)) = 0) (hfu : f.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hgu : g.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hHu : H.IsStrictlyUnital (fun s => unop (ιB s)) ι) (n : ℕ) (a : Fin n → A)
    (φ : Q.typeABoxTensor Mm.op.toRightModule) :
    ((Q.boxTypeAATensorModuleHomotopy H h h' hf hg hH hMm hMm' hιB hfu hgu hHu).map n a φ :
        Y → M') =
      Q.typeAABoxHomotopyMap H.op n (fun l => op (a (Fin.rev l))) φ := by
  rw [boxTypeAATensorModuleHomotopy,
    UngradedAInfinityRightModuleHom.Homotopy.restrictScalars_map_apply,
    coe_typeAABoxTensorModuleHomotopy_map_apply]
  simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.opOp_apply, unop_op]

/-- The homotopy induced by a strictly unital homotopy `H` on `Q ⊗_I M` is strictly unital for the
units `ι s` of `A`. -/
theorem isStrictlyUnital_boxTypeAATensorModuleHomotopy {f g : UngradedAInfinityBimoduleHom Mm Mm'}
    (H : UngradedAInfinityBimoduleHom.Homotopy f g)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (h' : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm'.act n j = 0)
    (hf : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → f.map n j = 0)
    (hg : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → g.map n j = 0)
    (hH : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → H.map n j = 0)
    (hMm : Mm.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hMm' : Mm'.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hιB : ∀ s, dB (unop (ιB s)) = 0) (hfu : f.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hgu : g.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hHu : H.IsStrictlyUnital (fun s => unop (ιB s)) ι) :
    (Q.boxTypeAATensorModuleHomotopy H h h' hf hg hH hMm hMm' hιB hfu hgu hHu).IsStrictlyUnital
      ι :=
  (Q.isStrictlyUnital_typeAABoxTensorModuleHomotopy H.op _ _ _ _ _ hMm.op hMm'.op _ hfu.op hgu.op
    hHu.op).restrictScalars _ _ _

/-- **Homotopy invariance of `Q ⊗_I M` in the type `AA` bimodule.** Over a ring of characteristic
two, let `Q` be a type `D` structure over `Bᵐᵒᵖ` whose idempotents are cycles, `M` and `M'` strictly
unital type `AA` bimodules, `f` from `M` to `M'` and `g` from `M'` to `M` strictly unital morphisms
and `H` a strictly unital homotopy between `g ∘ f` and the identity of `M`. If `Q` is bounded, or
if, for each number of right inputs, the operations of `M` and `M'` and the components of `f`, `g`
and `H` vanish from some number of left inputs on, then the composite `(id_Q ⊠ g) ∘ (id_Q ⊠ f)` is
homotopic to the identity of `Q ⊗_I M`. Applied also with the roles of `M` and `M'` exchanged, a
homotopy equivalence of strictly unital type `AA` bimodules, given by strictly unital morphisms and
homotopies, induces a homotopy equivalence `Q ⊗_I M ≃ Q ⊗_I M'` of `A∞` modules over `A`. -/
noncomputable def boxTypeAATensorModuleHomotopyId {f : UngradedAInfinityBimoduleHom Mm Mm'}
    {g : UngradedAInfinityBimoduleHom Mm' Mm}
    (H : UngradedAInfinityBimoduleHom.Homotopy (g.comp f) (UngradedAInfinityBimoduleHom.id Mm))
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (h' : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm'.act n j = 0)
    (hf : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → f.map n j = 0)
    (hg : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → g.map n j = 0)
    (hH : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → H.map n j = 0)
    (hMm : Mm.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hMm' : Mm'.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hιB : ∀ s, dB (unop (ιB s)) = 0) (hfu : f.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hgu : g.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hHu : H.IsStrictlyUnital (fun s => unop (ιB s)) ι) :
    UngradedAInfinityRightModuleHom.Homotopy
      ((Q.boxTypeAATensorModuleHom g h' h hg hMm' hMm hιB hgu).comp
        (Q.boxTypeAATensorModuleHom f h h' hf hMm hMm' hιB hfu))
      (UngradedAInfinityRightModuleHom.id (Q.boxTypeAATensorModule Mm h hMm hιB)) :=
  -- The bounds for the composite and for the identity, whose components with a left input vanish.
  have hgf : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → (g.comp f).map n j = 0 :=
    hf.elim Or.inl fun hf => hg.imp_right (g.exists_comp_map_eq_zero_left f hf)
  have hid : Q.IsBounded ∨
      ∀ j, ∃ K, ∀ n, K ≤ n → (UngradedAInfinityBimoduleHom.id Mm).map n j = 0 :=
    Or.inr fun _ => ⟨1, fun _ hn => UngradedAInfinityBimoduleHom.id_map_eq_zero (by omega)⟩
  (UngradedAInfinityRightModuleHom.Homotopy.ofEq (Q.boxTypeAATensorModuleHom_comp g f h h' h hf hg
      hgf hMm hMm' hMm hιB hfu hgu).symm).trans <|
    (Q.boxTypeAATensorModuleHomotopy H h h hgf hid hH hMm hMm hιB (hgu.comp hfu)
      (UngradedAInfinityBimoduleHom.isStrictlyUnital_id Mm) hHu).trans <|
    UngradedAInfinityRightModuleHom.Homotopy.ofEq (Q.boxTypeAATensorModuleHom_id h hid hMm hιB)

/-- The component `h_{n+1}(·, a₁, …, aₙ)` of the homotopy between `(id_Q ⊠ g) ∘ (id_Q ⊠ f)` and the
identity of `Q ⊗_I M` is the one induced by `H`. -/
@[simp]
theorem coe_boxTypeAATensorModuleHomotopyId_map_apply {f : UngradedAInfinityBimoduleHom Mm Mm'}
    {g : UngradedAInfinityBimoduleHom Mm' Mm}
    (H : UngradedAInfinityBimoduleHom.Homotopy (g.comp f) (UngradedAInfinityBimoduleHom.id Mm))
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (h' : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm'.act n j = 0)
    (hf : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → f.map n j = 0)
    (hg : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → g.map n j = 0)
    (hH : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → H.map n j = 0)
    (hMm : Mm.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hMm' : Mm'.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hιB : ∀ s, dB (unop (ιB s)) = 0) (hfu : f.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hgu : g.IsStrictlyUnital (fun s => unop (ιB s)) ι)
    (hHu : H.IsStrictlyUnital (fun s => unop (ιB s)) ι) (n : ℕ) (a : Fin n → A)
    (φ : Q.typeABoxTensor Mm.op.toRightModule) :
    ((Q.boxTypeAATensorModuleHomotopyId H h h' hf hg hH hMm hMm' hιB hfu hgu hHu).map n a φ :
        Y → M) =
      Q.typeAABoxHomotopyMap H.op n (fun l => op (a (Fin.rev l))) φ := by
  simp [boxTypeAATensorModuleHomotopyId]

end TypeAA

end TypeDStructure

end TauCeti

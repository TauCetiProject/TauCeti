/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Hom.Unital
public import TauCeti.LowDimTopology.Bordered.TypeAA.BoxTypeD

/-!
# Homotopy invariance of the type `AA` box tensor product in the bimodule

Let `M` and `M'` be strictly unital type `AA` bimodules `_B M_A` and `_B M'_A` over a ring of
characteristic two, whose idempotents `ι s` of `A` are cycles, and `N` a type `D` structure over
`A` with generators `X`. The box tensor product proper is the submodule `M ⊗_I N` of row vectors
over the idempotents, an `A∞` module over `Bᵐᵒᵖ` (`TauCeti.TypeDStructure.typeAABoxTensorModule`),
cut out of the module `M ⊠ N` on all row vectors `X → M`
(`TauCeti.TypeDStructure.typeAABoxModule`). A morphism `f` of type `AA` bimodules from `M` to `M'`
induces a morphism `f ⊠ id_N` from `M ⊠ N` to `M' ⊠ N`
(`TauCeti.TypeDStructure.typeAABoxModuleHom`), and a homotopy of morphisms induces a homotopy
(`TauCeti.TypeDStructure.typeAABoxModuleHomotopy`). This file restricts both to the box tensor
products over the idempotents when the morphisms and homotopies are strictly unital
(`TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital`), and shows that the result is a functor
in the bimodule which carries homotopies to homotopies. Together these make `M ⊗_I N` homotopy
invariant in the type `AA` bimodule `M`, as it is in the type `D` structure `N`
(`TauCeti.TypeDStructure.typeAABoxTensorHomotopyId`).

**Restriction.** The `z`-component of `f_{i+1}(b, φ)` (`TauCeti.TypeDStructure.typeAABoxMap`)
sums the components `f_{i,1,k}(b, φ x₀, δ x₀ x₁, …, δ xₖ₋₁ z)` along the paths of generators
ending at `z`. For a strictly unital morphism, `m'_{0,1,1}(·, ι (idem z))` moves into the last
right input `δ xₖ₋₁ z`, which the idempotent of `z` fixes, or, for the path of length zero, into
the module input `φ z`, which it fixes when `φ ∈ M ⊗_I N`
(`TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital.act_zero_one_matrix_twistedLeftMap_apply`).
So the components of `f ⊠ id_N` send `M ⊗_I N` into `M' ⊗_I N`
(`TauCeti.TypeDStructure.typeAABoxMap_mem_typeABoxTensor`) and restrict to a morphism of `A∞`
modules over `Bᵐᵒᵖ` (`TauCeti.TypeDStructure.typeAABoxTensorModuleHom`). Unlike the morphisms
induced by those of type `D` structures
(`TauCeti.TypeDStructure.typeAABoxMapAct_mem_typeABoxTensor`), this needs the row vector to lie in
`M ⊗_I N`. The same holds for strictly unital homotopies
between strictly unital morphisms (`TauCeti.TypeDStructure.typeAABoxTensorModuleHomotopy`).

**Functoriality.** The identity of `M` induces the identity of `M ⊗_I N`
(`TauCeti.TypeDStructure.typeAABoxTensorModuleHom_id`), and a composite `g ∘ f` of strictly unital
morphisms, which is strictly unital, induces the composite of the induced morphisms
(`TauCeti.TypeDStructure.typeAABoxTensorModuleHom_comp`). Both follow from the same statements on
all row vectors (`TauCeti.TypeDStructure.typeAABoxModuleHom_id` and
`TauCeti.TypeDStructure.typeAABoxModuleHom_comp`).

**Homotopy invariance.** Let `f` from `M` to `M'` and `g` from `M'` to `M` be strictly unital
morphisms and `H` a strictly unital homotopy between `g ∘ f` and the identity of `M`. Then the
composite of the morphisms induced by `f` and `g` on the box tensor products over the idempotents
is homotopic to the identity of `M ⊗_I N`
(`TauCeti.TypeDStructure.typeAABoxTensorModuleHomotopyId`). With the same statement for a homotopy
between `f ∘ g` and the identity of `M'`, a homotopy equivalence of strictly unital type `AA`
bimodules, given by strictly unital morphisms and homotopies, induces a homotopy equivalence
`M ⊗_I N ≃ M' ⊗_I N` of `A∞` modules over `Bᵐᵒᵖ`.

## Main definitions

* `TauCeti.TypeDStructure.typeAABoxTensorModuleHom`: for a strictly unital morphism `f` of type
  `AA` bimodules, the morphism `f ⊠ id_N` from `M ⊗_I N` to `M' ⊗_I N`.
* `TauCeti.TypeDStructure.typeAABoxTensorModuleHomotopy`: for a strictly unital homotopy between
  strictly unital morphisms, the homotopy between the restricted morphisms.
* `TauCeti.TypeDStructure.typeAABoxTensorModuleHomotopyId`: for strictly unital morphisms `f` and
  `g` and a strictly unital homotopy between `g ∘ f` and the identity, the homotopy between the
  composite of the restricted morphisms of `f` and `g` and the identity of `M ⊗_I N`.

## Main results

* `TauCeti.TypeDStructure.typeAABoxMap_mem_typeABoxTensor` and
  `TauCeti.TypeDStructure.typeAABoxHomotopyMap_mem_typeABoxTensor`: the components of the morphism
  and of the homotopy induced by strictly unital ones send `M ⊗_I N` into `M' ⊗_I N`.
* `TauCeti.TypeDStructure.isStrictlyUnital_typeAABoxModuleHom` and
  `TauCeti.TypeDStructure.isStrictlyUnital_typeAABoxTensorModuleHom`: the induced morphisms are
  strictly unital for the units of `Bᵐᵒᵖ`.
* `TauCeti.TypeDStructure.typeAABoxTensorModuleHom_id` and
  `TauCeti.TypeDStructure.typeAABoxTensorModuleHom_comp`: the box tensor product over the
  idempotents is a functor in the strictly unital type `AA` bimodule.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. **19** (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3 (box tensor products of type `AA`
  bimodules with type `D` structures, their functoriality and homotopy invariance).
-/

public section

open MulOpposite

namespace TauCeti

namespace TypeDStructure

variable {R A B M M' : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {dA : A →ₗ[R] A}
  {dB : B →ₗ[R] B} {S : Type*} {ι : S → A} {T : Type*} {ιB : T → B} {X : Type*} [Fintype X]
  [DecidableEq X] {Mm : UngradedAInfinityBimodule dB dA M}
  {Mm' : UngradedAInfinityBimodule dB dA M'}

/-! ### The induced components on the box tensor products over the idempotents -/

/-- **The components of `f ⊠ id_N` send `M ⊗_I N` into `M' ⊗_I N`.** Let `f` be a strictly unital
morphism of strictly unital type `AA` bimodules over a ring of characteristic two whose
idempotents `ι s` of `A` are cycles. If a row vector `φ` lies in `M ⊗_I N`, so does
`f_{i+1}(b₁, …, bᵢ, φ)` in `M' ⊗_I N`: the idempotent of `z` moves into the last right input of
each term of its `z`-component, an entry of the column `z` of the coefficient matrix of `N`, or into
`φ z` for the path of length zero. -/
theorem typeAABoxMap_mem_typeABoxTensor [CharP R 2] (N : TypeDStructure dA ι X)
    {f : UngradedAInfinityBimoduleHom Mm Mm'} (hf : f.IsStrictlyUnital ιB ι)
    (hMm : Mm.IsStrictlyUnital ιB ι) (hMm' : Mm'.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0)
    {i : ℕ} (b : Fin i → B) {φ : X → M} (hφ : φ ∈ N.typeABoxTensor Mm.toRightModule) :
    N.typeAABoxMap f i b φ ∈ N.typeABoxTensor Mm'.toRightModule :=
  mem_typeABoxTensor_iff.2 fun z => by
    rw [UngradedAInfinityBimodule.toRightModule_act, typeAABoxMap_def]
    exact hf.act_zero_one_matrix_twistedLeftMap_apply X hMm hMm' (hι _)
      (fun y => N.coeff_mul_idem y z) b
      (by rw [← UngradedAInfinityBimodule.toRightModule_act]; exact mem_typeABoxTensor_iff.1 hφ z)

/-- **The components of the homotopy induced by `H` send `M ⊗_I N` into `M' ⊗_I N`**, for a
strictly unital homotopy `H` between strictly unital morphisms of strictly unital type `AA`
bimodules over a ring of characteristic two whose idempotents of `A` are cycles. -/
theorem typeAABoxHomotopyMap_mem_typeABoxTensor [CharP R 2] (N : TypeDStructure dA ι X)
    {f g : UngradedAInfinityBimoduleHom Mm Mm'} {H : UngradedAInfinityBimoduleHom.Homotopy f g}
    (hH : H.IsStrictlyUnital ιB ι) (hf : f.IsStrictlyUnital ιB ι) (hg : g.IsStrictlyUnital ιB ι)
    (hMm : Mm.IsStrictlyUnital ιB ι) (hMm' : Mm'.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0)
    {i : ℕ} (b : Fin i → B) {φ : X → M} (hφ : φ ∈ N.typeABoxTensor Mm.toRightModule) :
    N.typeAABoxHomotopyMap H i b φ ∈ N.typeABoxTensor Mm'.toRightModule :=
  mem_typeABoxTensor_iff.2 fun z => by
    rw [UngradedAInfinityBimodule.toRightModule_act, typeAABoxHomotopyMap_def]
    exact hH.act_zero_one_matrix_twistedLeftMap_apply X hf hg hMm hMm' (hι _)
      (fun y => N.coeff_mul_idem y z) b
      (by rw [← UngradedAInfinityBimodule.toRightModule_act]; exact mem_typeABoxTensor_iff.1 hφ z)

/-! ### The induced morphisms and homotopies -/

section Hom

variable (N : TypeDStructure dA ι X)

/-- **A strictly unital morphism of type `AA` bimodules induces a morphism of box tensor products
over the idempotents.** Over a ring of characteristic two, for strictly unital type `AA` bimodules
`M` and `M'` whose idempotents of `A` are cycles and a strictly unital morphism `f` from `M` to
`M'`, the morphism `f ⊠ id_N` from `M ⊠ N` to `M' ⊠ N`
(`TauCeti.TypeDStructure.typeAABoxModuleHom`) restricts to a morphism of `A∞` modules over `Bᵐᵒᵖ`
from `M ⊗_I N` to `M' ⊗_I N`. The boundedness hypotheses are those of
`TauCeti.TypeDStructure.typeAABoxModuleHom`. -/
noncomputable def typeAABoxTensorModuleHom [CharP R 2] (f : UngradedAInfinityBimoduleHom Mm Mm')
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hMm' : Mm'.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0) (hfu : f.IsStrictlyUnital ιB ι) :
    UngradedAInfinityRightModuleHom (N.typeAABoxTensorModule Mm h hMm hι)
      (N.typeAABoxTensorModule Mm' h' hMm' hι) :=
  (N.typeAABoxModuleHom f h h' hf).restrict
    (fun n c φ => by rw [coe_typeAABoxTensorModule_act_apply, typeAABoxModule_act])
    (fun n c φ => by rw [coe_typeAABoxTensorModule_act_apply, typeAABoxModule_act])
    fun n c φ hφ => by
      rw [typeAABoxModuleHom_map]
      exact N.typeAABoxMap_mem_typeABoxTensor hfu hMm hMm' hι _ hφ

/-- The component `f_{n+1}(·, c₁, …, cₙ)` of `f ⊠ id_N` on `M ⊗_I N` is the component
`f_{n+1}(unop cₙ, …, unop c₁, ·)` with left inputs in `B`. -/
@[simp]
theorem coe_typeAABoxTensorModuleHom_map_apply [CharP R 2]
    (f : UngradedAInfinityBimoduleHom Mm Mm')
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hMm' : Mm'.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0) (hfu : f.IsStrictlyUnital ιB ι)
    (n : ℕ) (c : Fin n → Bᵐᵒᵖ) (φ : N.typeABoxTensor Mm.toRightModule) :
    ((N.typeAABoxTensorModuleHom f h h' hf hMm hMm' hι hfu).map n c φ : X → M') =
      N.typeAABoxMap f n (fun l => unop (c (Fin.rev l))) φ := by
  rw [typeAABoxTensorModuleHom, UngradedAInfinityRightModuleHom.coe_restrict_map_apply,
    typeAABoxModuleHom_map]

/-- **`f ⊠ id_N` is strictly unital** for the units `op (ιB s)` of `Bᵐᵒᵖ` when `f` is strictly
unital: each of its components with an algebra input sums components of `f` with a unit left
input. No condition on the bimodules or on the idempotents of `A` is needed. -/
theorem isStrictlyUnital_typeAABoxModuleHom (f : UngradedAInfinityBimoduleHom Mm Mm')
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0) (hfu : f.IsStrictlyUnital ιB ι) :
    (N.typeAABoxModuleHom f h h' hf).IsStrictlyUnital fun s => op (ιB s) := by
  refine UngradedAInfinityRightModuleHom.isStrictlyUnital_iff.2 fun n c l s hl => ?_
  rw [typeAABoxModuleHom_map, typeAABoxMap_def,
    (hfu.matrix X).twistedLeftMap_eq_zero _ (l := Fin.rev l) (s := s) (by simp [hl])]

/-- The morphism `f ⊠ id_N` on `M ⊗_I N` is strictly unital for the units `op (ιB s)` of `Bᵐᵒᵖ`
when `f` is strictly unital. -/
theorem isStrictlyUnital_typeAABoxTensorModuleHom [CharP R 2]
    (f : UngradedAInfinityBimoduleHom Mm Mm')
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hMm' : Mm'.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0) (hfu : f.IsStrictlyUnital ιB ι) :
    (N.typeAABoxTensorModuleHom f h h' hf hMm hMm' hι hfu).IsStrictlyUnital fun s => op (ιB s) :=
  (N.isStrictlyUnital_typeAABoxModuleHom f h h' hf hfu).restrict _ _ _

/-- **The identity morphism induces the identity of `M ⊗_I N`**, over a ring of characteristic
two. -/
@[simp]
theorem typeAABoxTensorModuleHom_id [CharP R 2]
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hid : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → (UngradedAInfinityBimoduleHom.id Mm).map i n = 0)
    (hMm : Mm.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0) :
    N.typeAABoxTensorModuleHom (UngradedAInfinityBimoduleHom.id Mm) h h hid hMm hMm hι
        UngradedAInfinityBimoduleHom.isStrictlyUnital_id =
      UngradedAInfinityRightModuleHom.id (N.typeAABoxTensorModule Mm h hMm hι) := by
  ext n c φ
  rw [typeAABoxTensorModuleHom, UngradedAInfinityRightModuleHom.coe_restrict_map_apply,
    typeAABoxModuleHom_id]
  cases n with
  | zero => simp
  | succ n => simp

variable {M'' : Type*} [AddCommGroup M''] [Module R M'']
  {Mm'' : UngradedAInfinityBimodule dB dA M''}

/-- **A composite of strictly unital morphisms induces the composite of the induced morphisms**
of box tensor products over the idempotents, over a ring of characteristic two. With
`TauCeti.TypeDStructure.typeAABoxTensorModuleHom_id`, the box tensor product over the idempotents
with `N` is a functor in the strictly unital type `AA` bimodule. -/
theorem typeAABoxTensorModuleHom_comp [CharP R 2] (g : UngradedAInfinityBimoduleHom Mm' Mm'')
    (f : UngradedAInfinityBimoduleHom Mm Mm')
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (h'' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm''.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hg : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → g.map i n = 0)
    (hgf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → (g.comp f).map i n = 0)
    (hMm : Mm.IsStrictlyUnital ιB ι) (hMm' : Mm'.IsStrictlyUnital ιB ι)
    (hMm'' : Mm''.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0) (hfu : f.IsStrictlyUnital ιB ι)
    (hgu : g.IsStrictlyUnital ιB ι) :
    N.typeAABoxTensorModuleHom (g.comp f) h h'' hgf hMm hMm'' hι (hgu.comp hfu) =
      (N.typeAABoxTensorModuleHom g h' h'' hg hMm' hMm'' hι hgu).comp
        (N.typeAABoxTensorModuleHom f h h' hf hMm hMm' hι hfu) := by
  ext n c φ
  simp only [typeAABoxTensorModuleHom, UngradedAInfinityRightModuleHom.coe_restrict_map_apply,
    UngradedAInfinityRightModuleHom.comp_map_apply, Submodule.coe_sum,
    N.typeAABoxModuleHom_comp g f h h' h'' hf hg]

/-- **A strictly unital homotopy of type `AA` bimodule morphisms induces a homotopy of box tensor
products over the idempotents.** Over a ring of characteristic two, for strictly unital type `AA`
bimodules whose idempotents of `A` are cycles and a strictly unital homotopy `H` between strictly
unital morphisms `f` and `g` from `M` to `M'`, the homotopy between `f ⊠ id_N` and `g ⊠ id_N`
(`TauCeti.TypeDStructure.typeAABoxModuleHomotopy`) restricts to a homotopy between the morphisms
they induce from `M ⊗_I N` to `M' ⊗_I N`. The boundedness hypotheses are those of
`TauCeti.TypeDStructure.typeAABoxModuleHomotopy`. -/
noncomputable def typeAABoxTensorModuleHomotopy [CharP R 2]
    {f g : UngradedAInfinityBimoduleHom Mm Mm'} (H : UngradedAInfinityBimoduleHom.Homotopy f g)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hg : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → g.map i n = 0)
    (hH : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → H.map i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hMm' : Mm'.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0) (hfu : f.IsStrictlyUnital ιB ι)
    (hgu : g.IsStrictlyUnital ιB ι) (hHu : H.IsStrictlyUnital ιB ι) :
    UngradedAInfinityRightModuleHom.Homotopy
      (N.typeAABoxTensorModuleHom f h h' hf hMm hMm' hι hfu)
      (N.typeAABoxTensorModuleHom g h h' hg hMm hMm' hι hgu) :=
  (N.typeAABoxModuleHomotopy H h h' hf hg hH).restrict _ _ _ _ fun n c φ hφ => by
    rw [typeAABoxModuleHomotopy_map]
    exact N.typeAABoxHomotopyMap_mem_typeABoxTensor hHu hfu hgu hMm hMm' hι _ hφ

/-- The component `h_{n+1}(·, c₁, …, cₙ)` of the homotopy induced by `H` on `M ⊗_I N` is the
component `h_{n+1}(unop cₙ, …, unop c₁, ·)` with left inputs in `B`. -/
@[simp]
theorem coe_typeAABoxTensorModuleHomotopy_map_apply [CharP R 2]
    {f g : UngradedAInfinityBimoduleHom Mm Mm'} (H : UngradedAInfinityBimoduleHom.Homotopy f g)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hg : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → g.map i n = 0)
    (hH : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → H.map i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hMm' : Mm'.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0) (hfu : f.IsStrictlyUnital ιB ι)
    (hgu : g.IsStrictlyUnital ιB ι) (hHu : H.IsStrictlyUnital ιB ι) (n : ℕ) (c : Fin n → Bᵐᵒᵖ)
    (φ : N.typeABoxTensor Mm.toRightModule) :
    ((N.typeAABoxTensorModuleHomotopy H h h' hf hg hH hMm hMm' hι hfu hgu hHu).map n c φ :
        X → M') =
      N.typeAABoxHomotopyMap H n (fun l => unop (c (Fin.rev l))) φ := by
  rw [typeAABoxTensorModuleHomotopy,
    UngradedAInfinityRightModuleHom.Homotopy.coe_restrict_map_apply, typeAABoxModuleHomotopy_map]

end Hom

/-! ### Homotopy invariance in the bimodule -/

section Invariance

variable (N : TypeDStructure dA ι X)

/-- **Homotopy invariance of the box tensor product over the idempotents in the type `AA`
bimodule.** Over a ring of characteristic two, let `A` be a differential algebra whose
idempotents `ι s` are cycles, `M` and `M'` strictly unital type `AA` bimodules, `f` from `M` to
`M'` and `g` from `M'` to `M` strictly unital morphisms and `H` a strictly unital homotopy between
`g ∘ f` and the identity of `M`. If `N` is bounded, or if, for each number of left inputs, the
operations of `M` and `M'`, the components of `f`, `g` and `H` vanish from some number of right
inputs on, then the composite `(g ⊠ id_N) ∘ (f ⊠ id_N)` of the morphisms of `A∞` modules over
`Bᵐᵒᵖ` induced on the box tensor products over the idempotents is homotopic to the identity of
`M ⊗_I N`. Applied also with the roles of `M` and `M'` exchanged, a homotopy equivalence of
strictly unital type `AA` bimodules, given by strictly unital morphisms and homotopies, induces a
homotopy equivalence `M ⊗_I N ≃ M' ⊗_I N` of `A∞` modules over `Bᵐᵒᵖ`. -/
noncomputable def typeAABoxTensorModuleHomotopyId [CharP R 2]
    {f : UngradedAInfinityBimoduleHom Mm Mm'} {g : UngradedAInfinityBimoduleHom Mm' Mm}
    (H : UngradedAInfinityBimoduleHom.Homotopy (g.comp f) (UngradedAInfinityBimoduleHom.id Mm))
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hg : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → g.map i n = 0)
    (hH : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → H.map i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hMm' : Mm'.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0) (hfu : f.IsStrictlyUnital ιB ι)
    (hgu : g.IsStrictlyUnital ιB ι) (hHu : H.IsStrictlyUnital ιB ι) :
    UngradedAInfinityRightModuleHom.Homotopy
      ((N.typeAABoxTensorModuleHom g h' h hg hMm' hMm hι hgu).comp
        (N.typeAABoxTensorModuleHom f h h' hf hMm hMm' hι hfu))
      (UngradedAInfinityRightModuleHom.id (N.typeAABoxTensorModule Mm h hMm hι)) :=
  -- The composite and the identity are bounded whenever `f` and `g` are.
  have hgf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → (g.comp f).map i n = 0 :=
    hf.elim Or.inl fun hf => hg.imp id (g.exists_comp_map_eq_zero f hf)
  have hid :
      N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → (UngradedAInfinityBimoduleHom.id Mm).map i n = 0 :=
    Or.inr fun _ => ⟨1, fun _ hn => UngradedAInfinityBimoduleHom.id_map_eq_zero (by omega)⟩
  (UngradedAInfinityRightModuleHom.Homotopy.ofEq
      (N.typeAABoxTensorModuleHom_comp g f h h' h hf hg hgf hMm hMm' hMm hι hfu hgu).symm).trans <|
    (N.typeAABoxTensorModuleHomotopy H h h hgf hid hH hMm hMm hι (hgu.comp hfu)
      UngradedAInfinityBimoduleHom.isStrictlyUnital_id hHu).trans <|
    UngradedAInfinityRightModuleHom.Homotopy.ofEq (N.typeAABoxTensorModuleHom_id h hid hMm hι)

/-- The component `h_{n+1}(·, c₁, …, cₙ)` of the homotopy between `(g ⊠ id_N) ∘ (f ⊠ id_N)` and
the identity of `M ⊗_I N` is the component `h_{n+1}(unop cₙ, …, unop c₁, ·)` induced by `H`, with
left inputs in `B`. -/
@[simp]
theorem coe_typeAABoxTensorModuleHomotopyId_map_apply [CharP R 2]
    {f : UngradedAInfinityBimoduleHom Mm Mm'} {g : UngradedAInfinityBimoduleHom Mm' Mm}
    (H : UngradedAInfinityBimoduleHom.Homotopy (g.comp f) (UngradedAInfinityBimoduleHom.id Mm))
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hg : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → g.map i n = 0)
    (hH : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → H.map i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hMm' : Mm'.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0) (hfu : f.IsStrictlyUnital ιB ι)
    (hgu : g.IsStrictlyUnital ιB ι) (hHu : H.IsStrictlyUnital ιB ι) (n : ℕ) (c : Fin n → Bᵐᵒᵖ)
    (φ : N.typeABoxTensor Mm.toRightModule) :
    ((N.typeAABoxTensorModuleHomotopyId H h h' hf hg hH hMm hMm' hι hfu hgu hHu).map n c φ :
        X → M) =
      N.typeAABoxHomotopyMap H n (fun l => unop (c (Fin.rev l))) φ := by
  simp [typeAABoxTensorModuleHomotopyId]

end Invariance

end TypeDStructure

end TauCeti

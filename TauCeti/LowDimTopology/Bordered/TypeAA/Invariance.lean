/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Hom.StrictUnit
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded.Restrict
public import TauCeti.LowDimTopology.Bordered.TypeAA.BoxTypeD

/-!
# Homotopy invariance of the type `AA` box tensor product in the bimodule

Let `M` and `M'` be strictly unital type `AA` bimodules `_B M_A` and `_B M'_A` over a ring of
characteristic two, whose idempotents `ι s` of `A` are cycles, and `N` a type `D` structure over `A`
with generators `X`. The box tensor product proper is the submodule `M ⊗_I N` of row vectors over
the idempotents, an `A∞` module over `Bᵐᵒᵖ` (`TauCeti.TypeDStructure.typeAABoxTensorModule`), cut
out of the module `M ⊠ N` on all row vectors `X → M` (`TauCeti.TypeDStructure.typeAABoxModule`). A
morphism `f` of type `AA` bimodules from `M` to `M'` induces a morphism from `M ⊠ N` to `M' ⊠ N`
(`TauCeti.TypeDStructure.typeAABoxModuleHom`), and a homotopy between morphisms induces a homotopy
(`TauCeti.TypeDStructure.typeAABoxModuleHomotopy`). This file restricts both to the box tensor
products over the idempotents when the morphisms and homotopies are strictly unital
(`TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital`), as those of bordered Floer theory are,
and shows that `M ⊗_I N` is homotopy invariant in the type `AA` bimodule `M`. Its invariance in the
type `D` structure is `TauCeti.TypeDStructure.typeAABoxTensorHomotopyId`.

**Restriction.** The `z`-component of the component
`f_{i+1}(b, φ) = ∑_k (f_{i,1,k} ⊗ 1)(b, φ ⊗ δ^k)` of the induced morphism is a sum of terms
`f_{i,1,k}(b, φ x₀, δ x₀ x₁, …, δ xₖ₋₁ z)`. For `k ≥ 1` the idempotent `ι (idem z)` is a right
unit for the last input, and for `k = 0` it acts on `φ z`; for strictly unital `M`, `M'` and `f`
these terms are fixed by `m'_{0,1,1}(·, ι (idem z))` as soon as `m_{0,1,1}(φ z, ι (idem z)) = φ z`
(`TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital.act_zero_one_matrix_twistedLeftMap_apply`).
So the components send `M ⊗_I N` into `M' ⊗_I N`
(`TauCeti.TypeDStructure.typeAABoxMap_mem_typeABoxTensor`) and restrict to a morphism of `A∞`
modules over `Bᵐᵒᵖ` (`TauCeti.TypeDStructure.typeAABoxTensorModuleHom`), and likewise for a
strictly unital homotopy between strictly unital morphisms
(`TauCeti.TypeDStructure.typeAABoxTensorModuleHomotopy`). The restrictions are strictly unital for
the units of `B`.

**Functoriality.** The restriction of the morphism induced by the identity is the identity
(`TauCeti.TypeDStructure.typeAABoxTensorModuleHom_id`), and that of a composite is the composite
of the restrictions (`TauCeti.TypeDStructure.typeAABoxTensorModuleHom_comp`), from the same facts
on all row vectors (`TauCeti.TypeDStructure.typeAABoxModuleHom_id`,
`TauCeti.TypeDStructure.typeAABoxModuleHom_comp`).

**Homotopy invariance.** Let `f` from `M` to `M'` and `g` from `M'` to `M` be strictly unital
morphisms and `H` a strictly unital homotopy between `g ∘ f` and the identity of `M`. Composing
the functoriality with the restricted homotopy induced by `H`, the composite of the morphisms
induced by `f` and `g` on the box tensor products over the idempotents is homotopic to the identity
of `M ⊗_I N` (`TauCeti.TypeDStructure.typeAABoxTensorModuleHomotopyId`). With the same statement
for `M'`, a homotopy equivalence of strictly unital type `AA` bimodules, given by strictly unital
morphisms and homotopies, induces a homotopy equivalence `M ⊗_I N ≃ M' ⊗_I N` of `A∞` modules
over `Bᵐᵒᵖ`.

## Main definitions

* `TauCeti.TypeDStructure.typeAABoxTensorModuleHom`: for a strictly unital morphism `f` from `M`
  to `M'`, the morphism `f ⊠ id_N` from `M ⊗_I N` to `M' ⊗_I N`.
* `TauCeti.TypeDStructure.typeAABoxTensorModuleHomotopy`: for a strictly unital homotopy `H`
  between strictly unital morphisms `f` and `g`, the homotopy between the restricted morphisms of
  `f` and `g`.
* `TauCeti.TypeDStructure.typeAABoxTensorModuleHomotopyId`: for strictly unital morphisms `f` and
  `g` and a strictly unital homotopy between `g ∘ f` and the identity, the homotopy between the
  composite of the restricted morphisms and the identity of `M ⊗_I N`.

## Main results

* `TauCeti.TypeDStructure.typeAABoxMap_mem_typeABoxTensor`,
  `TauCeti.TypeDStructure.typeAABoxHomotopyMap_mem_typeABoxTensor`: the components induced by a
  strictly unital morphism or homotopy send `M ⊗_I N` into `M' ⊗_I N`.
* `TauCeti.TypeDStructure.typeAABoxTensorModuleHom_id`,
  `TauCeti.TypeDStructure.typeAABoxTensorModuleHom_comp`: functoriality of the restriction.
* `TauCeti.TypeDStructure.isStrictlyUnital_typeAABoxTensorModuleHom`,
  `TauCeti.TypeDStructure.isStrictlyUnital_typeAABoxTensorModuleHomotopy`: the restrictions are
  strictly unital for the units of `B`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (the box tensor product of a type `AA` bimodule with a type `D` structure, and its invariance
  under homotopy equivalences of either factor).
-/

public section

open MulOpposite

namespace TauCeti

namespace TypeDStructure

variable {R A B M M' : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {dA : A →ₗ[R] A}
  {dB : B →ₗ[R] B} {S : Type*} {ι : S → A} {T : Type*} {ιB : T → B} {X : Type*} [Fintype X]
  [DecidableEq X] (N : TypeDStructure dA ι X) {Mm : UngradedAInfinityBimodule dB dA M}
  {Mm' : UngradedAInfinityBimodule dB dA M'}

/-! ### The components preserve the box tensor products over the idempotents -/

section Mem

variable [CharP R 2] (hMm : Mm.IsStrictlyUnital ιB ι) (hMm' : Mm'.IsStrictlyUnital ιB ι)
  (hι : ∀ s, dA (ι s) = 0)
include hMm hMm' hι

/-- **The components induced by a strictly unital morphism preserve the box tensor products over
the idempotents.** Let `M` and `M'` be strictly unital type `AA` bimodules over a ring of
characteristic two, whose idempotents `ι s` of `A` are cycles, and `f` a strictly unital morphism
from `M` to `M'`. If a row vector `φ` lies in `M ⊗_I N`, so does every component
`f_{i+1}(b₁, …, bᵢ, φ)` of the induced morphism from `M ⊠ N` to `M' ⊠ N`, in `M' ⊗_I N`. -/
theorem typeAABoxMap_mem_typeABoxTensor {f : UngradedAInfinityBimoduleHom Mm Mm'}
    (hfu : f.IsStrictlyUnital ιB ι) {i : ℕ} (b : Fin i → B) {φ : X → M}
    (hφ : φ ∈ N.typeABoxTensor Mm.toRightModule) :
    N.typeAABoxMap f i b φ ∈ N.typeABoxTensor Mm'.toRightModule :=
  mem_typeABoxTensor_iff.2 fun z => by
    rw [UngradedAInfinityBimodule.toRightModule_act, typeAABoxMap_def]
    exact hfu.act_zero_one_matrix_twistedLeftMap_apply hMm hMm' X (hι _)
      (fun y => N.coeff_mul_idem y z) b
      (by rw [← UngradedAInfinityBimodule.toRightModule_act]; exact mem_typeABoxTensor_iff.1 hφ z)

/-- **The components induced by a strictly unital homotopy preserve the box tensor products over
the idempotents.** Under the hypotheses of `TauCeti.TypeDStructure.typeAABoxMap_mem_typeABoxTensor`,
for a strictly unital homotopy `H` between strictly unital morphisms `f` and `g` from `M` to `M'`,
every component `h_{i+1}(b₁, …, bᵢ, φ)` of the induced homotopy lies in `M' ⊗_I N` when `φ` lies in
`M ⊗_I N`. -/
theorem typeAABoxHomotopyMap_mem_typeABoxTensor {f g : UngradedAInfinityBimoduleHom Mm Mm'}
    (hfu : f.IsStrictlyUnital ιB ι) (hgu : g.IsStrictlyUnital ιB ι)
    {H : UngradedAInfinityBimoduleHom.Homotopy f g} (hHu : H.IsStrictlyUnital ιB ι) {i : ℕ}
    (b : Fin i → B) {φ : X → M} (hφ : φ ∈ N.typeABoxTensor Mm.toRightModule) :
    N.typeAABoxHomotopyMap H i b φ ∈ N.typeABoxTensor Mm'.toRightModule :=
  mem_typeABoxTensor_iff.2 fun z => by
    rw [UngradedAInfinityBimodule.toRightModule_act, typeAABoxHomotopyMap_def]
    exact hHu.act_zero_one_matrix_twistedLeftMap_apply hfu hgu hMm hMm' X (hι _)
      (fun y => N.coeff_mul_idem y z) b
      (by rw [← UngradedAInfinityBimodule.toRightModule_act]; exact mem_typeABoxTensor_iff.1 hφ z)

end Mem

/-! ### Strict units of the induced morphisms and homotopies -/

section StrictUnit

/-- **The morphism induced by a strictly unital morphism is strictly unital** for the units
`op (ιB s)` of `Bᵐᵒᵖ`: its components vanish on a unit left input. -/
theorem isStrictlyUnital_typeAABoxModuleHom (f : UngradedAInfinityBimoduleHom Mm Mm')
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0) (hfu : f.IsStrictlyUnital ιB ι) :
    (N.typeAABoxModuleHom f h h' hf).IsStrictlyUnital fun s => op (ιB s) := by
  refine UngradedAInfinityRightModuleHom.isStrictlyUnital_iff.2 fun n c l s hl => ?_
  have hb : unop (c (Fin.rev (Fin.rev l))) = ιB s := by rw [Fin.rev_rev, hl, unop_op]
  rw [typeAABoxModuleHom_map, typeAABoxMap_def,
    (hfu.matrix X).twistedLeftMap_eq_zero N.coeff (l := Fin.rev l) hb]

/-- **The homotopy induced by a strictly unital homotopy is strictly unital** for the units
`op (ιB s)` of `Bᵐᵒᵖ`: its components vanish on a unit left input. -/
theorem isStrictlyUnital_typeAABoxModuleHomotopy {f g : UngradedAInfinityBimoduleHom Mm Mm'}
    (H : UngradedAInfinityBimoduleHom.Homotopy f g)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hg : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → g.map i n = 0)
    (hH : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → H.map i n = 0) (hHu : H.IsStrictlyUnital ιB ι) :
    (N.typeAABoxModuleHomotopy H h h' hf hg hH).IsStrictlyUnital fun s => op (ιB s) := by
  refine UngradedAInfinityRightModuleHom.Homotopy.isStrictlyUnital_iff.2 fun n c l s hl => ?_
  have hb : unop (c (Fin.rev (Fin.rev l))) = ιB s := by rw [Fin.rev_rev, hl, unop_op]
  rw [typeAABoxModuleHomotopy_map, typeAABoxHomotopyMap_def,
    (hHu.matrix X).twistedLeftMap_eq_zero N.coeff (l := Fin.rev l) hb]

end StrictUnit

/-! ### Restriction to the box tensor products over the idempotents -/

section Restrict

variable [CharP R 2]

/-- **A strictly unital morphism of type `AA` bimodules induces a morphism of box tensor products
over the idempotents.** For strictly unital type `AA` bimodules `M` and `M'` over a ring of
characteristic two whose idempotents of `A` are cycles, and a strictly unital morphism `f` from `M`
to `M'`, the morphism `f ⊠ id_N` from `M ⊠ N` to `M' ⊠ N`
(`TauCeti.TypeDStructure.typeAABoxModuleHom`) restricts to a morphism of `A∞` modules over `Bᵐᵒᵖ`
from `M ⊗_I N` to `M' ⊗_I N`. The boundedness hypotheses are those of
`TauCeti.TypeDStructure.typeAABoxModuleHom`. -/
noncomputable def typeAABoxTensorModuleHom (f : UngradedAInfinityBimoduleHom Mm Mm')
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hMm' : Mm'.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0)
    (hfu : f.IsStrictlyUnital ιB ι) :
    UngradedAInfinityRightModuleHom (N.typeAABoxTensorModule Mm h hMm hι)
      (N.typeAABoxTensorModule Mm' h' hMm' hι) :=
  (N.typeAABoxModuleHom f h h' hf).restrict
    (fun n c φ => by rw [coe_typeAABoxTensorModule_act_apply, typeAABoxModule_act])
    (fun n c φ => by rw [coe_typeAABoxTensorModule_act_apply, typeAABoxModule_act])
    fun n c φ hφ => by
      rw [typeAABoxModuleHom_map]
      exact N.typeAABoxMap_mem_typeABoxTensor hMm hMm' hι hfu _ hφ

/-- The component `f_{n+1}(·, c₁, …, cₙ)` of `f ⊠ id_N` on `M ⊗_I N` is the component
`f_{n+1}(unop cₙ, …, unop c₁, ·)` with left inputs in `B`. -/
@[simp]
theorem coe_typeAABoxTensorModuleHom_map_apply (f : UngradedAInfinityBimoduleHom Mm Mm')
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hMm' : Mm'.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0) (hfu : f.IsStrictlyUnital ιB ι)
    (n : ℕ) (c : Fin n → Bᵐᵒᵖ) (φ : N.typeABoxTensor Mm.toRightModule) :
    ((N.typeAABoxTensorModuleHom f h h' hf hMm hMm' hι hfu).map n c φ : X → M') =
      N.typeAABoxMap f n (fun l => unop (c (Fin.rev l))) φ := by
  rw [typeAABoxTensorModuleHom, UngradedAInfinityRightModuleHom.coe_restrict_map_apply,
    typeAABoxModuleHom_map]

/-- The morphism `f ⊠ id_N` on `M ⊗_I N` is strictly unital for the units `op (ιB s)` of
`Bᵐᵒᵖ`. -/
theorem isStrictlyUnital_typeAABoxTensorModuleHom (f : UngradedAInfinityBimoduleHom Mm Mm')
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hMm' : Mm'.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0)
    (hfu : f.IsStrictlyUnital ιB ι) :
    (N.typeAABoxTensorModuleHom f h h' hf hMm hMm' hι hfu).IsStrictlyUnital fun s => op (ιB s) :=
  (N.isStrictlyUnital_typeAABoxModuleHom f h h' hf hfu).restrict _ _ _

/-- **The identity morphism induces the identity of `M ⊗_I N`.** -/
@[simp]
theorem typeAABoxTensorModuleHom_id (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hid : N.IsBounded ∨
      ∀ i, ∃ K, ∀ n, K ≤ n → (UngradedAInfinityBimoduleHom.id Mm).map i n = 0)
    (hMm : Mm.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0) :
    N.typeAABoxTensorModuleHom (UngradedAInfinityBimoduleHom.id Mm) h h hid hMm hMm hι
        (UngradedAInfinityBimoduleHom.isStrictlyUnital_id Mm) =
      UngradedAInfinityRightModuleHom.id (N.typeAABoxTensorModule Mm h hMm hι) := by
  ext n c φ
  rw [coe_typeAABoxTensorModuleHom_map_apply,
    ← N.typeAABoxModuleHom_map (UngradedAInfinityBimoduleHom.id Mm) h h hid n c,
    typeAABoxModuleHom_id]
  cases n <;> simp

/-- **The morphism induced by a composite is the composite of the induced morphisms** on the box
tensor products over the idempotents, for strictly unital morphisms `f` from `M` to `M'` and `g`
from `M'` to `M''`. -/
theorem typeAABoxTensorModuleHom_comp {M'' : Type*} [AddCommGroup M''] [Module R M'']
    {Mm'' : UngradedAInfinityBimodule dB dA M''} (g : UngradedAInfinityBimoduleHom Mm' Mm'')
    (f : UngradedAInfinityBimoduleHom Mm Mm')
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (h'' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm''.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hg : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → g.map i n = 0)
    (hgf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → (g.comp f).map i n = 0)
    (hMm : Mm.IsStrictlyUnital ιB ι) (hMm' : Mm'.IsStrictlyUnital ιB ι)
    (hMm'' : Mm''.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0)
    (hfu : f.IsStrictlyUnital ιB ι) (hgu : g.IsStrictlyUnital ιB ι) :
    N.typeAABoxTensorModuleHom (g.comp f) h h'' hgf hMm hMm'' hι (hgu.comp hfu) =
      (N.typeAABoxTensorModuleHom g h' h'' hg hMm' hMm'' hι hgu).comp
        (N.typeAABoxTensorModuleHom f h h' hf hMm hMm' hι hfu) := by
  ext n c φ
  rw [coe_typeAABoxTensorModuleHom_map_apply,
    ← N.typeAABoxModuleHom_map (g.comp f) h h'' hgf n c,
    N.typeAABoxModuleHom_comp g f h h' h'' hf hg]
  simp [UngradedAInfinityRightModuleHom.comp_map_apply]

/-- **A strictly unital homotopy induces a homotopy of morphisms of box tensor products over the
idempotents.** For strictly unital type `AA` bimodules over a ring of characteristic two whose
idempotents of `A` are cycles, and a strictly unital homotopy `H` between strictly unital
morphisms `f` and `g` from `M` to `M'`, the homotopy between `f ⊠ id_N` and `g ⊠ id_N`
(`TauCeti.TypeDStructure.typeAABoxModuleHomotopy`) restricts to a homotopy between the morphisms
they induce from `M ⊗_I N` to `M' ⊗_I N`. -/
noncomputable def typeAABoxTensorModuleHomotopy {f g : UngradedAInfinityBimoduleHom Mm Mm'}
    (H : UngradedAInfinityBimoduleHom.Homotopy f g)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hg : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → g.map i n = 0)
    (hH : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → H.map i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hMm' : Mm'.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0)
    (hfu : f.IsStrictlyUnital ιB ι) (hgu : g.IsStrictlyUnital ιB ι)
    (hHu : H.IsStrictlyUnital ιB ι) :
    UngradedAInfinityRightModuleHom.Homotopy
      (N.typeAABoxTensorModuleHom f h h' hf hMm hMm' hι hfu)
      (N.typeAABoxTensorModuleHom g h h' hg hMm hMm' hι hgu) :=
  (N.typeAABoxModuleHomotopy H h h' hf hg hH).restrict _ _ _ _ fun n c φ hφ => by
    rw [typeAABoxModuleHomotopy_map]
    exact N.typeAABoxHomotopyMap_mem_typeABoxTensor hMm hMm' hι hfu hgu hHu _ hφ

/-- The component `h_{n+1}(·, c₁, …, cₙ)` of the homotopy induced by `H` on `M ⊗_I N` is the
component `h_{n+1}(unop cₙ, …, unop c₁, ·)` with left inputs in `B`. -/
@[simp]
theorem coe_typeAABoxTensorModuleHomotopy_map_apply {f g : UngradedAInfinityBimoduleHom Mm Mm'}
    (H : UngradedAInfinityBimoduleHom.Homotopy f g)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hg : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → g.map i n = 0)
    (hH : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → H.map i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hMm' : Mm'.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0)
    (hfu : f.IsStrictlyUnital ιB ι) (hgu : g.IsStrictlyUnital ιB ι)
    (hHu : H.IsStrictlyUnital ιB ι) (n : ℕ) (c : Fin n → Bᵐᵒᵖ)
    (φ : N.typeABoxTensor Mm.toRightModule) :
    ((N.typeAABoxTensorModuleHomotopy H h h' hf hg hH hMm hMm' hι hfu hgu hHu).map n c φ :
        X → M') =
      N.typeAABoxHomotopyMap H n (fun l => unop (c (Fin.rev l))) φ := by
  rw [typeAABoxTensorModuleHomotopy,
    UngradedAInfinityRightModuleHom.Homotopy.coe_restrict_map_apply, typeAABoxModuleHomotopy_map]

/-- The homotopy induced by `H` on `M ⊗_I N` is strictly unital for the units `op (ιB s)` of
`Bᵐᵒᵖ`. -/
theorem isStrictlyUnital_typeAABoxTensorModuleHomotopy
    {f g : UngradedAInfinityBimoduleHom Mm Mm'} (H : UngradedAInfinityBimoduleHom.Homotopy f g)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hg : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → g.map i n = 0)
    (hH : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → H.map i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hMm' : Mm'.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0)
    (hfu : f.IsStrictlyUnital ιB ι) (hgu : g.IsStrictlyUnital ιB ι)
    (hHu : H.IsStrictlyUnital ιB ι) :
    (N.typeAABoxTensorModuleHomotopy H h h' hf hg hH hMm hMm' hι hfu hgu hHu).IsStrictlyUnital
      fun s => op (ιB s) :=
  (N.isStrictlyUnital_typeAABoxModuleHomotopy H h h' hf hg hH hHu).restrict _ _ _ _ _

end Restrict

/-! ### Homotopy invariance in the type `AA` bimodule -/

section Invariance

variable [CharP R 2]

/-- **Homotopy invariance of the box tensor product over the idempotents in the type `AA`
bimodule.** Over a ring of characteristic two, let `A` be an algebra whose idempotents `ι s` are
cycles, `M` and `M'` strictly unital type `AA` bimodules, `f` from `M` to `M'` and `g` from `M'`
to `M` strictly unital morphisms and `H` a strictly unital homotopy between `g ∘ f` and the
identity of `M`. If `N` is bounded, or if, for each number of left inputs, the operations of `M`
and `M'` and the components of `f`, `g` and `H` vanish from some number of right inputs on, then the
composite `(g ⊠ id_N) ∘ (f ⊠ id_N)` of the morphisms of `A∞` modules over `Bᵐᵒᵖ` induced on the
box tensor products over the idempotents is homotopic to the identity of `M ⊗_I N`. Applied also
with the roles of `M` and `M'` exchanged, a homotopy equivalence of strictly unital type `AA`
bimodules, given by strictly unital morphisms and homotopies, induces a homotopy equivalence
`M ⊗_I N ≃ M' ⊗_I N` of `A∞` modules over `Bᵐᵒᵖ`. -/
noncomputable def typeAABoxTensorModuleHomotopyId {f : UngradedAInfinityBimoduleHom Mm Mm'}
    {g : UngradedAInfinityBimoduleHom Mm' Mm}
    (H : UngradedAInfinityBimoduleHom.Homotopy (g.comp f) (UngradedAInfinityBimoduleHom.id Mm))
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hg : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → g.map i n = 0)
    (hH : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → H.map i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hMm' : Mm'.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0)
    (hfu : f.IsStrictlyUnital ιB ι) (hgu : g.IsStrictlyUnital ιB ι)
    (hHu : H.IsStrictlyUnital ιB ι) :
    UngradedAInfinityRightModuleHom.Homotopy
      ((N.typeAABoxTensorModuleHom g h' h hg hMm' hMm hι hgu).comp
        (N.typeAABoxTensorModuleHom f h h' hf hMm hMm' hι hfu))
      (UngradedAInfinityRightModuleHom.id (N.typeAABoxTensorModule Mm h hMm hι)) :=
  -- The bounds for the composite and for the identity, whose components with a right input vanish.
  have hgf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → (g.comp f).map i n = 0 :=
    hf.elim Or.inl fun hf => hg.imp id (g.exists_comp_map_eq_zero f hf)
  have hid : N.IsBounded ∨
      ∀ i, ∃ K, ∀ n, K ≤ n → (UngradedAInfinityBimoduleHom.id Mm).map i n = 0 :=
    Or.inr fun _ => ⟨1, fun _ hn => UngradedAInfinityBimoduleHom.id_map_eq_zero (by omega)⟩
  (UngradedAInfinityRightModuleHom.Homotopy.ofEq
      (N.typeAABoxTensorModuleHom_comp g f h h' h hf hg hgf hMm hMm' hMm hι hfu hgu).symm).trans <|
    (N.typeAABoxTensorModuleHomotopy H h h hgf hid hH hMm hMm hι (hgu.comp hfu)
      (UngradedAInfinityBimoduleHom.isStrictlyUnital_id Mm) hHu).trans <|
    UngradedAInfinityRightModuleHom.Homotopy.ofEq (N.typeAABoxTensorModuleHom_id h hid hMm hι)

/-- The component `h_{n+1}(·, c₁, …, cₙ)` of the homotopy between `(g ⊠ id_N) ∘ (f ⊠ id_N)` and
the identity of `M ⊗_I N` is the component `h_{n+1}(unop cₙ, …, unop c₁, ·)` induced by `H`. -/
@[simp]
theorem coe_typeAABoxTensorModuleHomotopyId_map_apply {f : UngradedAInfinityBimoduleHom Mm Mm'}
    {g : UngradedAInfinityBimoduleHom Mm' Mm}
    (H : UngradedAInfinityBimoduleHom.Homotopy (g.comp f) (UngradedAInfinityBimoduleHom.id Mm))
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hf : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hg : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → g.map i n = 0)
    (hH : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → H.map i n = 0) (hMm : Mm.IsStrictlyUnital ιB ι)
    (hMm' : Mm'.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0)
    (hfu : f.IsStrictlyUnital ιB ι) (hgu : g.IsStrictlyUnital ιB ι)
    (hHu : H.IsStrictlyUnital ιB ι) (n : ℕ) (c : Fin n → Bᵐᵒᵖ)
    (φ : N.typeABoxTensor Mm.toRightModule) :
    ((N.typeAABoxTensorModuleHomotopyId H h h' hf hg hH hMm hMm' hι hfu hgu hHu).map n c φ :
        X → M) =
      N.typeAABoxHomotopyMap H n (fun l => unop (c (Fin.rev l))) φ := by
  simp [typeAABoxTensorModuleHomotopyId]

end Invariance

end TypeDStructure

end TauCeti

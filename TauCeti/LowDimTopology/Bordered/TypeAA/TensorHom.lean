/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeAA.Morphism

/-!
# Morphisms of type `AA` box tensor products over the idempotents

Let `M` be a strictly unital type `AA` bimodule `_B M_A` over a ring of characteristic two, whose
idempotents `ι s` of `A` are cycles, and `N`, `N'` type `D` structures over `A` with generators `X`
and `X'`. The box tensor product proper is the submodule `M ⊗_I N` of row vectors over the
idempotents, an `A∞` module over `Bᵐᵒᵖ` (`TauCeti.TypeDStructure.typeAABoxTensorModule`), cut out of
the module `M ⊠ N` on all row vectors `X → M` (`TauCeti.TypeDStructure.typeAABoxModule`). A
homomorphism `F` from `N` to `N'` of type `D` structures induces a morphism `id_M ⊠ F` from `M ⊠ N`
to `M ⊠ N'` (`TauCeti.TypeDStructure.typeAABoxHom`), and a homotopy between homomorphisms induces a
homotopy (`TauCeti.TypeDStructure.typeAABoxHomotopy`). This file restricts both to the box tensor
products over the idempotents, and shows that there the identity morphism of `N` induces the
identity morphism of `M ⊗_I N`, which fails on all row vectors.

**Restriction.** The `z`-component of `f_{i+1}(b, φ)` (`TauCeti.TypeDStructure.typeAABoxMapAct`)
sums operations of `M` whose last right input is an entry of the column `z` of `F` or of the
coefficient matrix of `N'`, and these entries are fixed by right multiplication with the idempotent
of `z`. So `m_{0,1,1}(·, ι (idem z))` fixes that component, for every row vector `φ`
(`TauCeti.TypeDStructure.typeAABoxMapAct_mem_typeABoxTensor`). The components of `id_M ⊠ F`
therefore send `M ⊗_I N` into `M ⊗_I N'`, and restrict to a morphism of `A∞` modules over `Bᵐᵒᵖ`
(`TauCeti.TypeDStructure.typeAABoxTensorHom`), through the restriction of morphisms to submodules
whose operations are those of the ambient modules
(`TauCeti.UngradedAInfinityRightModuleHom.restrict`). In the same way a homotopy `∂H = F + G` whose
matrix `H` is itself a morphism of type `D` structures restricts to a homotopy
(`TauCeti.TypeDStructure.typeAABoxTensorHomotopy`).

**The identity.** For the identity morphism `I` of `N`, the diagonal matrix of the idempotents, the
components of `id_M ⊠ I` with at least one left input vanish: every path from `X` to the second copy
of `X` steps through an entry of `I`, which is zero or an idempotent, and a strictly unital bimodule
kills its operations with a left input and an idempotent right input
(`TauCeti.TypeDStructure.typeAABoxMapAct_idMorphism_eq_zero`). The component without left input is
the map induced by `I` on the type `A` box tensor products, the action `m_{0,1,1}(φ z, ι (idem z))`
of the idempotents, which is the identity exactly on `M ⊗_I N`. Hence `id_M ⊠ I` restricts to the
identity morphism of `M ⊗_I N` (`TauCeti.TypeDStructure.typeAABoxTensorHom_idMorphism`). Together
with the compatibility of `id_M ⊠ ·` with composition up to homotopy, this is what makes a homotopy
equivalence of type `D` structures induce a homotopy equivalence of box tensor products over the
idempotents.

## Main definitions

* `TauCeti.TypeDStructure.typeAABoxTensorHom`: for a homomorphism `F` from `N` to `N'`, the
  morphism `id_M ⊠ F` from `M ⊗_I N` to `M ⊗_I N'`.
* `TauCeti.TypeDStructure.typeAABoxTensorHomotopy`: for a morphism `H` with `∂H = F + G`, the
  homotopy between the restricted morphisms of `F` and `G`.

## Main results

* `TauCeti.TypeDStructure.typeAABoxMapAct_mem_typeABoxTensor`: the components of `id_M ⊠ F` take
  values in `M ⊗_I N'`.
* `TauCeti.TypeDStructure.typeAABoxMapAct_idMorphism_eq_zero`: the components of `id_M ⊠ I` with
  at least one left input vanish.
* `TauCeti.TypeDStructure.typeAABoxTensorHom_idMorphism`: the identity morphism of `N` induces the
  identity morphism of `M ⊗_I N`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. **19** (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3 (box tensor products of type `AA`
  bimodules with type `D` structures, and their functoriality in the type `D` structure).
-/

public section

open Finset MulOpposite

namespace TauCeti

namespace TypeDStructure

variable {R A B M : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ι : S → A}
  {T : Type*} {ιB : T → B} {X X' : Type*} [Fintype X] [DecidableEq X] [Fintype X']
  [DecidableEq X']

/-- **The components of `id_M ⊠ F` take values in `M ⊗_I N'`.** Let `M` be a strictly unital type
`AA` bimodule over a ring of characteristic two whose idempotents `ι s` of `A` are cycles, and `F` a
morphism from `N` to `N'`. Then for every row vector `φ : X → M`, not necessarily in `M ⊗_I N`, the
row vector `f_{i+1}(b₁, …, bᵢ, φ)` is fixed by `m_{0,1,1}(·, ι (idem z))` in each component `z`: the
last right input of each of its terms is an entry of the column `z` of `F` or of the coefficient
matrix of `N'`, and the idempotent of `z` is a right unit for it. -/
theorem typeAABoxMapAct_mem_typeABoxTensor [CharP R 2] (N : TypeDStructure dA ι X)
    (N' : TypeDStructure dA ι X') {Mm : UngradedAInfinityBimodule dB dA M}
    (hMm : Mm.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0) {F : Matrix X X' A}
    (hF : F ∈ morphisms N N') {i : ℕ} (b : Fin i → B) (φ : X → M) :
    typeAABoxMapAct N N' Mm F i b φ ∈ N'.typeABoxTensor Mm.toRightModule :=
  mem_typeABoxTensor_iff.2 fun z => by
    rw [UngradedAInfinityBimodule.toRightModule_act, typeAABoxMapAct_apply]
    refine hMm.act_zero_one_matrix_twistedLeftAct_apply (X ⊕ X') (hι _) ?_ b (by simp)
    rintro (x | x)
    · simpa using (mem_morphisms_iff.mp hF x z).2
    · simpa using N'.coeff_mul_idem x z

/-! ### The induced morphism and homotopy -/

section Hom

variable (N : TypeDStructure dA ι X) (N' : TypeDStructure dA ι X')
  (Mm : UngradedAInfinityBimodule dB dA M) (F : Matrix X X' A) (hF : F ∈ morphisms N N')
  (hF' : morphismDifferential N N' F = 0)
  (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
  (h' : N'.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
  (hC : (cone N N' F hF hF').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
  (hMm : Mm.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0)

include hC in
/-- **A homomorphism of type `D` structures induces a morphism of box tensor products over the
idempotents.** For a strictly unital type `AA` bimodule `M` over a ring of characteristic two whose
idempotents of `A` are cycles, and a homomorphism `F` from `N` to `N'`, the morphism `id_M ⊠ F` from
`M ⊠ N` to `M ⊠ N'` (`TauCeti.TypeDStructure.typeAABoxHom`) restricts to a morphism of `A∞`
modules over `Bᵐᵒᵖ` from `M ⊗_I N` to `M ⊗_I N'`. The boundedness hypotheses are those of
`TauCeti.TypeDStructure.typeAABoxHom`. -/
noncomputable def typeAABoxTensorHom [CharP R 2] :
    UngradedAInfinityRightModuleHom (N.typeAABoxTensorModule Mm h hMm hι)
      (N'.typeAABoxTensorModule Mm h' hMm hι) :=
  (typeAABoxHom N N' Mm F hF hF' h h' hC).restrict
    (fun n c φ => by rw [coe_typeAABoxTensorModule_act_apply, typeAABoxModule_act])
    (fun n c φ => by rw [coe_typeAABoxTensorModule_act_apply, typeAABoxModule_act])
    fun n c φ _ => by
      rw [typeAABoxHom_map]
      exact typeAABoxMapAct_mem_typeABoxTensor N N' hMm hι hF _ φ

/-- The component `f_{n+1}(·, c₁, …, cₙ)` of `id_M ⊠ F` on `M ⊗_I N` is the component
`f_{n+1}(unop cₙ, …, unop c₁, ·)` with left inputs in `B`. -/
@[simp]
theorem coe_typeAABoxTensorHom_map_apply [CharP R 2] (n : ℕ) (c : Fin n → Bᵐᵒᵖ)
    (φ : N.typeABoxTensor Mm.toRightModule) :
    ((typeAABoxTensorHom N N' Mm F hF hF' h h' hC hMm hι).map n c φ : X' → M) =
      typeAABoxMapAct N N' Mm F n (fun l => unop (c (Fin.rev l))) φ := by
  rw [typeAABoxTensorHom, UngradedAInfinityRightModuleHom.coe_restrict_map_apply,
    typeAABoxHom_map]

/-- The morphism `id_M ⊠ F` on `M ⊗_I N` is strictly unital for the units `op (ιB s)` of `Bᵐᵒᵖ`. -/
theorem isStrictlyUnital_typeAABoxTensorHom [CharP R 2] :
    (typeAABoxTensorHom N N' Mm F hF hF' h h' hC hMm hι).IsStrictlyUnital fun s => op (ιB s) :=
  (isStrictlyUnital_typeAABoxHom N N' Mm F hF hF' h h' hC hMm).restrict _ _ _

variable {N N' Mm} {F G : Matrix X X' A} {hF : F ∈ morphisms N N'}
  {hF' : morphismDifferential N N' F = 0} {hG : G ∈ morphisms N N'}
  {hG' : morphismDifferential N N' G = 0}

/-- **Homotopic homomorphisms of type `D` structures induce homotopic morphisms of box tensor
products over the idempotents.** Over a ring of characteristic two, for a strictly unital type `AA`
bimodule whose idempotents of `A` are cycles, homomorphisms `F` and `G` from `N` to `N'` and a
morphism `H` from `N` to `N'` with `∂H = F + G`, the homotopy between `id_M ⊠ F` and `id_M ⊠ G`
(`TauCeti.TypeDStructure.typeAABoxHomotopy`) restricts to a homotopy between the morphisms they
induce from `M ⊗_I N` to `M ⊗_I N'`. -/
noncomputable def typeAABoxTensorHomotopy [CharP R 2]
    (hCF : (cone N N' F hF hF').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hCG : (cone N N' G hG hG').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hM : (∃ (h : X → ℕ) (h' : X' → ℕ), (∀ x y, N.coeff x y ≠ 0 → h x < h y) ∧
      ∀ x y, N'.coeff x y ≠ 0 → h' x < h' y) ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (H : Matrix X X' A) (hH : morphismDifferential N N' H = F + G) (hHm : H ∈ morphisms N N') :
    UngradedAInfinityRightModuleHom.Homotopy
      (typeAABoxTensorHom N N' Mm F hF hF' h h' hCF hMm hι)
      (typeAABoxTensorHom N N' Mm G hG hG' h h' hCG hMm hι) :=
  (typeAABoxHomotopy N N' Mm h h' hCF hCG hM H hH).restrict _ _ _ _ fun n c φ _ => by
    rw [typeAABoxHomotopy_map]
    exact typeAABoxMapAct_mem_typeABoxTensor N N' hMm hι hHm _ φ

/-- The component `h_{n+1}(·, c₁, …, cₙ)` of the homotopy induced by `H` on `M ⊗_I N` is the
component `h_{n+1}(unop cₙ, …, unop c₁, ·)` of `H` with left inputs in `B`. -/
@[simp]
theorem coe_typeAABoxTensorHomotopy_map_apply [CharP R 2]
    (hCF : (cone N N' F hF hF').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hCG : (cone N N' G hG hG').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hM : (∃ (h : X → ℕ) (h' : X' → ℕ), (∀ x y, N.coeff x y ≠ 0 → h x < h y) ∧
      ∀ x y, N'.coeff x y ≠ 0 → h' x < h' y) ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (H : Matrix X X' A) (hH : morphismDifferential N N' H = F + G) (hHm : H ∈ morphisms N N')
    (n : ℕ) (c : Fin n → Bᵐᵒᵖ) (φ : N.typeABoxTensor Mm.toRightModule) :
    ((typeAABoxTensorHomotopy h h' hMm hι hCF hCG hM H hH hHm).map n c φ : X' → M) =
      typeAABoxMapAct N N' Mm H n (fun l => unop (c (Fin.rev l))) φ := by
  rw [typeAABoxTensorHomotopy,
    UngradedAInfinityRightModuleHom.Homotopy.coe_restrict_map_apply, typeAABoxHomotopy_map]

end Hom

/-! ### The identity morphism -/

section Identity

variable (N : TypeDStructure dA ι X) {Mm : UngradedAInfinityBimodule dB dA M}

/-- **The components of `id_M ⊠ I` with a left input vanish**, for the identity morphism `I` of
`N` and a strictly unital bimodule. A path from the first copy of `X` to the second steps through
an entry of `I`, which is zero or an idempotent, so each term is an operation of `M` with at least
one left input and an idempotent right input, which vanishes. -/
theorem typeAABoxMapAct_idMorphism_eq_zero (hMm : Mm.IsStrictlyUnital ιB ι) {i : ℕ} (hi : i ≠ 0)
    (b : Fin i → B) (φ : X → M) : typeAABoxMapAct N N Mm N.idMorphism i b φ = 0 := by
  funext z
  rw [typeAABoxMapAct_apply, UngradedAInfinityBimodule.twistedLeftAct_def, Pi.zero_apply]
  set C : Matrix (X ⊕ X) (X ⊕ X) A := Matrix.fromBlocks N.coeff N.idMorphism 0 N.coeff
  by_cases hfin : (Function.support fun n =>
      ungradedBimoduleLeftFamily (Mm.matrix (X ⊕ X)).act n (fun _ => C) i).Finite
  · rw [finsum_eq_sum _ hfin, _root_.sum_apply, LinearMap.sum_apply, Finset.sum_apply]
    refine sum_eq_zero fun n _ => ?_
    rw [ungradedBimoduleLeftFamily_apply, UngradedAInfinityBimodule.matrix_act,
      UngradedAInfinityBimodule.matrixAct_apply_eq,
      ← sum_ungradedMatrixAct_update_fromBlocks_apply_inr _ N.coeff N.coeff 0 N.idMorphism]
    refine sum_eq_zero fun l _ => ?_
    rw [ungradedMatrixAct_apply]
    refine sum_eq_zero fun x _ => ?_
    -- The entry of the path at the slot `l` is an entry of `fromBlocks 0 I 0 0`: zero, or the
    -- idempotent `ι (idem a)` on a step from `inl a` to `inr a`.
    split_ifs
    · rcases ha : x l.castSucc with a | a <;> rcases hb : x l.succ with a' | a'
      · rw [(Mm.act i n b).map_coord_zero l (by simp [ha, hb]), LinearMap.zero_apply]
      · by_cases haa : a = a'
        · subst haa
          rw [hMm.act_eq_zero_of_right (by have := l.isLt; omega) b (l := l) (t := N.idem a)
            (by simp [ha, hb]), LinearMap.zero_apply]
        · rw [(Mm.act i n b).map_coord_zero l (by simp [ha, hb, haa]), LinearMap.zero_apply]
      · rw [(Mm.act i n b).map_coord_zero l (by simp [ha, hb]), LinearMap.zero_apply]
      · rw [(Mm.act i n b).map_coord_zero l (by simp [ha, hb]), LinearMap.zero_apply]
    · rfl
  · rw [finsum_of_infinite_support hfin, _root_.zero_apply, LinearMap.zero_apply, Pi.zero_apply]

variable (Mm) (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
  (hMm : Mm.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0)

/-- **The identity morphism induces the identity of `M ⊗_I N`.** Over a ring of characteristic
two, for a strictly unital type `AA` bimodule whose idempotents of `A` are cycles, the morphism
`id_M ⊠ I` induced by the identity morphism `I` of `N` on the box tensor product over the
idempotents is the identity morphism. Its first component acts by the idempotents, which fix
`M ⊗_I N`, and its other components vanish
(`TauCeti.TypeDStructure.typeAABoxMapAct_idMorphism_eq_zero`). On all row vectors `X → M` the first
component is not the identity, so the restriction is needed. -/
theorem typeAABoxTensorHom_idMorphism [CharP R 2] (hid : N.idMorphism ∈ morphisms N N)
    (hid' : morphismDifferential N N N.idMorphism = 0)
    (hC : (cone N N N.idMorphism hid hid').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) :
    typeAABoxTensorHom N N Mm N.idMorphism hid hid' h h hC hMm hι =
      UngradedAInfinityRightModuleHom.id (N.typeAABoxTensorModule Mm h hMm hι) := by
  ext n c φ
  rw [coe_typeAABoxTensorHom_map_apply]
  cases n with
  | zero =>
    rw [typeAABoxMapAct_zero, UngradedAInfinityRightModuleHom.id_map_zero]
    obtain hN | hK := id h
    · exact congrFun (typeABoxMap_idMorphism_of_isBounded hMm.toRightModule hN φ.property) _
    · obtain ⟨K, hK⟩ := hK 0
      refine congrFun (typeABoxMap_idMorphism_of_act_eq_zero hMm.toRightModule (K := K)
        (fun n hn => MultilinearMap.ext fun a => ?_) φ.property) _
      simp [UngradedAInfinityBimodule.toRightModule_act, hK n hn]
  | succ n =>
    simp [typeAABoxMapAct_idMorphism_eq_zero N hMm n.succ_ne_zero]

end Identity

end TypeDStructure

end TauCeti

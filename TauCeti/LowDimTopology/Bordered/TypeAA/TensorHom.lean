/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded.Restrict
public import TauCeti.LowDimTopology.Bordered.TypeAA.Morphism

/-!
# Morphisms of type `AA` box tensor products over the idempotents and homotopy invariance

Let `M` be a strictly unital type `AA` bimodule `_B M_A` over a ring of characteristic two, whose
idempotents `ι s` of `A` are cycles, and `N`, `N'` type `D` structures over `A` with generators `X`
and `X'`. The box tensor product proper is the submodule `M ⊗_I N` of row vectors over the
idempotents, an `A∞` module over `Bᵐᵒᵖ` (`TauCeti.TypeDStructure.typeAABoxTensorModule`), cut out of
the module `M ⊠ N` on all row vectors `X → M` (`TauCeti.TypeDStructure.typeAABoxModule`). A
homomorphism `F` from `N` to `N'` of type `D` structures induces a morphism `id_M ⊠ F` from `M ⊠ N`
to `M ⊠ N'` (`TauCeti.TypeDStructure.typeAABoxHom`), and a homotopy between homomorphisms induces a
homotopy (`TauCeti.TypeDStructure.typeAABoxHomotopy`). This file restricts both, and the homotopy
comparing composites, to the box tensor products over the idempotents, and shows that there the
identity morphism of `N` induces the identity morphism of `M ⊗_I N`, which fails on all row
vectors. Together these make `M ⊗_I N` homotopy invariant in the type `D` structure `N`.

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
identity morphism of `M ⊗_I N` (`TauCeti.TypeDStructure.typeAABoxTensorHom_idMorphism`).

**Composites.** For homomorphisms `F` from `N` to `N'` and `G` from `N'` to `N''`, the homotopy
between `(id_M ⊠ G) ∘ (id_M ⊠ F)` and `id_M ⊠ (F G)`
(`TauCeti.TypeDStructure.typeAABoxCompHomotopy`) sums operations of `M` whose last right input is
an entry of the column `z` of `G` or of the coefficient matrix of `N''`, so it also takes values in
`M ⊗_I N''` (`TauCeti.TypeDStructure.typeAABoxCompHomotopyAct_mem_typeABoxTensor`). It restricts
to a homotopy between the composite of the restricted morphisms and the restricted morphism of
`F G` (`TauCeti.TypeDStructure.typeAABoxTensorCompHomotopy`).

**Homotopy invariance.** Let `F` from `N` to `N'` and `G` from `N'` to `N` be homomorphisms and
`H` a morphism of `N` with `∂H = F G + 1`. Composing the homotopy from
`(id_M ⊠ G) ∘ (id_M ⊠ F)` to `id_M ⊠ (F G)`, the homotopy from `id_M ⊠ (F G)` to `id_M ⊠ 1` induced
by `H`, and the identity law, the composite of the morphisms induced by `F` and `G` on the box
tensor products over the idempotents is homotopic to the identity of `M ⊗_I N`
(`TauCeti.TypeDStructure.typeAABoxTensorHomotopyId`). With the same statement for `N'`, a homotopy
equivalence of type `D` structures induces a homotopy equivalence `M ⊗_I N ≃ M ⊗_I N'` of `A∞`
modules over `Bᵐᵒᵖ`: the type `AA` box tensor product over the idempotents is homotopy invariant
in its type `D` factor.

## Main definitions

* `TauCeti.TypeDStructure.typeAABoxTensorHom`: for a homomorphism `F` from `N` to `N'`, the
  morphism `id_M ⊠ F` from `M ⊗_I N` to `M ⊗_I N'`.
* `TauCeti.TypeDStructure.typeAABoxTensorHomotopy`: for a morphism `H` with `∂H = F + G`, the
  homotopy between the restricted morphisms of `F` and `G`.
* `TauCeti.TypeDStructure.typeAABoxTensorCompHomotopy`: for homomorphisms `F` and `G`, the
  homotopy between the composite of the restricted morphisms and the restricted morphism of `F G`.
* `TauCeti.TypeDStructure.typeAABoxTensorHomotopyId`: for homomorphisms `F` and `G` and a morphism
  `H` with `∂H = F G + 1`, the homotopy between the composite of the restricted morphisms of `F`
  and `G` and the identity of `M ⊗_I N`.

## Main results

* `TauCeti.TypeDStructure.typeAABoxMapAct_mem_typeABoxTensor`: the components of `id_M ⊠ F` take
  values in `M ⊗_I N'`.
* `TauCeti.TypeDStructure.typeAABoxMapAct_idMorphism_eq_zero`: the components of `id_M ⊠ I` with
  at least one left input vanish.
* `TauCeti.TypeDStructure.typeAABoxTensorHom_idMorphism`: the identity morphism of `N` induces the
  identity morphism of `M ⊗_I N`.
* `TauCeti.TypeDStructure.typeAABoxCompHomotopyAct_mem_typeABoxTensor`: the components of the
  homotopy between `(id_M ⊠ G) ∘ (id_M ⊠ F)` and `id_M ⊠ (F G)` take values in `M ⊗_I N''`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. **19** (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3 (box tensor products of type `AA`
  bimodules with type `D` structures, their functoriality and homotopy invariance in the type `D`
  structure).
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
    · by_cases hd : ∃ a, x l.castSucc = .inl a ∧ x l.succ = .inr a
      · obtain ⟨a, ha, hb⟩ := hd
        rw [hMm.act_eq_zero_of_right (by have := l.isLt; omega) b (l := l) (t := N.idem a)
          (by simp [ha, hb]), LinearMap.zero_apply]
      · rw [(Mm.act i n b).map_coord_zero l ?_, LinearMap.zero_apply]
        rcases ha : x l.castSucc with a | a <;> rcases hb : x l.succ with a' | a' <;>
          simp_all [eq_comm]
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

/-! ### Composites -/

section Composition

variable {X'' : Type*} [Fintype X''] [DecidableEq X'']

/-- **The components of the composite homotopy take values in `M ⊗_I N''`.** Let `M` be a strictly
unital type `AA` bimodule over a ring of characteristic two whose idempotents `ι s` of `A` are
cycles, `F` any matrix from the generators of `N` to those of `N'` and `G` a morphism from `N'` to
`N''`. Then for every row vector `φ : X → M` the components
`TauCeti.TypeDStructure.typeAABoxCompHomotopyAct` of the homotopy between `(id_M ⊠ G) ∘ (id_M ⊠ F)`
and `id_M ⊠ (F G)` lie in `M ⊗_I N''`: the last right input of each of their terms is an entry of
the column `z` of `G` or of the coefficient matrix of `N''`, and the idempotent of `z` is a right
unit for it. -/
theorem typeAABoxCompHomotopyAct_mem_typeABoxTensor [CharP R 2] (N : TypeDStructure dA ι X)
    (N' : TypeDStructure dA ι X') (N'' : TypeDStructure dA ι X'')
    {Mm : UngradedAInfinityBimodule dB dA M} (hMm : Mm.IsStrictlyUnital ιB ι)
    (hι : ∀ s, dA (ι s) = 0) (F : Matrix X X' A) {G : Matrix X' X'' A}
    (hG : G ∈ morphisms N' N'') {i : ℕ} (b : Fin i → B) (φ : X → M) :
    typeAABoxCompHomotopyAct N N' N'' Mm F G i b φ ∈ N''.typeABoxTensor Mm.toRightModule :=
  mem_typeABoxTensor_iff.2 fun z => by
    rw [UngradedAInfinityBimodule.toRightModule_act, typeAABoxCompHomotopyAct_apply]
    refine hMm.act_zero_one_matrix_twistedLeftAct_apply (X ⊕ (X' ⊕ X'')) (hι _) ?_ b (by simp)
    rintro (x | x | x)
    · simp
    · simpa using (mem_morphisms_iff.mp hG x z).2
    · simpa using N''.coeff_mul_idem x z

variable {N : TypeDStructure dA ι X} {N' : TypeDStructure dA ι X'} {N'' : TypeDStructure dA ι X''}
  {Mm : UngradedAInfinityBimodule dB dA M} {F : Matrix X X' A} {G : Matrix X' X'' A}
  {hF : F ∈ morphisms N N'} {hF' : morphismDifferential N N' F = 0} {hG : G ∈ morphisms N' N''}
  {hG' : morphismDifferential N' N'' G = 0} {hFG : F * G ∈ morphisms N N''}
  {hFG' : morphismDifferential N N'' (F * G) = 0}

/-- **Composites of homomorphisms of type `D` structures induce composites of morphisms of box
tensor products over the idempotents, up to homotopy.** Over a ring of characteristic two, for a
strictly unital type `AA` bimodule whose idempotents of `A` are cycles and homomorphisms `F` from
`N` to `N'` and `G` from `N'` to `N''`, the homotopy between `(id_M ⊠ G) ∘ (id_M ⊠ F)` and
`id_M ⊠ (F G)` (`TauCeti.TypeDStructure.typeAABoxCompHomotopy`) restricts to a homotopy between the
composite of the morphisms induced by `F` and `G` from `M ⊗_I N` to `M ⊗_I N''` and the morphism
induced by `F G`. The hypotheses are those of `TauCeti.TypeDStructure.typeAABoxCompHomotopy`. -/
noncomputable def typeAABoxTensorCompHomotopy [CharP R 2]
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N'.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h'' : N''.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hCF : (cone N N' F hF hF').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hCG : (cone N' N'' G hG hG').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hCFG : (cone N N'' (F * G) hFG hFG').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hM : (∃ (h : X → ℕ) (h' : X' → ℕ) (h'' : X'' → ℕ), (∀ x y, N.coeff x y ≠ 0 → h x < h y) ∧
      (∀ x y, N'.coeff x y ≠ 0 → h' x < h' y) ∧ ∀ x y, N''.coeff x y ≠ 0 → h'' x < h'' y) ∨
      ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hMm : Mm.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0) :
    UngradedAInfinityRightModuleHom.Homotopy
      ((typeAABoxTensorHom N' N'' Mm G hG hG' h' h'' hCG hMm hι).comp
        (typeAABoxTensorHom N N' Mm F hF hF' h h' hCF hMm hι))
      (typeAABoxTensorHom N N'' Mm (F * G) hFG hFG' h h'' hCFG hMm hι) :=
  (typeAABoxCompHomotopy N N' N'' Mm h h' h'' hCF hCG hCFG hM).restrictComp _ _ _
    (fun n c φ _ => by
      rw [typeAABoxHom_map]
      exact typeAABoxMapAct_mem_typeABoxTensor N' N'' hMm hι hG _ φ)
    (fun n c φ _ => by
      rw [typeAABoxHom_map]
      exact typeAABoxMapAct_mem_typeABoxTensor N N' hMm hι hF _ φ)
    (fun n c φ _ => by
      rw [typeAABoxHom_map]
      exact typeAABoxMapAct_mem_typeABoxTensor N N'' hMm hι hFG _ φ)
    fun n c φ _ => by
      rw [typeAABoxCompHomotopy_map]
      exact typeAABoxCompHomotopyAct_mem_typeABoxTensor N N' N'' hMm hι F hG _ φ

/-- The component `k_{n+1}(·, c₁, …, cₙ)` of the homotopy between the composite of the morphisms
induced by `F` and `G` on the box tensor products over the idempotents and the morphism induced by
`F G` is the component `k_{n+1}(unop cₙ, …, unop c₁, ·)` with left inputs in `B`. -/
@[simp]
theorem coe_typeAABoxTensorCompHomotopy_map_apply [CharP R 2]
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N'.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h'' : N''.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hCF : (cone N N' F hF hF').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hCG : (cone N' N'' G hG hG').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hCFG : (cone N N'' (F * G) hFG hFG').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hM : (∃ (h : X → ℕ) (h' : X' → ℕ) (h'' : X'' → ℕ), (∀ x y, N.coeff x y ≠ 0 → h x < h y) ∧
      (∀ x y, N'.coeff x y ≠ 0 → h' x < h' y) ∧ ∀ x y, N''.coeff x y ≠ 0 → h'' x < h'' y) ∨
      ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hMm : Mm.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0) (n : ℕ) (c : Fin n → Bᵐᵒᵖ)
    (φ : N.typeABoxTensor Mm.toRightModule) :
    ((typeAABoxTensorCompHomotopy h h' h'' hCF hCG hCFG hM hMm hι).map n c φ : X'' → M) =
      typeAABoxCompHomotopyAct N N' N'' Mm F G n (fun l => unop (c (Fin.rev l))) φ := by
  rw [typeAABoxTensorCompHomotopy,
    UngradedAInfinityRightModuleHom.Homotopy.coe_restrictComp_map_apply, typeAABoxCompHomotopy_map]

end Composition

/-! ### Homotopy invariance in the type `D` structure -/

section Invariance

variable {N : TypeDStructure dA ι X} {N' : TypeDStructure dA ι X'}
  {Mm : UngradedAInfinityBimodule dB dA M} {F : Matrix X X' A}
  {G : Matrix X' X A} {hF : F ∈ morphisms N N'} {hF' : morphismDifferential N N' F = 0}
  {hG : G ∈ morphisms N' N} {hG' : morphismDifferential N' N G = 0}

/-- **Homotopy invariance of the box tensor product over the idempotents in the type `D`
structure.** Over a ring of characteristic two, let `A` be a differential algebra whose idempotents
`ι s` are cycles, `M` a strictly unital type `AA` bimodule, let `F` from `N` to `N'` and
`G` from `N'` to `N` be homomorphisms of type `D` structures and `H` a morphism from `N` to itself
with `∂H = F G + 1`. If heights on the generators of `N` and `N'` strictly increase along their
nonzero coefficients, or if, for each number of left inputs, the operations of `M` vanish from some
number of right inputs on, then the composite `(id_M ⊠ G) ∘ (id_M ⊠ F)` of the morphisms of `A∞`
modules over `Bᵐᵒᵖ` induced on the box tensor products over the idempotents is homotopic to the
identity of `M ⊗_I N`. Applied also with the roles of `N` and `N'` exchanged, a homotopy
equivalence of type `D` structures induces a homotopy equivalence `M ⊗_I N ≃ M ⊗_I N'` of `A∞`
modules over `Bᵐᵒᵖ`. The hypotheses `h`, `h'`, `hCF` and `hCG` are those of the box tensor products
and of the morphisms `TauCeti.TypeDStructure.typeAABoxTensorHom`. -/
noncomputable def typeAABoxTensorHomotopyId [CharP R 2] (hd : IsUngradedDGAlgebra dA)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N'.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hCF : (cone N N' F hF hF').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hCG : (cone N' N G hG hG').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hM : (∃ (h : X → ℕ) (h' : X' → ℕ), (∀ x y, N.coeff x y ≠ 0 → h x < h y) ∧
      ∀ x y, N'.coeff x y ≠ 0 → h' x < h' y) ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hMm : Mm.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0) (H : Matrix X X A)
    (hH : H ∈ morphisms N N) (hH' : morphismDifferential N N H = F * G + N.idMorphism) :
    UngradedAInfinityRightModuleHom.Homotopy
      ((typeAABoxTensorHom N' N Mm G hG hG' h' h hCG hMm hι).comp
        (typeAABoxTensorHom N N' Mm F hF hF' h h' hCF hMm hι))
      (UngradedAInfinityRightModuleHom.id (N.typeAABoxTensorModule Mm h hMm hι)) :=
  have hFG : F * G ∈ morphisms N N := mul_mem_morphisms hF hG
  have hFG' : morphismDifferential N N (F * G) = 0 := by
    rw [morphismDifferential_mul hd, hF', hG', Matrix.zero_mul, Matrix.mul_zero, add_zero]
  -- Over characteristic two, `1 = ∂H + F G` is a morphism.
  have hid : N.idMorphism ∈ morphisms N N := by
    have : N.idMorphism = morphismDifferential N N H + F * G := by
      rw [hH', add_comm (F * G), add_assoc, add_self_eq_zero_of_charTwo R, add_zero]
    exact this ▸ add_mem (morphismDifferential_mem_morphisms hd hι hH) hFG
  have hid' := morphismDifferential_idMorphism N hι
  -- Both mapping cones over `N` are bounded by the heights on `N`, if these are given.
  have hC : ∀ {K : Matrix X X A} {hK : K ∈ morphisms N N} {hK' : morphismDifferential N N K = 0},
      (cone N N K hK hK').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0 :=
    hM.imp (fun ⟨_, _, hh, _⟩ =>
      isBounded_cone (N.isBounded_of_lt _ hh) (N.isBounded_of_lt _ hh)) id
  (typeAABoxTensorCompHomotopy h h' h hCF hCG (hC (hK := hFG) (hK' := hFG'))
      (hM.imp (fun ⟨h₁, h₂, hh₁, hh₂⟩ => ⟨h₁, h₂, h₁, hh₁, hh₂, hh₁⟩) id) hMm hι).trans <|
    (typeAABoxTensorHomotopy h h hMm hι (hC (hK := hFG) (hK' := hFG'))
      (hC (hK := hid) (hK' := hid'))
      (hM.imp (fun ⟨h₁, _, hh₁, _⟩ => ⟨h₁, h₁, hh₁, hh₁⟩) id) H hH' hH).trans <|
    UngradedAInfinityRightModuleHom.Homotopy.ofEq
      (typeAABoxTensorHom_idMorphism N Mm h hMm hι hid hid' hC)

/-- The component `h_{n+1}(·, c₁, …, cₙ)` of the homotopy between `(id_M ⊠ G) ∘ (id_M ⊠ F)` and
the identity of `M ⊗_I N` is the sum of the component of the homotopy between
`(id_M ⊠ G) ∘ (id_M ⊠ F)` and `id_M ⊠ (F G)` and the component induced by `H`, with left inputs
`unop cₙ, …, unop c₁` in `B`. -/
@[simp]
theorem coe_typeAABoxTensorHomotopyId_map_apply [CharP R 2] (hd : IsUngradedDGAlgebra dA)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N'.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hCF : (cone N N' F hF hF').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hCG : (cone N' N G hG hG').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hM : (∃ (h : X → ℕ) (h' : X' → ℕ), (∀ x y, N.coeff x y ≠ 0 → h x < h y) ∧
      ∀ x y, N'.coeff x y ≠ 0 → h' x < h' y) ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hMm : Mm.IsStrictlyUnital ιB ι) (hι : ∀ s, dA (ι s) = 0) (H : Matrix X X A)
    (hH : H ∈ morphisms N N) (hH' : morphismDifferential N N H = F * G + N.idMorphism) (n : ℕ)
    (c : Fin n → Bᵐᵒᵖ) (φ : N.typeABoxTensor Mm.toRightModule) :
    ((typeAABoxTensorHomotopyId hd h h' hCF hCG hM hMm hι H hH hH').map n c φ : X → M) =
      typeAABoxCompHomotopyAct N N' N Mm F G n (fun l => unop (c (Fin.rev l))) φ +
        typeAABoxMapAct N N Mm H n (fun l => unop (c (Fin.rev l))) φ := by
  simp [typeAABoxTensorHomotopyId]

end Invariance

end TypeDStructure

end TauCeti

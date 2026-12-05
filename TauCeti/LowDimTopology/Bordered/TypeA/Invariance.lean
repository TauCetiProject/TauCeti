/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeA.Composition
public import TauCeti.LowDimTopology.Bordered.TypeA.Homology
public import TauCeti.LowDimTopology.Bordered.TypeA.Homotopy

/-!
# Homotopy invariance of the box tensor product in the type `A` module

A morphism `f` of `A∞` modules from `M` to `M'` induces the chain map
`T_f (m ⊗ x) = ∑_k (f_{k+1} ⊗ 1) (m ⊗ δ^k (x))` of box tensor products with a type `D` structure
`N` (`TauCeti.TypeDStructure.typeABoxMapOfHom`), and a homotopy `H` between morphisms induces a
chain homotopy `T_H` (`TauCeti.TypeDStructure.typeABoxHomotopy`). For a homotopy `H` between
`g ∘ f` and the identity, this file proves the identity `T_g ∘ T_f + id = ∂ ∘ T_H + T_H ∘ ∂` on
row vectors under either boundedness hypothesis. It also shows that, for strictly unital modules,
morphisms and homotopies and idempotents that are cycles, `T_f` and `T_H` restrict to the box
tensor products `M ⊗ N` over the ring of idempotents.

* **Homotopy invariance.** Let `f : M → M'` and `g : M' → M` be morphisms with a homotopy `H`
  between `g ∘ f` and the identity of `M`. Then on row vectors

  `T_g ∘ T_f + id = ∂ ∘ T_H + T_H ∘ ∂`,

  when `N` is bounded (`TauCeti.TypeDStructure.typeABoxMapOfHom_typeABoxMapOfHom_add_of_isBounded`)
  or the modules, the morphisms and the homotopy are
  (`TauCeti.TypeDStructure.typeABoxMapOfHom_typeABoxMapOfHom_add_of_act_eq_zero`). This combines
  the three facts `T_{g ∘ f} = T_g ∘ T_f` (`TauCeti.LowDimTopology.Bordered.TypeA.Composition`),
  `T_{id} = id`, and `T_{g ∘ f} + T_{id} = ∂ ∘ T_H + T_H ∘ ∂`
  (`TauCeti.LowDimTopology.Bordered.TypeA.Homotopy`). Together with the same identity for a
  homotopy between `f ∘ g` and the identity of `M'`, which is not stated separately here, one
  obtains that a homotopy equivalence of type `A` modules induces a homotopy equivalence of the
  complexes of row vectors.
* **The box tensor product over the idempotents.** The box tensor product of a strictly unital
  module `M` is the submodule `M ⊗ N` of row vectors fixed by the idempotents
  (`TauCeti.TypeDStructure.typeABoxTensor`). When the idempotents are cycles, the maps `T_f` and
  homotopies `T_H` induced by strictly unital morphisms and homotopies
  (`TauCeti.UngradedAInfinityRightModuleHom.IsStrictlyUnital`), as in bordered Floer theory, map
  `M ⊗ N` into `M' ⊗ N` (`TauCeti.TypeDStructure.typeABoxMapOfHom_mem_typeABoxTensor`,
  `TauCeti.TypeDStructure.typeABoxHomotopy_mem_typeABoxTensor`). Here `T_f` is the `M'`-component
  of the box tensor differential of the mapping cone of `f`, a strictly unital module
  (`TauCeti.UngradedAInfinityRightModuleHom.IsStrictlyUnital.cone`). A homotopy between `g ∘ f` and
  the identity qualifies when `f`, `g` and the homotopy are strictly unital, by
  `TauCeti.UngradedAInfinityRightModuleHom.IsStrictlyUnital.comp` and
  `TauCeti.UngradedAInfinityRightModuleHom.isStrictlyUnital_id`.
* **Invariance of the homology.** Restricted to these submodules, `T_f` is a chain map
  (`TauCeti.TypeDStructure.typeABoxTensorMapOfHom`) and the identity above makes `T_g ∘ T_f`
  chain homotopic to the identity of `M ⊗ N`. So a homotopy equivalence of strictly unital type `A`
  modules, given by strictly unital morphisms and homotopies, induces an isomorphism of the
  homologies of the box tensor products over the idempotents, given by `T_f`: for a bounded type
  `D` structure (`TauCeti.TypeDStructure.typeABoxTensorHomologyEquivOfHomOfIsBounded`), and for
  bounded modules, morphisms and homotopies with any type `D` structure
  (`TauCeti.TypeDStructure.typeABoxTensorHomologyEquivOfHom`). Together with the invariance in the
  type `D` structure (`TauCeti.TypeDStructure.typeABoxTensorHomologyEquiv`), which needs a bounded
  module, the homology of the box tensor product over the idempotents is invariant under homotopy
  equivalences of both factors when the modules, morphisms and homotopies are bounded (operations
  vanishing from some arity on).

## Main definitions

* `TauCeti.TypeDStructure.typeABoxTensorMapOfHom`: the map `T_f : M ⊗ N → M' ⊗ N`.
* `TauCeti.TypeDStructure.typeABoxTensorHomologyEquivOfHomOfIsBounded` and
  `TauCeti.TypeDStructure.typeABoxTensorHomologyEquivOfHom`: the isomorphisms of box tensor
  homologies induced by a homotopy equivalence of type `A` modules.

## Main results

* `TauCeti.TypeDStructure.typeABoxMapOfHom_mem_typeABoxTensor`: a strictly unital morphism of
  strictly unital modules induces a map `M ⊗ N → M' ⊗ N`.
* `TauCeti.TypeDStructure.typeABoxHomotopy_mem_typeABoxTensor`: a strictly unital homotopy between
  strictly unital morphisms induces a map `M ⊗ N → M' ⊗ N`.
* `TauCeti.TypeDStructure.typeABoxMapOfHom_typeABoxMapOfHom_add_of_isBounded` and
  `TauCeti.TypeDStructure.typeABoxMapOfHom_typeABoxMapOfHom_add_of_act_eq_zero`: homotopy
  invariance of the box tensor product in the type `A` module, `T_g ∘ T_f + id = ∂ T_H + T_H ∂`.
* `TauCeti.TypeDStructure.typeABoxTensorMapOfHom_comp_typeABoxTensorDifferential_of_isBounded` and
  `TauCeti.TypeDStructure.typeABoxTensorMapOfHom_comp_typeABoxTensorDifferential_of_act_eq_zero`:
  strictly unital morphisms induce chain maps of box tensor products over the idempotents.
* `exists_typeABoxTensorMapOfHom_comp_typeABoxTensorMapOfHom_sub_id_of_isBounded` and
  `exists_typeABoxTensorMapOfHom_comp_typeABoxTensorMapOfHom_sub_id_of_act_eq_zero`
  (in `TauCeti.TypeDStructure`): homotopy equivalences of type `A` modules induce chain homotopy
  equivalences of the box tensor products over the idempotents.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (strictly unital `A∞` modules and morphisms over `𝔽₂`, and the invariance of the box
  tensor product under homotopy equivalences).
-/

public section

namespace TauCeti

namespace TypeDStructure

variable {R A M M' : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] {d : A →ₗ[R] A} {S : Type*} {ι : S → A} {X : Type*}
  [Fintype X] [DecidableEq X] {N : TypeDStructure d ι X} {Mm : UngradedAInfinityRightModule d M}
  {Mm' : UngradedAInfinityRightModule d M'}

/-! ### The box tensor product over the idempotents -/

omit [DecidableEq X] in
/-- A row vector `x ↦ (φ x, 0)` of the mapping cone of a strictly unital morphism is fixed by the
idempotents when `φ` is: the cone acts on it by `(m₂(φ x, ι s), f₂(φ x, ι s)) = (φ x, 0)`. -/
private theorem mk_zero_mem_typeABoxTensor_cone {f : UngradedAInfinityRightModuleHom Mm Mm'}
    (hf : f.IsStrictlyUnital ι) {φ : X → M} (hφ : φ ∈ N.typeABoxTensor Mm) :
    (fun x => (φ x, 0)) ∈ N.typeABoxTensor f.cone := mem_typeABoxTensor_iff.2 fun x => by
  rw [UngradedAInfinityRightModuleHom.cone_act_apply, hf.map_eq_zero (i := 0) rfl,
    mem_typeABoxTensor_iff.1 hφ x]
  simp

omit [DecidableEq X] in
/-- The second components of a row vector of the mapping cone of a strictly unital morphism fixed
by the idempotents are fixed by the idempotents: the cone acts on second components by `m'₂`,
since `f₂(·, ι s) = 0`. -/
private theorem snd_mem_typeABoxTensor_cone {f : UngradedAInfinityRightModuleHom Mm Mm'}
    (hf : f.IsStrictlyUnital ι) {ψ : X → M × M'} (hψ : ψ ∈ N.typeABoxTensor f.cone) :
    (fun x => (ψ x).2) ∈ N.typeABoxTensor Mm' := mem_typeABoxTensor_iff.2 fun x => by
  have h := congrArg Prod.snd (mem_typeABoxTensor_iff.1 hψ x)
  rwa [UngradedAInfinityRightModuleHom.cone_act_apply, hf.map_eq_zero (i := 0) rfl,
    LinearMap.zero_apply, add_zero] at h

/-- **A strictly unital morphism induces a map of box tensor products over the idempotents.**
Over a ring of characteristic two, let `M` and `M'` be strictly unital, the idempotents cycles,
and `f` a strictly unital morphism. Then `T_f` maps `M ⊗ N` into `M' ⊗ N`. -/
theorem typeABoxMapOfHom_mem_typeABoxTensor [CharP R 2] (hMm : Mm.IsStrictlyUnital ι)
    (hMm' : Mm'.IsStrictlyUnital ι) (hι : ∀ s, d (ι s) = 0)
    {f : UngradedAInfinityRightModuleHom Mm Mm'} (hf : f.IsStrictlyUnital ι) {φ : X → M}
    (hφ : φ ∈ N.typeABoxTensor Mm) : N.typeABoxMapOfHom f φ ∈ N.typeABoxTensor Mm' :=
  mem_typeABoxTensor_iff.2 fun z => by
    rw [typeABoxMapOfHom_apply]
    exact mem_typeABoxTensor_iff.1 (snd_mem_typeABoxTensor_cone hf
      (typeABoxDifferential_mem_typeABoxTensor (hf.cone hMm hMm') hι
        (mk_zero_mem_typeABoxTensor_cone hf hφ))) z

/-- **A strictly unital homotopy induces a map of box tensor products over the idempotents.**
Over a ring of characteristic two, let `M` and `M'` be strictly unital, the idempotents cycles,
and `H` a strictly unital homotopy between strictly unital morphisms `f` and `g`. Then `T_H` maps
`M ⊗ N` into `M' ⊗ N`. -/
theorem typeABoxHomotopy_mem_typeABoxTensor [CharP R 2] (hMm : Mm.IsStrictlyUnital ι)
    (hMm' : Mm'.IsStrictlyUnital ι) (hι : ∀ s, d (ι s) = 0)
    {f g : UngradedAInfinityRightModuleHom Mm Mm'} (hf : f.IsStrictlyUnital ι)
    (hg : g.IsStrictlyUnital ι) {H : UngradedAInfinityRightModuleHom.Homotopy f g}
    (hH : H.IsStrictlyUnital ι) {φ : X → M} (hφ : φ ∈ N.typeABoxTensor Mm) :
    N.typeABoxHomotopy H φ ∈ N.typeABoxTensor Mm' :=
  mem_typeABoxTensor_iff.2 fun z => by
    rw [typeABoxHomotopy_apply]
    -- `T_H` is the `M'`-component of the map induced by `(id, h)` into the cone of `f + g`.
    exact mem_typeABoxTensor_iff.1 (snd_mem_typeABoxTensor_cone (hf.add hg)
      (typeABoxMapOfHom_mem_typeABoxTensor hMm ((hf.add hg).cone hMm hMm') hι hH.toConeHom hφ)) z

/-! ### Homotopy invariance -/

/-- **Homotopy invariance of the box tensor product with a bounded type `D` structure, in the type
`A` module.** Over a ring of characteristic two, let the iterates `δⁿ` of `N` vanish for all
large `n`, and let `H` be a homotopy between the composite of morphisms `f : M → M'` and
`g : M' → M` and the identity of `M`. Then `T_g ∘ T_f + id = ∂ ∘ T_H + T_H ∘ ∂` on row vectors.
For strictly unital modules, morphisms and homotopies and idempotents that are cycles, the maps
involved restrict to the box tensor products over the idempotents; see
`TauCeti.TypeDStructure.typeABoxMapOfHom_mem_typeABoxTensor` and
`TauCeti.TypeDStructure.typeABoxHomotopy_mem_typeABoxTensor`. -/
theorem typeABoxMapOfHom_typeABoxMapOfHom_add_of_isBounded [CharP R 2]
    (N : TypeDStructure d ι X) (hN : N.IsBounded) {f : UngradedAInfinityRightModuleHom Mm Mm'}
    {g : UngradedAInfinityRightModuleHom Mm' Mm}
    (H : UngradedAInfinityRightModuleHom.Homotopy (g.comp f)
      (UngradedAInfinityRightModuleHom.id Mm)) (φ : X → M) :
    N.typeABoxMapOfHom g (N.typeABoxMapOfHom f φ) + φ =
      N.typeABoxDifferential Mm (N.typeABoxHomotopy H φ) +
        N.typeABoxHomotopy H (N.typeABoxDifferential Mm φ) := by
  have h := N.typeABoxMapOfHom_add_typeABoxMapOfHom_of_isBounded hN H φ
  rwa [N.typeABoxMapOfHom_comp_of_isBounded g f hN, N.typeABoxMapOfHom_id_of_isBounded hN,
    LinearMap.comp_apply, LinearMap.id_apply] at h

/-- **Homotopy invariance of the box tensor product of bounded type `A` modules.** Over a ring of
characteristic two, let the operations of `M` and `M'`, the components of morphisms
`f : M → M'` and `g : M' → M`, and those of a homotopy `H` between `g ∘ f` and the identity of
`M` vanish from arity `K` on. Then `T_g ∘ T_f + id = ∂ ∘ T_H + T_H ∘ ∂` on row vectors, whatever
the type `D` structure; see
`TauCeti.TypeDStructure.typeABoxMapOfHom_typeABoxMapOfHom_add_of_isBounded`. -/
theorem typeABoxMapOfHom_typeABoxMapOfHom_add_of_act_eq_zero [CharP R 2]
    (N : TypeDStructure d ι X) {f : UngradedAInfinityRightModuleHom Mm Mm'}
    {g : UngradedAInfinityRightModuleHom Mm' Mm}
    (H : UngradedAInfinityRightModuleHom.Homotopy (g.comp f)
      (UngradedAInfinityRightModuleHom.id Mm)) {K : ℕ} (hM : ∀ n, K ≤ n → Mm.act n = 0)
    (hM' : ∀ n, K ≤ n → Mm'.act n = 0) (hf : ∀ n, K ≤ n → f.map n = 0)
    (hg : ∀ n, K ≤ n → g.map n = 0) (hH : ∀ n, K ≤ n → H.map n = 0) (φ : X → M) :
    N.typeABoxMapOfHom g (N.typeABoxMapOfHom f φ) + φ =
      N.typeABoxDifferential Mm (N.typeABoxHomotopy H φ) +
        N.typeABoxHomotopy H (N.typeABoxDifferential Mm φ) := by
  -- The components of `g ∘ f` vanish from arity `K + K` on, and those of the identity from `1`.
  have h := N.typeABoxMapOfHom_add_typeABoxMapOfHom_of_act_eq_zero H (K := K + K + 1)
    (fun n hn => hM n (by omega)) (fun n hn => hM n (by omega))
    (fun n hn => g.comp_map_eq_zero f hf hg (by omega))
    (fun n hn => UngradedAInfinityRightModuleHom.id_map_eq_zero (by omega))
    (fun n hn => hH n (by omega)) φ
  rwa [N.typeABoxMapOfHom_comp_of_act_eq_zero g f hM hM' hM hf hg,
    N.typeABoxMapOfHom_id_of_act_eq_zero hM, LinearMap.comp_apply, LinearMap.id_apply] at h

/-! ### Homology of the box tensor product over the idempotents -/

section Homology

variable [CharP R 2] (hMm : Mm.IsStrictlyUnital ι) (hMm' : Mm'.IsStrictlyUnital ι)
  (hι : ∀ s, d (ι s) = 0) {f : UngradedAInfinityRightModuleHom Mm Mm'}
  {g : UngradedAInfinityRightModuleHom Mm' Mm}

variable (N) in
/-- The map `T_f : M ⊗ N → M' ⊗ N` induced on the box tensor products over the idempotents by a
strictly unital morphism `f` of strictly unital modules, when the idempotents are cycles: the
restriction of `TauCeti.TypeDStructure.typeABoxMapOfHom`
(`TauCeti.TypeDStructure.typeABoxMapOfHom_mem_typeABoxTensor`). -/
noncomputable def typeABoxTensorMapOfHom (hf : f.IsStrictlyUnital ι) :
    N.typeABoxTensor Mm →ₗ[R] N.typeABoxTensor Mm' :=
  (N.typeABoxMapOfHom f).restrict fun _ hφ =>
    typeABoxMapOfHom_mem_typeABoxTensor hMm hMm' hι hf hφ

@[simp]
theorem coe_typeABoxTensorMapOfHom_apply (hf : f.IsStrictlyUnital ι) (φ : N.typeABoxTensor Mm) :
    (N.typeABoxTensorMapOfHom hMm hMm' hι hf φ : X → M') = N.typeABoxMapOfHom f φ :=
  (rfl)

/-- `T_f` commutes with the box tensor differentials over the idempotents when it does so on all
row vectors. -/
private theorem typeABoxTensorMapOfHom_comp_typeABoxTensorDifferential_of_forall
    (hf : f.IsStrictlyUnital ι)
    (h : ∀ φ, N.typeABoxDifferential Mm' (N.typeABoxMapOfHom f φ) =
      N.typeABoxMapOfHom f (N.typeABoxDifferential Mm φ)) :
    N.typeABoxTensorMapOfHom hMm hMm' hι hf ∘ₗ N.typeABoxTensorDifferential hMm hι =
      N.typeABoxTensorDifferential hMm' hι ∘ₗ N.typeABoxTensorMapOfHom hMm hMm' hι hf :=
  LinearMap.ext fun φ => Subtype.ext <| by
    simp only [LinearMap.coe_comp, Function.comp_apply, coe_typeABoxTensorMapOfHom_apply,
      coe_typeABoxTensorDifferential_apply]
    exact (h φ).symm

/-- **A strictly unital morphism induces a chain map of box tensor products over the
idempotents**, for a bounded type `D` structure: `T_f ∘ ∂ = ∂' ∘ T_f` on `M ⊗ N`, whatever the
operations of the modules. -/
theorem typeABoxTensorMapOfHom_comp_typeABoxTensorDifferential_of_isBounded (hN : N.IsBounded)
    (hf : f.IsStrictlyUnital ι) :
    N.typeABoxTensorMapOfHom hMm hMm' hι hf ∘ₗ N.typeABoxTensorDifferential hMm hι =
      N.typeABoxTensorDifferential hMm' hι ∘ₗ N.typeABoxTensorMapOfHom hMm hMm' hι hf :=
  typeABoxTensorMapOfHom_comp_typeABoxTensorDifferential_of_forall hMm hMm' hι hf
    (N.typeABoxDifferential_typeABoxMapOfHom_of_isBounded f hN)

/-- **A strictly unital morphism of bounded modules induces a chain map of box tensor products
over the idempotents**: if the operations of `M` and `M'` and the components of `f` vanish from
arity `K` on, then `T_f ∘ ∂ = ∂' ∘ T_f` on `M ⊗ N`, whatever the type `D` structure. -/
theorem typeABoxTensorMapOfHom_comp_typeABoxTensorDifferential_of_act_eq_zero {K : ℕ}
    (hM : ∀ n, K ≤ n → Mm.act n = 0) (hM' : ∀ n, K ≤ n → Mm'.act n = 0)
    (hf : f.IsStrictlyUnital ι) (hfK : ∀ n, K ≤ n → f.map n = 0) :
    N.typeABoxTensorMapOfHom hMm hMm' hι hf ∘ₗ N.typeABoxTensorDifferential hMm hι =
      N.typeABoxTensorDifferential hMm' hι ∘ₗ N.typeABoxTensorMapOfHom hMm hMm' hι hf :=
  typeABoxTensorMapOfHom_comp_typeABoxTensorDifferential_of_forall hMm hMm' hι hf
    (N.typeABoxDifferential_typeABoxMapOfHom_of_act_eq_zero f hM hM' hfK)

/-- The restriction of `T_H` to `M ⊗ N` is a chain homotopy between `T_g ∘ T_f` and the identity
of `M ⊗ N` when the identity `T_g ∘ T_f + id = ∂ ∘ T_H + T_H ∘ ∂` holds on all row vectors. -/
private theorem exists_typeABoxTensorMapOfHom_comp_typeABoxTensorMapOfHom_sub_id_of_forall
    (hf : f.IsStrictlyUnital ι) (hg : g.IsStrictlyUnital ι)
    {H : UngradedAInfinityRightModuleHom.Homotopy (g.comp f)
      (UngradedAInfinityRightModuleHom.id Mm)} (hH : H.IsStrictlyUnital ι)
    (h : ∀ φ, N.typeABoxMapOfHom g (N.typeABoxMapOfHom f φ) + φ =
      N.typeABoxDifferential Mm (N.typeABoxHomotopy H φ) +
        N.typeABoxHomotopy H (N.typeABoxDifferential Mm φ)) :
    ∃ k : N.typeABoxTensor Mm →ₗ[R] N.typeABoxTensor Mm,
      N.typeABoxTensorMapOfHom hMm' hMm hι hg ∘ₗ N.typeABoxTensorMapOfHom hMm hMm' hι hf -
          LinearMap.id =
        N.typeABoxTensorDifferential hMm hι ∘ₗ k + k ∘ₗ N.typeABoxTensorDifferential hMm hι := by
  refine ⟨(N.typeABoxHomotopy H).restrict fun _ hφ =>
      typeABoxHomotopy_mem_typeABoxTensor hMm hMm hι (hg.comp hf)
        UngradedAInfinityRightModuleHom.isStrictlyUnital_id hH hφ,
    LinearMap.ext fun φ => Subtype.ext ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
    Submodule.coe_sub, Submodule.coe_add, coe_typeABoxTensorMapOfHom_apply,
    coe_typeABoxTensorDifferential_apply, LinearMap.coe_restrict_apply]
  rw [sub_eq_add_neg, neg_eq_self_of_charTwo R (φ : X → M), h]

/-- **Homotopy invariance of the box tensor product over the idempotents in the type `A` module,
for a bounded type `D` structure.** If `H` is a strictly unital homotopy between the composite of
strictly unital morphisms `f : M → M'` and `g : M' → M` and the identity of `M`, then
`T_g ∘ T_f` is chain homotopic to the identity of `M ⊗ N`, by the restriction of `T_H`. -/
theorem exists_typeABoxTensorMapOfHom_comp_typeABoxTensorMapOfHom_sub_id_of_isBounded
    (hN : N.IsBounded) (hf : f.IsStrictlyUnital ι) (hg : g.IsStrictlyUnital ι)
    {H : UngradedAInfinityRightModuleHom.Homotopy (g.comp f)
      (UngradedAInfinityRightModuleHom.id Mm)} (hH : H.IsStrictlyUnital ι) :
    ∃ k : N.typeABoxTensor Mm →ₗ[R] N.typeABoxTensor Mm,
      N.typeABoxTensorMapOfHom hMm' hMm hι hg ∘ₗ N.typeABoxTensorMapOfHom hMm hMm' hι hf -
          LinearMap.id =
        N.typeABoxTensorDifferential hMm hι ∘ₗ k + k ∘ₗ N.typeABoxTensorDifferential hMm hι :=
  exists_typeABoxTensorMapOfHom_comp_typeABoxTensorMapOfHom_sub_id_of_forall hMm hMm' hι hf hg hH
    (N.typeABoxMapOfHom_typeABoxMapOfHom_add_of_isBounded hN H)

/-- **Homotopy invariance of the box tensor product over the idempotents, for bounded type `A`
modules.** If the operations of `M` and `M'`, the components of strictly unital morphisms
`f : M → M'` and `g : M' → M` and those of a strictly unital homotopy `H` between `g ∘ f` and the
identity of `M` vanish from arity `K` on, then `T_g ∘ T_f` is chain homotopic to the identity of
`M ⊗ N`, by the restriction of `T_H`, whatever the type `D` structure. -/
theorem exists_typeABoxTensorMapOfHom_comp_typeABoxTensorMapOfHom_sub_id_of_act_eq_zero {K : ℕ}
    (hM : ∀ n, K ≤ n → Mm.act n = 0) (hM' : ∀ n, K ≤ n → Mm'.act n = 0)
    (hf : f.IsStrictlyUnital ι) (hfK : ∀ n, K ≤ n → f.map n = 0) (hg : g.IsStrictlyUnital ι)
    (hgK : ∀ n, K ≤ n → g.map n = 0)
    {H : UngradedAInfinityRightModuleHom.Homotopy (g.comp f)
      (UngradedAInfinityRightModuleHom.id Mm)} (hH : H.IsStrictlyUnital ι)
    (hHK : ∀ n, K ≤ n → H.map n = 0) :
    ∃ k : N.typeABoxTensor Mm →ₗ[R] N.typeABoxTensor Mm,
      N.typeABoxTensorMapOfHom hMm' hMm hι hg ∘ₗ N.typeABoxTensorMapOfHom hMm hMm' hι hf -
          LinearMap.id =
        N.typeABoxTensorDifferential hMm hι ∘ₗ k + k ∘ₗ N.typeABoxTensorDifferential hMm hι :=
  exists_typeABoxTensorMapOfHom_comp_typeABoxTensorMapOfHom_sub_id_of_forall hMm hMm' hι hf hg hH
    (N.typeABoxMapOfHom_typeABoxMapOfHom_add_of_act_eq_zero H hM hM' hfK hgK hHK)

variable (N) in
/-- **Homotopy equivalent type `A` modules have isomorphic box tensor homologies with a bounded
type `D` structure.** Over a ring of characteristic two, with idempotents that are cycles, let
`f : M → M'` and `g : M' → M` be strictly unital morphisms of strictly unital modules, with
strictly unital homotopies `H` between `g ∘ f` and the identity of `M` and `H'` between `f ∘ g`
and the identity of `M'`. If the iterates `δⁿ` of `N` vanish for all large `n`, then `T_f` and
`T_g` induce mutually inverse isomorphisms between the homologies of `M ⊗ N` and `M' ⊗ N`, the
class of `φ` going to the class of `T_f φ`. -/
noncomputable def typeABoxTensorHomologyEquivOfHomOfIsBounded (hN : N.IsBounded)
    (hf : f.IsStrictlyUnital ι) (hg : g.IsStrictlyUnital ι)
    {H : UngradedAInfinityRightModuleHom.Homotopy (g.comp f)
      (UngradedAInfinityRightModuleHom.id Mm)} (hH : H.IsStrictlyUnital ι)
    {H' : UngradedAInfinityRightModuleHom.Homotopy (f.comp g)
      (UngradedAInfinityRightModuleHom.id Mm')} (hH' : H'.IsStrictlyUnital ι) :
    (N.typeABoxTensorDifferential hMm hι).homology
        (typeABoxTensorDifferential_comp_self_eq_zero_of_isBounded hMm hι hN) ≃ₗ[R]
      (N.typeABoxTensorDifferential hMm' hι).homology
        (typeABoxTensorDifferential_comp_self_eq_zero_of_isBounded hMm' hι hN) :=
  LinearMap.homologyEquivOfHomotopy (N.typeABoxTensorMapOfHom hMm hMm' hι hf)
    (N.typeABoxTensorMapOfHom hMm' hMm hι hg) _ _
    (typeABoxTensorMapOfHom_comp_typeABoxTensorDifferential_of_isBounded hMm hMm' hι hN hf)
    (typeABoxTensorMapOfHom_comp_typeABoxTensorDifferential_of_isBounded hMm' hMm hι hN hg)
    (exists_typeABoxTensorMapOfHom_comp_typeABoxTensorMapOfHom_sub_id_of_isBounded hMm hMm' hι hN
      hf hg hH)
    (exists_typeABoxTensorMapOfHom_comp_typeABoxTensorMapOfHom_sub_id_of_isBounded hMm' hMm hι hN
      hg hf hH')

/-- The isomorphism of box tensor homologies with a bounded type `D` structure induced by a
homotopy equivalence of type `A` modules is the map induced on homology by `T_f`. -/
@[simp]
theorem coe_typeABoxTensorHomologyEquivOfHomOfIsBounded (hN : N.IsBounded)
    (hf : f.IsStrictlyUnital ι) (hg : g.IsStrictlyUnital ι)
    {H : UngradedAInfinityRightModuleHom.Homotopy (g.comp f)
      (UngradedAInfinityRightModuleHom.id Mm)} (hH : H.IsStrictlyUnital ι)
    {H' : UngradedAInfinityRightModuleHom.Homotopy (f.comp g)
      (UngradedAInfinityRightModuleHom.id Mm')} (hH' : H'.IsStrictlyUnital ι) :
    ⇑(N.typeABoxTensorHomologyEquivOfHomOfIsBounded hMm hMm' hι hN hf hg hH hH') =
      LinearMap.homologyMap (N.typeABoxTensorMapOfHom hMm hMm' hι hf) _ _
        (typeABoxTensorMapOfHom_comp_typeABoxTensorDifferential_of_isBounded hMm hMm' hι hN hf) :=
  funext fun c => LinearMap.homologyEquivOfHomotopy_apply _ _ _ _ _ _ _ _ c

/-- The inverse of the isomorphism of box tensor homologies with a bounded type `D` structure
induced by a homotopy equivalence of type `A` modules is the map induced on homology by `T_g`. -/
@[simp]
theorem coe_typeABoxTensorHomologyEquivOfHomOfIsBounded_symm (hN : N.IsBounded)
    (hf : f.IsStrictlyUnital ι) (hg : g.IsStrictlyUnital ι)
    {H : UngradedAInfinityRightModuleHom.Homotopy (g.comp f)
      (UngradedAInfinityRightModuleHom.id Mm)} (hH : H.IsStrictlyUnital ι)
    {H' : UngradedAInfinityRightModuleHom.Homotopy (f.comp g)
      (UngradedAInfinityRightModuleHom.id Mm')} (hH' : H'.IsStrictlyUnital ι) :
    ⇑(N.typeABoxTensorHomologyEquivOfHomOfIsBounded hMm hMm' hι hN hf hg hH hH').symm =
      LinearMap.homologyMap (N.typeABoxTensorMapOfHom hMm' hMm hι hg) _ _
        (typeABoxTensorMapOfHom_comp_typeABoxTensorDifferential_of_isBounded hMm' hMm hι hN hg) :=
  funext fun c => LinearMap.homologyEquivOfHomotopy_symm_apply _ _ _ _ _ _ _ _ c

variable (N) in
/-- **Homotopy equivalent bounded type `A` modules have isomorphic box tensor homologies.** Over a
ring of characteristic two, with idempotents that are cycles, let `f : M → M'` and `g : M' → M` be
strictly unital morphisms of strictly unital modules, with strictly unital homotopies `H` between
`g ∘ f` and the identity of `M` and `H'` between `f ∘ g` and the identity of `M'`. If the
operations of `M` and `M'` and the components of `f`, `g`, `H` and `H'` vanish from arity `K` on,
then for every type `D` structure `N`, bounded or not, `T_f` and `T_g` induce mutually inverse
isomorphisms between the homologies of `M ⊗ N` and `M' ⊗ N`, the class of `φ` going to the class
of `T_f φ`. -/
noncomputable def typeABoxTensorHomologyEquivOfHom {K : ℕ} (hM : ∀ n, K ≤ n → Mm.act n = 0)
    (hM' : ∀ n, K ≤ n → Mm'.act n = 0) (hf : f.IsStrictlyUnital ι)
    (hfK : ∀ n, K ≤ n → f.map n = 0) (hg : g.IsStrictlyUnital ι) (hgK : ∀ n, K ≤ n → g.map n = 0)
    {H : UngradedAInfinityRightModuleHom.Homotopy (g.comp f)
      (UngradedAInfinityRightModuleHom.id Mm)} (hH : H.IsStrictlyUnital ι)
    (hHK : ∀ n, K ≤ n → H.map n = 0)
    {H' : UngradedAInfinityRightModuleHom.Homotopy (f.comp g)
      (UngradedAInfinityRightModuleHom.id Mm')} (hH' : H'.IsStrictlyUnital ι)
    (hH'K : ∀ n, K ≤ n → H'.map n = 0) :
    (N.typeABoxTensorDifferential hMm hι).homology
        (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hM) ≃ₗ[R]
      (N.typeABoxTensorDifferential hMm' hι).homology
        (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm' hι hM') :=
  LinearMap.homologyEquivOfHomotopy (N.typeABoxTensorMapOfHom hMm hMm' hι hf)
    (N.typeABoxTensorMapOfHom hMm' hMm hι hg) _ _
    (typeABoxTensorMapOfHom_comp_typeABoxTensorDifferential_of_act_eq_zero hMm hMm' hι hM hM' hf
      hfK)
    (typeABoxTensorMapOfHom_comp_typeABoxTensorDifferential_of_act_eq_zero hMm' hMm hι hM' hM hg
      hgK)
    (exists_typeABoxTensorMapOfHom_comp_typeABoxTensorMapOfHom_sub_id_of_act_eq_zero hMm hMm' hι
      hM hM' hf hfK hg hgK hH hHK)
    (exists_typeABoxTensorMapOfHom_comp_typeABoxTensorMapOfHom_sub_id_of_act_eq_zero hMm' hMm hι
      hM' hM hg hgK hf hfK hH' hH'K)

/-- The isomorphism of box tensor homologies induced by a homotopy equivalence of bounded type `A`
modules is the map induced on homology by `T_f`. -/
@[simp]
theorem coe_typeABoxTensorHomologyEquivOfHom {K : ℕ} (hM : ∀ n, K ≤ n → Mm.act n = 0)
    (hM' : ∀ n, K ≤ n → Mm'.act n = 0) (hf : f.IsStrictlyUnital ι)
    (hfK : ∀ n, K ≤ n → f.map n = 0) (hg : g.IsStrictlyUnital ι) (hgK : ∀ n, K ≤ n → g.map n = 0)
    {H : UngradedAInfinityRightModuleHom.Homotopy (g.comp f)
      (UngradedAInfinityRightModuleHom.id Mm)} (hH : H.IsStrictlyUnital ι)
    (hHK : ∀ n, K ≤ n → H.map n = 0)
    {H' : UngradedAInfinityRightModuleHom.Homotopy (f.comp g)
      (UngradedAInfinityRightModuleHom.id Mm')} (hH' : H'.IsStrictlyUnital ι)
    (hH'K : ∀ n, K ≤ n → H'.map n = 0) :
    ⇑(N.typeABoxTensorHomologyEquivOfHom hMm hMm' hι hM hM' hf hfK hg hgK hH hHK hH' hH'K) =
      LinearMap.homologyMap (N.typeABoxTensorMapOfHom hMm hMm' hι hf) _ _
        (typeABoxTensorMapOfHom_comp_typeABoxTensorDifferential_of_act_eq_zero hMm hMm' hι hM hM'
          hf hfK) :=
  funext fun c => LinearMap.homologyEquivOfHomotopy_apply _ _ _ _ _ _ _ _ c

/-- The inverse of the isomorphism of box tensor homologies induced by a homotopy equivalence of
bounded type `A` modules is the map induced on homology by `T_g`. -/
@[simp]
theorem coe_typeABoxTensorHomologyEquivOfHom_symm {K : ℕ} (hM : ∀ n, K ≤ n → Mm.act n = 0)
    (hM' : ∀ n, K ≤ n → Mm'.act n = 0) (hf : f.IsStrictlyUnital ι)
    (hfK : ∀ n, K ≤ n → f.map n = 0) (hg : g.IsStrictlyUnital ι) (hgK : ∀ n, K ≤ n → g.map n = 0)
    {H : UngradedAInfinityRightModuleHom.Homotopy (g.comp f)
      (UngradedAInfinityRightModuleHom.id Mm)} (hH : H.IsStrictlyUnital ι)
    (hHK : ∀ n, K ≤ n → H.map n = 0)
    {H' : UngradedAInfinityRightModuleHom.Homotopy (f.comp g)
      (UngradedAInfinityRightModuleHom.id Mm')} (hH' : H'.IsStrictlyUnital ι)
    (hH'K : ∀ n, K ≤ n → H'.map n = 0) :
    ⇑(N.typeABoxTensorHomologyEquivOfHom hMm hMm' hι hM hM' hf hfK hg hgK hH hHK hH' hH'K).symm =
      LinearMap.homologyMap (N.typeABoxTensorMapOfHom hMm' hMm hι hg) _ _
        (typeABoxTensorMapOfHom_comp_typeABoxTensorDifferential_of_act_eq_zero hMm' hMm hι hM' hM
          hg hgK) :=
  funext fun c => LinearMap.homologyEquivOfHomotopy_symm_apply _ _ _ _ _ _ _ _ c

end Homology

end TypeDStructure

end TauCeti

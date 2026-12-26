/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeA.Cone
public import TauCeti.LowDimTopology.Bordered.TypeA.Invariance

/-!
# The box tensor product in both variables at once

A morphism `f : M → M'` of type `A` modules and a homomorphism `F` from `N` to `N'` of type `D`
structures induce chain maps `T_f` (`TauCeti.TypeDStructure.typeABoxMapOfHom`) and `T_F`
(`TauCeti.TypeDStructure.typeABoxMap`) of box tensor products. The square

`M ⊠ N → M' ⊠ N → M' ⊠ N'`, `M ⊠ N → M ⊠ N' → M' ⊠ N'`

does not commute in general, since `T_f` and `T_F` both distribute the coefficients of `N` and `N'`
over several operations. This file shows that it commutes up to a chain homotopy, so that the
homology of the box tensor product of bounded type `D` structures is functorial in the two
variables together.

The homotopy `K` (`TauCeti.TypeDStructure.typeABoxInterchange`) sums the terms
`f_{i+j+2}(φ, δ, …, δ, F, δ', …, δ')`, in which `F` is an input of a component of `f`. It is the
component from `M` to `M'` of the map which `F` induces on the box tensor products with the mapping
cone of `f`. The identity

`T_F ∘ T_f + T_f ∘ T_F = ∂' ∘ K + K ∘ ∂`

is a component of the statement that `f` induces a chain map of box tensor products with the
mapping cone of `F`.

## Main definitions

* `TauCeti.TypeDStructure.typeABoxInterchange`: the homotopy `K`.

## Main results

* `TauCeti.TypeDStructure.typeABoxMap_typeABoxMapOfHom_add_of_isBounded`: the homotopy identity on
  row vectors.
* `TauCeti.TypeDStructure.typeABoxTensorMap_comp_typeABoxTensorMapOfHom_sub_of_isBounded`: the
  homotopy identity over the idempotents.
* `TauCeti.TypeDStructure.homologyMap_typeABoxTensorMap_homologyMap_typeABoxTensorMapOfHom`: the
  square of homologies commutes.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (the maps `f ⊠ id` and `id ⊠ F` and their composites, up to homotopy).
-/

public section

namespace TauCeti

namespace TypeDStructure

variable {R A M M' : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] {d : A →ₗ[R] A} {S : Type*} {ι : S → A} {X X' : Type*}
  [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] {N : TypeDStructure d ι X}
  {N' : TypeDStructure d ι X'} {Mm : UngradedAInfinityRightModule d M}
  {Mm' : UngradedAInfinityRightModule d M'} {f : UngradedAInfinityRightModuleHom Mm Mm'}
  {F : Matrix X X' A}

variable (N N' f F) in
/-- The **interchange homotopy** of a morphism `f : M → M'` of `A∞` modules and a matrix `F` from
`N` to `N'`: on row vectors, `φ ↦ ∑_{i, j} f_{i+j+2}(φ, δ, …, δ, F, δ', …, δ')`, evaluated along
the paths of generators which step through an entry of `F` once. It is the component from `M` to
`M'` of the map induced by `F` on the box tensor products with the mapping cone of `f`. As for
`TauCeti.TypeDStructure.typeABoxMap`, the sum is finite when `N` and `N'`, or `M`, `M'` and `f`, are
bounded, and the construction is `0` by convention otherwise. -/
noncomputable def typeABoxInterchange : (X → M) →ₗ[R] X' → M' :=
  (LinearMap.snd R M M').compLeft X' ∘ₗ typeABoxMap N N' f.cone F ∘ₗ
    (LinearMap.inl R M M').compLeft X

theorem typeABoxInterchange_apply (φ : X → M) (z : X') :
    typeABoxInterchange N N' f F φ z = (typeABoxMap N N' f.cone F (fun x => (φ x, 0)) z).2 :=
  (rfl)

/-- The interchange homotopy is unchanged by assigning unit idempotents. -/
@[simp]
theorem typeABoxInterchange_withUnitIdem :
    typeABoxInterchange N.withUnitIdem N'.withUnitIdem f F = typeABoxInterchange N N' f F := by
  rw [typeABoxInterchange, typeABoxInterchange, typeABoxMap_withUnitIdem]

/-- The map induced by `f` on the box tensor products with the mapping cone of `F` is block
triangular, with diagonal blocks the maps induced on the box tensor products with `N` and `N'`, and
the interchange homotopy off the diagonal, when the operations of the matrix module of `X ⊕ X'` for
the mapping cone of `f` vanish along `fromBlocks δ F 0 δ'` from some arity on. -/
theorem typeABoxMapOfHom_cone_sumElim {hF : F ∈ morphisms N N'}
    {hF' : morphismDifferential N N' F = 0} {K : ℕ}
    (hK : ∀ n, K ≤ n →
      (f.cone.matrixAct (X ⊕ X') n fun _ => Matrix.fromBlocks N.coeff F 0 N'.coeff) = 0)
    (a : X → M) (b : X' → M) :
    (cone N N' F hF hF').typeABoxMapOfHom f (Sum.elim a b) =
      Sum.elim (N.typeABoxMapOfHom f a)
        (typeABoxInterchange N N' f F a + N'.typeABoxMapOfHom f b) := by
  funext w
  have hw : (fun x => (Sum.elim a b x, (0 : M'))) =
      Sum.elim (fun x => (a x, 0)) fun x => (b x, 0) := by
    funext x
    cases x <;> rfl
  rw [typeABoxMapOfHom_apply, hw, typeABoxDifferential_cone_sumElim hK]
  cases w <;> simp [typeABoxMapOfHom_apply, typeABoxInterchange_apply]

/-- **The maps induced in the two variables commute up to homotopy.** Over a ring of characteristic
two, let `N` and `N'` be bounded type `D` structures, `f : M → M'` a morphism of `A∞` modules and
`F` a cycle of the morphism differential. Then `T_F ∘ T_f + T_f ∘ T_F = ∂' ∘ K + K ∘ ∂`, with
`K = TauCeti.TypeDStructure.typeABoxInterchange`. -/
theorem typeABoxMap_typeABoxMapOfHom_add_of_isBounded [CharP R 2] (hN : N.IsBounded)
    (hN' : N'.IsBounded) (f : UngradedAInfinityRightModuleHom Mm Mm')
    (hF' : morphismDifferential N N' F = 0) (φ : X → M) :
    typeABoxMap N N' Mm' F (N.typeABoxMapOfHom f φ) +
        N'.typeABoxMapOfHom f (typeABoxMap N N' Mm F φ) =
      N'.typeABoxDifferential Mm' (typeABoxInterchange N N' f F φ) +
        typeABoxInterchange N N' f F (N.typeABoxDifferential Mm φ) := by
  -- With unit idempotents every matrix is a morphism, so the cycle `F` has a mapping cone.
  rw [← isBounded_withUnitIdem_iff] at hN hN'
  rw [← morphismDifferential_withUnitIdem] at hF'
  have hC := isBounded_cone (hF := mem_morphisms_withUnitIdem N N' F) (hF' := hF') hN hN'
  obtain ⟨K, hK⟩ := hC.exists_matrixAct_eq_zero
  obtain ⟨K', hK'⟩ := hC.exists_matrixAct_eq_zero
  obtain ⟨K'', hK''⟩ := hC.exists_matrixAct_eq_zero
  simp only [cone_coeff] at hK hK' hK''
  -- The map induced by `f` commutes with the box tensor differentials of the mapping cone.
  have h := typeABoxDifferential_typeABoxMapOfHom_of_isBounded _ f hC (Sum.elim φ 0)
  rw [typeABoxMapOfHom_cone_sumElim (hK'' f.cone), typeABoxDifferential_cone_sumElim (hK' Mm'),
    typeABoxDifferential_cone_sumElim (hK Mm), typeABoxMapOfHom_cone_sumElim (hK'' f.cone),
    map_zero, map_zero, add_zero, add_zero] at h
  have hz := congrArg (· ∘ Sum.inr) h
  simp only [Sum.elim_comp_inr, typeABoxDifferential_withUnitIdem, typeABoxMap_withUnitIdem,
    typeABoxInterchange_withUnitIdem, typeABoxMapOfHom_withUnitIdem] at hz
  rw [← sub_eq_zero, sub_eq_add_neg, neg_eq_self_of_charTwo R] at hz ⊢
  rw [← hz]
  abel

/-! ### The box tensor product over the idempotents -/

section StrictUnit

variable [CharP R 2] (hMm : Mm.IsStrictlyUnital ι) (hMm' : Mm'.IsStrictlyUnital ι)
  (hι : ∀ s, d (ι s) = 0) (hf : f.IsStrictlyUnital ι) (hF : F * N'.idMorphism = F)

include hMm hMm' hι hf hF in
/-- The interchange homotopy lands in the box tensor product over the idempotents, for a strictly
unital morphism of strictly unital modules whose idempotents are cycles, when the target idempotents
fix the columns of `F`. -/
theorem typeABoxInterchange_mem_typeABoxTensor (φ : X → M) :
    typeABoxInterchange N N' f F φ ∈ N'.typeABoxTensor Mm' :=
  (hf.mem_typeABoxTensor_cone_iff.mp
    (typeABoxMap_mem_typeABoxTensor (hf.cone hMm hMm') hι hF fun x => (φ x, 0))).2

variable (N N') in
/-- The **interchange homotopy over the idempotents**: the restriction of
`TauCeti.TypeDStructure.typeABoxInterchange` to a map `M ⊗ N → M' ⊗ N'`. -/
noncomputable def typeABoxTensorInterchange : N.typeABoxTensor Mm →ₗ[R] N'.typeABoxTensor Mm' :=
  (typeABoxInterchange N N' f F).restrict fun φ _ =>
    typeABoxInterchange_mem_typeABoxTensor hMm hMm' hι hf hF φ

@[simp]
theorem coe_typeABoxTensorInterchange_apply (φ : N.typeABoxTensor Mm) :
    (typeABoxTensorInterchange N N' hMm hMm' hι hf hF φ : X' → M') =
      typeABoxInterchange N N' f F φ :=
  (rfl)

variable (hN : N.IsBounded) (hN' : N'.IsBounded) (hF' : morphismDifferential N N' F = 0)

include hN hN' hF' in
/-- **The maps induced in the two variables commute up to chain homotopy over the idempotents**, for
bounded type `D` structures: `T_F ∘ T_f - T_f ∘ T_F = ∂' ∘ K + K ∘ ∂`. -/
theorem typeABoxTensorMap_comp_typeABoxTensorMapOfHom_sub_of_isBounded :
    typeABoxTensorMap N N' Mm' hMm' hι hF ∘ₗ N.typeABoxTensorMapOfHom hMm hMm' hι hf -
        N'.typeABoxTensorMapOfHom hMm hMm' hι hf ∘ₗ typeABoxTensorMap N N' Mm hMm hι hF =
      N'.typeABoxTensorDifferential hMm' hι ∘ₗ typeABoxTensorInterchange N N' hMm hMm' hι hf hF +
        typeABoxTensorInterchange N N' hMm hMm' hι hf hF ∘ₗ
          N.typeABoxTensorDifferential hMm hι := by
  refine LinearMap.ext fun φ => Subtype.ext ?_
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_sub,
    Submodule.coe_add, coe_typeABoxTensorMap_apply, coe_typeABoxTensorMapOfHom_apply,
    coe_typeABoxTensorDifferential_apply, coe_typeABoxTensorInterchange_apply]
  rw [sub_eq_add_neg, neg_eq_self_of_charTwo R,
    typeABoxMap_typeABoxMapOfHom_add_of_isBounded hN hN' f hF']

/-- **The homology of the box tensor product is functorial in the two variables together**: for a
strictly unital morphism `f : M → M'` and a homomorphism `F` from `N` to `N'` of bounded type `D`
structures, the maps induced on homology by `T_f` and `T_F` commute. -/
theorem homologyMap_typeABoxTensorMap_homologyMap_typeABoxTensorMapOfHom
    (c : (N.typeABoxTensorDifferential hMm hι).homology
      (typeABoxTensorDifferential_comp_self_eq_zero_of_isBounded hMm hι hN)) :
    LinearMap.homologyMap (typeABoxTensorMap N N' Mm' hMm' hι hF)
        (typeABoxTensorDifferential_comp_self_eq_zero_of_isBounded hMm' hι hN)
        (typeABoxTensorDifferential_comp_self_eq_zero_of_isBounded hMm' hι hN')
        (typeABoxTensorMap_comp_typeABoxTensorDifferential_of_isBounded hMm' hι hN hN' hF hF')
        (LinearMap.homologyMap (N.typeABoxTensorMapOfHom hMm hMm' hι hf) _ _
          (typeABoxTensorMapOfHom_comp_typeABoxTensorDifferential_of_isBounded hMm hMm' hι hN hf)
          c) =
      LinearMap.homologyMap (N'.typeABoxTensorMapOfHom hMm hMm' hι hf)
        (typeABoxTensorDifferential_comp_self_eq_zero_of_isBounded hMm hι hN') _
        (typeABoxTensorMapOfHom_comp_typeABoxTensorDifferential_of_isBounded hMm hMm' hι hN' hf)
        (LinearMap.homologyMap (typeABoxTensorMap N N' Mm hMm hι hF) _ _
          (typeABoxTensorMap_comp_typeABoxTensorDifferential_of_isBounded hMm hι hN hN' hF hF')
          c) := by
  rw [LinearMap.homologyMap_homologyMap, LinearMap.homologyMap_homologyMap]
  exact congr($(LinearMap.homologyMap_eq_of_sub_eq _ _ _ _ _ _ _
    (typeABoxTensorMap_comp_typeABoxTensorMapOfHom_sub_of_isBounded hMm hMm' hι hf hF hN hN' hF'))
    c)

end StrictUnit

end TypeDStructure

end TauCeti

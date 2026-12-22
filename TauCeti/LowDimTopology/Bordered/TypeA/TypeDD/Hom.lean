/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.LTensor
public import TauCeti.LowDimTopology.Bordered.TypeA.Invariance
public import TauCeti.LowDimTopology.Bordered.TypeA.TypeDD
public import TauCeti.LowDimTopology.Bordered.TypeA.TypeDD.RowMatrix
import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded.ConeHom

/-!
# Morphisms of type `A` modules on the box tensor product with a type `DD` structure

Let `N` be a type `DD` structure over `A` and `B`, written as a type `D` structure over `A ⊗ B`
with generators `Y`, over a ring of characteristic two. For a type `A` module `M` over `A`, the box
tensor product of the `A∞` module `B ⊗ M` over `A ⊗ B`
(`TauCeti.UngradedAInfinityRightModule.lTensor`) with `N` is the differential `B`-module
`B ⊗ (M ⊠ N)` of the type `D` structure `M ⊠ N` over `B`
(`TauCeti.LowDimTopology.Bordered.TypeA.TypeDD`): its elements are the row vectors
`φ : Y → B ⊗ M`. This file shows that morphisms and homotopies of type `A` modules act on it
`B`-linearly, and that `T_{B ⊗ g} ∘ T_{B ⊗ f}` is homotopic to the identity when `g ∘ f` is
homotopic to the identity of `M`. Written as matrices on the generators of `M ⊠ N`, these maps give
the functoriality and homotopy invariance of `M ⊠ N` in the type `A` module, as type `D` structures
over `B`.

A morphism `f : M → M'` of `A∞` modules gives the morphism `B ⊗ f : B ⊗ M → B ⊗ M'` over `A ⊗ B`
(`TauCeti.UngradedAInfinityRightModuleHom.lTensor`), and hence the map
`T_{B ⊗ f} : B ⊗ (M ⊠ N) → B ⊗ (M' ⊠ N)` of row vectors
(`TauCeti.TypeDStructure.typeABoxMapOfHom`). Its `z`-component sums, over the paths
`y₀ → ⋯ → yₙ = z` of nonzero coefficients `δ yᵢ₋₁ yᵢ = aᵢ ⊗ bᵢ` of `N`, the terms
`b₀ b₁ ⋯ bₙ ⊗ f_{n+1}(m, a₁, …, aₙ)` at `φ y₀ = b₀ ⊗ m`.

* **`B`-linearity.** Unlike the box tensor differential, which satisfies the Leibniz rule for
  `d_B`, the map `T_{B ⊗ f}` is `B`-linear for the left action of `B`
  (`TauCeti.TypeDStructure.typeABoxMapOfHom_lTensor_smul_of_isBounded`,
  `TauCeti.TypeDStructure.typeABoxMapOfHom_lTensor_smul_of_act_eq_zero`), because every component
  of `B ⊗ f`, `f₁` included, commutes with left multiplication on the factor `B`. The same holds
  for the homotopy `T_{B ⊗ H}` induced by a homotopy `H` of morphisms
  (`TauCeti.TypeDStructure.typeABoxHomotopy_lTensor_smul_of_isBounded`,
  `TauCeti.TypeDStructure.typeABoxHomotopy_lTensor_smul_of_act_eq_zero`).
* **One-sided homotopy invariance.** Let `f : M → M'` and `g : M' → M` be morphisms with a
  homotopy `H` between `g ∘ f` and the identity of `M`. Since `B ⊗ −` preserves composites and
  identities (`TauCeti.UngradedAInfinityRightModuleHom.lTensor_comp`,
  `TauCeti.UngradedAInfinityRightModuleHom.lTensor_id`), the homotopy invariance of the type `A`
  box tensor product (`TauCeti.LowDimTopology.Bordered.TypeA.Invariance`) gives

  `T_{B ⊗ g} ∘ T_{B ⊗ f} + id = ∂ ∘ T_{B ⊗ H} + T_{B ⊗ H} ∘ ∂`

  on `B ⊗ (M ⊠ N)`, for a bounded type `DD` structure
  (`TauCeti.TypeDStructure.typeABoxMapOfHom_lTensor_typeABoxMapOfHom_lTensor_add_of_isBounded`) and
  for bounded modules, morphisms and homotopies
  (`TauCeti.TypeDStructure.typeABoxMapOfHom_lTensor_typeABoxMapOfHom_lTensor_add_of_act_eq_zero`).

For strictly unital modules, morphisms and homotopies, these maps preserve the box tensor products
over the idempotents `ιA s ⊗ ιB t` of `A ⊗ B` when those are cycles, by
`TauCeti.TypeDStructure.typeABoxMapOfHom_mem_typeABoxTensor` and
`TauCeti.TypeDStructure.typeABoxHomotopy_mem_typeABoxTensor`, since `B ⊗ −` preserves strict
unitality (`TauCeti.UngradedAInfinityRightModuleHom.IsStrictlyUnital.lTensor`,
`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.IsStrictlyUnital.lTensor`).

**The morphisms of `M ⊠ N`.** Let `M` and `M'` be strictly unital, with bases adapted to the
idempotents, so that `M ⊠ N` and `M' ⊠ N` are type `D` structures over `B`
(`TauCeti.TypeDStructure.typeABoxTypeD`). The matrices
(`TauCeti.TypeDStructure.boxRowMatrix`) of `T_{B ⊗ f}` and `T_{B ⊗ H}` on their generators are the
morphism `M ⊠ f` (`TauCeti.TypeDStructure.typeABoxTypeDMapOfHom`) and the morphism `M ⊠ H`
(`TauCeti.TypeDStructure.typeABoxTypeDHomotopy`) from `M ⊠ N` to `M' ⊠ N`. For a bounded type
`DD` structure and strictly unital morphisms and homotopies, `M ⊠ f` is a homomorphism
(`TauCeti.TypeDStructure.typeABoxTypeDMapOfHom_mem_morphisms`,
`TauCeti.TypeDStructure.morphismDifferential_typeABoxTypeDMapOfHom_eq_zero`),
`M ⊠ id = id` (`TauCeti.TypeDStructure.typeABoxTypeDMapOfHom_id`),
`(M ⊠ f) * (M' ⊠ g) = M ⊠ (g ∘ f)`
(`TauCeti.TypeDStructure.typeABoxTypeDMapOfHom_mul_typeABoxTypeDMapOfHom`), and a homotopy `H`
between `f` and `g` gives `∂(M ⊠ H) = M ⊠ f + M ⊠ g`
(`TauCeti.TypeDStructure.morphismDifferential_typeABoxTypeDHomotopy`). Hence, if `H` is a
homotopy between `g ∘ f` and the identity of `M`, then `∂(M ⊠ H) = (M ⊠ f) * (M' ⊠ g) + id`
(`TauCeti.TypeDStructure.morphismDifferential_typeABoxTypeDHomotopy_eq_mul_add_idMorphism`):
with the same statement for `f ∘ g`, a homotopy equivalence of type `A` modules induces a
homotopy equivalence `M ⊠ N ≃ M' ⊠ N` of type `D` structures over `B`. The invariance in the
type `DD` structure, for a bounded module, is in
`TauCeti.LowDimTopology.Bordered.TypeA.TypeDD.Invariance`.

## Main definitions

* `TauCeti.TypeDStructure.typeABoxTypeDMapOfHom`: the morphism `M ⊠ f` of type `D` structures over
  `B` induced by a morphism `f` of type `A` modules.
* `TauCeti.TypeDStructure.typeABoxTypeDHomotopy`: the morphism `M ⊠ H` induced by a homotopy `H`.

## Main results

* `TauCeti.TypeDStructure.typeABoxMapOfHom_lTensor_smul_of_act_eq_zero` and
  `TauCeti.TypeDStructure.typeABoxHomotopy_lTensor_smul_of_act_eq_zero`: the maps and homotopies
  induced on `B ⊗ (M ⊠ N)` are `B`-linear, here for bounded modules, morphisms and homotopies.
* `TauCeti.TypeDStructure.typeABoxMapOfHom_lTensor_typeABoxMapOfHom_lTensor_add_of_act_eq_zero`:
  `T_{B ⊗ g} ∘ T_{B ⊗ f}` is homotopic to the identity of `B ⊗ (M ⊠ N)` when `g ∘ f` is homotopic
  to the identity of `M`.
* `TauCeti.TypeDStructure.morphismDifferential_typeABoxTypeDMapOfHom_eq_zero`: `∂(M ⊠ f) = 0`.
* `TauCeti.TypeDStructure.typeABoxTypeDMapOfHom_mul_typeABoxTypeDMapOfHom`,
  `TauCeti.TypeDStructure.typeABoxTypeDMapOfHom_id` and
  `TauCeti.TypeDStructure.typeABoxTypeDMapOfHom_add`: functoriality and additivity of `M ⊠ N` in
  `M`.
* `TauCeti.TypeDStructure.morphismDifferential_typeABoxTypeDHomotopy`: `∂(M ⊠ H) = M ⊠ f + M ⊠ g`.
* `TauCeti.TypeDStructure.morphismDifferential_typeABoxTypeDHomotopy_eq_mul_add_idMorphism`:
  homotopy invariance of `M ⊠ N` in the type `A` module.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2
  (the box tensor product of a type `A` module with a type `DD` structure, and its invariance).
-/

public section

open scoped TensorProduct
open Finset

namespace TauCeti

namespace TypeDStructure

open UngradedAInfinityRightModuleHom

variable {R A B M M' : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [CharP R 2] {dA : A →ₗ[R] A}
  {dB : B →ₗ[R] B} {S T : Type*} {ιA : S → A} {ιB : T → B} {Y : Type*} [Fintype Y]
  [DecidableEq Y] (hB : IsUngradedDGAlgebra dB) {Mm : UngradedAInfinityRightModule dA M}
  {Mm' : UngradedAInfinityRightModule dA M'} (N : TypeDDStructure dA dB ιA ιB Y)

/-! ### `B`-linearity -/

/-- The map induced by `B ⊗ f` is `B`-linear once the operations of the matrix module of its
mapping cone vanish along `δ` from some arity on: every term is a component of `B ⊗ f`. -/
private theorem typeABoxMapOfHom_lTensor_smul_of_bound (f : UngradedAInfinityRightModuleHom Mm Mm')
    {K : ℕ} (hK : ∀ n, K ≤ n → ((f.lTensor hB).cone.matrixAct Y n fun _ => N.coeff) = 0) (b : B)
    (φ : Y → B ⊗[R] M) :
    N.typeABoxMapOfHom (f.lTensor hB) (b • φ) = b • N.typeABoxMapOfHom (f.lTensor hB) φ := by
  funext z
  simp only [Pi.smul_apply, N.typeABoxMapOfHom_apply_eq_sum _ hK, smul_sum, smul_ite, smul_zero,
    lTensor_map, MultilinearMap.lTensorMul_apply_smul]

/-- **The map induced by `B ⊗ f` on `B ⊗ (M ⊠ N)` is `B`-linear**, for a bounded type `DD`
structure: `T_{B ⊗ f} (b • φ) = b • T_{B ⊗ f} φ` on the row vectors `Y → B ⊗ M`. -/
theorem typeABoxMapOfHom_lTensor_smul_of_isBounded (hN : N.IsBounded)
    (f : UngradedAInfinityRightModuleHom Mm Mm') (b : B) (φ : Y → B ⊗[R] M) :
    N.typeABoxMapOfHom (f.lTensor hB) (b • φ) = b • N.typeABoxMapOfHom (f.lTensor hB) φ :=
  let ⟨_, hK⟩ := hN.exists_matrixAct_eq_zero
  typeABoxMapOfHom_lTensor_smul_of_bound hB N f (hK _) b φ

/-- **The map induced by `B ⊗ f` on `B ⊗ (M ⊠ N)` is `B`-linear**, when the operations of `M` and
`M'` and the components of `f` vanish from arity `K` on: `T_{B ⊗ f} (b • φ) = b • T_{B ⊗ f} φ`. -/
theorem typeABoxMapOfHom_lTensor_smul_of_act_eq_zero {f : UngradedAInfinityRightModuleHom Mm Mm'}
    {K : ℕ} (hM : ∀ n, K ≤ n → Mm.act n = 0) (hM' : ∀ n, K ≤ n → Mm'.act n = 0)
    (hf : ∀ n, K ≤ n → f.map n = 0) (b : B) (φ : Y → B ⊗[R] M) :
    N.typeABoxMapOfHom (f.lTensor hB) (b • φ) = b • N.typeABoxMapOfHom (f.lTensor hB) φ :=
  typeABoxMapOfHom_lTensor_smul_of_bound hB N f (K := K + 1)
    (N.cone_matrixAct_eq_zero_of_act_eq_zero (Mm.lTensor_act_eq_zero_of_le hB hM)
      (Mm'.lTensor_act_eq_zero_of_le hB hM')
      fun n hn => lTensor_map_eq_zero hB (hf n (by omega))) b φ

/-- The homotopy induced by `B ⊗ H` is `B`-linear once the operations of the matrix module of the
mapping cone of its morphism `(id, h)` vanish along `δ` from some arity on. -/
private theorem typeABoxHomotopy_lTensor_smul_of_bound
    {f g : UngradedAInfinityRightModuleHom Mm Mm'} (H : Homotopy f g) {K : ℕ}
    (hK : ∀ n, K ≤ n → ((H.lTensor hB).toConeHom.cone.matrixAct Y n fun _ => N.coeff) = 0) (b : B)
    (φ : Y → B ⊗[R] M) :
    N.typeABoxHomotopy (H.lTensor hB) (b • φ) = b • N.typeABoxHomotopy (H.lTensor hB) φ := by
  funext z
  simp only [Pi.smul_apply, N.typeABoxHomotopy_apply_eq_sum _ hK, smul_sum, smul_ite, smul_zero,
    Homotopy.lTensor_map, MultilinearMap.lTensorMul_apply_smul]

/-- **The homotopy induced by `B ⊗ H` on `B ⊗ (M ⊠ N)` is `B`-linear**, for a bounded type `DD`
structure: `T_{B ⊗ H} (b • φ) = b • T_{B ⊗ H} φ`. -/
theorem typeABoxHomotopy_lTensor_smul_of_isBounded (hN : N.IsBounded)
    {f g : UngradedAInfinityRightModuleHom Mm Mm'} (H : Homotopy f g) (b : B)
    (φ : Y → B ⊗[R] M) :
    N.typeABoxHomotopy (H.lTensor hB) (b • φ) = b • N.typeABoxHomotopy (H.lTensor hB) φ :=
  let ⟨_, hK⟩ := hN.exists_matrixAct_eq_zero
  typeABoxHomotopy_lTensor_smul_of_bound hB N H (hK _) b φ

/-- **The homotopy induced by `B ⊗ H` on `B ⊗ (M ⊠ N)` is `B`-linear**, when the operations of
`M` and `M'`, the components of `f` and `g` and those of the homotopy `H` vanish from arity `K` on:
`T_{B ⊗ H} (b • φ) = b • T_{B ⊗ H} φ`. -/
theorem typeABoxHomotopy_lTensor_smul_of_act_eq_zero
    {f g : UngradedAInfinityRightModuleHom Mm Mm'} {H : Homotopy f g} {K : ℕ}
    (hM : ∀ n, K ≤ n → Mm.act n = 0) (hM' : ∀ n, K ≤ n → Mm'.act n = 0)
    (hf : ∀ n, K ≤ n → f.map n = 0) (hg : ∀ n, K ≤ n → g.map n = 0)
    (hH : ∀ n, K ≤ n → H.map n = 0) (b : B) (φ : Y → B ⊗[R] M) :
    N.typeABoxHomotopy (H.lTensor hB) (b • φ) = b • N.typeABoxHomotopy (H.lTensor hB) φ := by
  -- The operations of `B ⊗ M`, `B ⊗ M'`, the mapping cone of `B ⊗ f + B ⊗ g` and the components
  -- of `(id, B ⊗ h)` vanish from arity `K + 1` on.
  have hM₁ := Mm.lTensor_act_eq_zero_of_le hB hM
  have hcone (n : ℕ) (hn : K + 1 ≤ n) : (f.lTensor hB + g.lTensor hB).cone.act n = 0 :=
    cone_act_eq_zero _ (hM₁ n hn) (Mm'.lTensor_act_eq_zero_of_le hB hM' n hn) <|
      add_map_eq_zero (lTensor_map_eq_zero hB (hf n (by omega)))
        (lTensor_map_eq_zero hB (hg n (by omega)))
  have hΦ (n : ℕ) (hn : K + 1 ≤ n) : (H.lTensor hB).toConeHom.map n = 0 :=
    (H.lTensor hB).toConeHom_map_eq_zero (by omega)
      (Homotopy.lTensor_map_eq_zero hB (hH n (by omega)))
  exact typeABoxHomotopy_lTensor_smul_of_bound hB N H
    (N.cone_matrixAct_eq_zero_of_act_eq_zero hM₁ hcone hΦ) b φ

/-! ### One-sided homotopy invariance -/

/-- **`T_{B ⊗ g} ∘ T_{B ⊗ f}` is homotopic to the identity, for a bounded type `DD` structure.**
Over a ring of characteristic two, let `H` be a homotopy between the composite of morphisms
`f : M → M'` and `g : M' → M` and the identity of `M`. Then on the row vectors `Y → B ⊗ M`,
`T_{B ⊗ g} ∘ T_{B ⊗ f} + id = ∂ ∘ T_{B ⊗ H} + T_{B ⊗ H} ∘ ∂`. -/
theorem typeABoxMapOfHom_lTensor_typeABoxMapOfHom_lTensor_add_of_isBounded (hN : N.IsBounded)
    {f : UngradedAInfinityRightModuleHom Mm Mm'} {g : UngradedAInfinityRightModuleHom Mm' Mm}
    (H : Homotopy (g.comp f) (UngradedAInfinityRightModuleHom.id Mm)) (φ : Y → B ⊗[R] M) :
    N.typeABoxMapOfHom (g.lTensor hB) (N.typeABoxMapOfHom (f.lTensor hB) φ) + φ =
      N.typeABoxDifferential (Mm.lTensor hB) (N.typeABoxHomotopy (H.lTensor hB) φ) +
        N.typeABoxHomotopy (H.lTensor hB) (N.typeABoxDifferential (Mm.lTensor hB) φ) := by
  -- `B ⊗ −` preserves the composite and the identity, so `B ⊗ H` is a homotopy between
  -- `B ⊗ g ∘ B ⊗ f` and the identity of `B ⊗ M`, up to the way it is written.
  have hcomp : N.typeABoxMapOfHom ((g.comp f).lTensor hB) =
      N.typeABoxMapOfHom (g.lTensor hB) ∘ₗ N.typeABoxMapOfHom (f.lTensor hB) := by
    rw [lTensor_comp]
    exact N.typeABoxMapOfHom_comp_of_isBounded _ _ hN
  have hid :
      N.typeABoxMapOfHom ((UngradedAInfinityRightModuleHom.id Mm).lTensor hB) = LinearMap.id := by
    rw [lTensor_id]
    exact N.typeABoxMapOfHom_id_of_isBounded hN
  have h := N.typeABoxMapOfHom_add_typeABoxMapOfHom_of_isBounded hN (H.lTensor hB) φ
  rwa [hcomp, hid, LinearMap.comp_apply, LinearMap.id_apply] at h

/-- **`T_{B ⊗ g} ∘ T_{B ⊗ f}` is homotopic to the identity, for bounded modules.** Over a
ring of characteristic two, let the operations of `M` and `M'`, the components of morphisms
`f : M → M'` and `g : M' → M`, and those of a homotopy `H` between `g ∘ f` and the identity of
`M` vanish from arity `K` on. Then on the row vectors `Y → B ⊗ M`, whatever the type `DD` structure,
`T_{B ⊗ g} ∘ T_{B ⊗ f} + id = ∂ ∘ T_{B ⊗ H} + T_{B ⊗ H} ∘ ∂`. -/
theorem typeABoxMapOfHom_lTensor_typeABoxMapOfHom_lTensor_add_of_act_eq_zero
    {f : UngradedAInfinityRightModuleHom Mm Mm'} {g : UngradedAInfinityRightModuleHom Mm' Mm}
    (H : Homotopy (g.comp f) (UngradedAInfinityRightModuleHom.id Mm)) {K : ℕ}
    (hM : ∀ n, K ≤ n → Mm.act n = 0) (hM' : ∀ n, K ≤ n → Mm'.act n = 0)
    (hf : ∀ n, K ≤ n → f.map n = 0) (hg : ∀ n, K ≤ n → g.map n = 0)
    (hH : ∀ n, K ≤ n → H.map n = 0) (φ : Y → B ⊗[R] M) :
    N.typeABoxMapOfHom (g.lTensor hB) (N.typeABoxMapOfHom (f.lTensor hB) φ) + φ =
      N.typeABoxDifferential (Mm.lTensor hB) (N.typeABoxHomotopy (H.lTensor hB) φ) +
        N.typeABoxHomotopy (H.lTensor hB) (N.typeABoxDifferential (Mm.lTensor hB) φ) := by
  -- All the operations and components involved vanish from arity `K + K + 1` on: those of `B ⊗ M`
  -- and `B ⊗ M'` from `K + 1`, those of `B ⊗ (g ∘ f)` from `K + K`, those of `B ⊗ id` from `1`.
  have hM₁ (n : ℕ) (hn : K + K + 1 ≤ n) : (Mm.lTensor hB).act n = 0 :=
    Mm.lTensor_act_eq_zero_of_le hB hM n (by omega)
  have hM₁' (n : ℕ) (hn : K + K + 1 ≤ n) : (Mm'.lTensor hB).act n = 0 :=
    Mm'.lTensor_act_eq_zero_of_le hB hM' n (by omega)
  have hcomp : N.typeABoxMapOfHom ((g.comp f).lTensor hB) =
      N.typeABoxMapOfHom (g.lTensor hB) ∘ₗ N.typeABoxMapOfHom (f.lTensor hB) := by
    rw [lTensor_comp]
    exact N.typeABoxMapOfHom_comp_of_act_eq_zero _ _ hM₁ hM₁' hM₁
      (fun n hn => lTensor_map_eq_zero hB (hf n (by omega)))
      (fun n hn => lTensor_map_eq_zero hB (hg n (by omega)))
  have hid :
      N.typeABoxMapOfHom ((UngradedAInfinityRightModuleHom.id Mm).lTensor hB) = LinearMap.id := by
    rw [lTensor_id]
    exact N.typeABoxMapOfHom_id_of_act_eq_zero hM₁
  have h := N.typeABoxMapOfHom_add_typeABoxMapOfHom_of_act_eq_zero (H.lTensor hB) hM₁ hM₁
    (fun n hn => lTensor_map_eq_zero hB (g.comp_map_eq_zero f hf hg (by omega)))
    (fun n hn => lTensor_map_eq_zero hB (id_map_eq_zero (by omega)))
    (fun n hn => Homotopy.lTensor_map_eq_zero hB (hH n (by omega))) φ
  rwa [hcomp, hid, LinearMap.comp_apply, LinearMap.id_apply] at h

/-! ### The morphisms of `M ⊠ N` induced by morphisms of type `A` modules -/

section Matrix

variable {M'' : Type*} [AddCommGroup M''] [Module R M'']
  {Mm'' : UngradedAInfinityRightModule dA M''} {X X' X'' : Type*} (σ : X → S)
  (bM : Module.Basis X R M) (σ' : X' → S) (bM' : Module.Basis X' R M')

/-- **The morphism `M ⊠ f` of type `D` structures over `B`** induced by a morphism `f : M → M'`
of `A∞` modules over `A`: the matrix (`TauCeti.TypeDStructure.boxRowMatrix`) of the map
`T_{B ⊗ f}` from the row vectors of `B ⊗ M` to those of `B ⊗ M'`, on the generators `e_x ⊗ y` of
`M ⊠ N` and `e'_{x'} ⊗ y'` of `M' ⊠ N`. Its entry at `(e_x ⊗ y, e'_{x'} ⊗ y')` is the coefficient
of `e'_{x'}` in the entry at `y'` of `T_{B ⊗ f}` applied to the row vector `ι_t ⊗ e_x` at `y`, where
`t` is the `B`-idempotent of `y` (`TauCeti.TypeDStructure.typeABoxTypeDMapOfHom_apply`). The map
`T_{B ⊗ f}` sums the components of `B ⊗ f` along the paths of coefficients of `N`, and is `0` by
convention when these sums are not finite. For a bounded type `DD` structure and a strictly
unital morphism, `M ⊠ f` is a homomorphism from `M ⊠ N` to `M' ⊠ N`
(`TauCeti.TypeDStructure.typeABoxTypeDMapOfHom_mem_morphisms`,
`TauCeti.TypeDStructure.morphismDifferential_typeABoxTypeDMapOfHom_eq_zero`). -/
noncomputable def typeABoxTypeDMapOfHom (f : UngradedAInfinityRightModuleHom Mm Mm') :
    Matrix (N.boxGenerators σ) (N.boxGenerators σ') B :=
  boxRowMatrix N N σ bM σ' bM' (N.typeABoxMapOfHom (f.lTensor hB))

/-- **The homotopy `M ⊠ H` of morphisms of type `D` structures over `B`** induced by a homotopy `H`
between morphisms `f, g : M → M'` of `A∞` modules: the matrix of the map `T_{B ⊗ H}` from the row
vectors of `B ⊗ M` to those of `B ⊗ M'`. For a bounded type `DD` structure and strictly unital
morphisms and homotopy, `∂(M ⊠ H) = M ⊠ f + M ⊠ g`
(`TauCeti.TypeDStructure.morphismDifferential_typeABoxTypeDHomotopy`). -/
noncomputable def typeABoxTypeDHomotopy {f g : UngradedAInfinityRightModuleHom Mm Mm'}
    (H : Homotopy f g) : Matrix (N.boxGenerators σ) (N.boxGenerators σ') B :=
  boxRowMatrix N N σ bM σ' bM' (N.typeABoxHomotopy (H.lTensor hB))

/-- The entry of `M ⊠ f` at `(e_x ⊗ y, e'_{x'} ⊗ y')` is the coefficient of `e'_{x'}` in the entry
at `y'` of `T_{B ⊗ f} (ι_t ⊗ e_x)`. -/
theorem typeABoxTypeDMapOfHom_apply (f : UngradedAInfinityRightModuleHom Mm Mm')
    (p : N.boxGenerators σ) (q : N.boxGenerators σ') :
    typeABoxTypeDMapOfHom hB N σ bM σ' bM' f p q = (Algebra.TensorProduct.basis B bM').repr
      (N.typeABoxMapOfHom (f.lTensor hB)
        (Pi.single p.val.2 (ιB (N.idem p.val.2).2 ⊗ₜ[R] bM p.val.1)) q.val.2) q.val.1 :=
  boxRowMatrix_apply N N σ bM σ' bM' _ p q

/-- The entry of `M ⊠ H` at `(e_x ⊗ y, e'_{x'} ⊗ y')` is the coefficient of `e'_{x'}` in the entry
at `y'` of `T_{B ⊗ H} (ι_t ⊗ e_x)`. -/
theorem typeABoxTypeDHomotopy_apply {f g : UngradedAInfinityRightModuleHom Mm Mm'}
    (H : Homotopy f g) (p : N.boxGenerators σ) (q : N.boxGenerators σ') :
    typeABoxTypeDHomotopy hB N σ bM σ' bM' H p q = (Algebra.TensorProduct.basis B bM').repr
      (N.typeABoxHomotopy (H.lTensor hB)
        (Pi.single p.val.2 (ιB (N.idem p.val.2).2 ⊗ₜ[R] bM p.val.1)) q.val.2) q.val.1 :=
  boxRowMatrix_apply N N σ bM σ' bM' _ p q

variable [DecidableEq S] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']

variable {N σ bM σ' bM'} (hN : N.IsBounded) (hMm : Mm.IsStrictlyUnital ιA)
  (hMm' : Mm'.IsStrictlyUnital ιA) {hbd : N.LTensorFinite hB Mm} {hbd' : N.LTensorFinite hB Mm'}
  (hιA : ∀ s, dA (ιA s) = 0) (hidemB : ∀ t, IsIdempotentElem (ιB t)) (hιB : ∀ t, dB (ιB t) = 0)
  (hbM : ∀ x s, Mm.act 1 (fun _ => ιA s) (bM x) = if σ x = s then bM x else 0)
  (hbM' : ∀ x s, Mm'.act 1 (fun _ => ιA s) (bM' x) = if σ' x = s then bM' x else 0)

omit [DecidableEq S] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] in
include hMm hMm' hιA hιB in
/-- The map induced by a strictly unital morphism preserves the box tensor products over the
idempotents. -/
private theorem typeABoxMapOfHom_lTensor_mem {f : UngradedAInfinityRightModuleHom Mm Mm'}
    (hf : f.IsStrictlyUnital ιA) {ψ : Y → B ⊗[R] M} (hψ : ψ ∈ N.typeABoxTensor (Mm.lTensor hB)) :
    N.typeABoxMapOfHom (f.lTensor hB) ψ ∈ N.typeABoxTensor (Mm'.lTensor hB) :=
  typeABoxMapOfHom_mem_typeABoxTensor
    (UngradedAInfinityRightModule.IsStrictlyUnital.lTensor Mm hB hMm)
    (UngradedAInfinityRightModule.IsStrictlyUnital.lTensor Mm' hB hMm')
    (fun st => ungradedTensorDifferential_tmul_eq_zero (hιA st.1) (hιB st.2))
    (UngradedAInfinityRightModuleHom.IsStrictlyUnital.lTensor hB hf) hψ

omit [DecidableEq S] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] in
include hMm hMm' hιA hιB in
/-- The homotopy induced by a strictly unital homotopy between strictly unital morphisms
preserves the box tensor products over the idempotents. -/
private theorem typeABoxHomotopy_lTensor_mem {f g : UngradedAInfinityRightModuleHom Mm Mm'}
    (hf : f.IsStrictlyUnital ιA) (hg : g.IsStrictlyUnital ιA) {H : Homotopy f g}
    (hH : H.IsStrictlyUnital ιA) {ψ : Y → B ⊗[R] M} (hψ : ψ ∈ N.typeABoxTensor (Mm.lTensor hB)) :
    N.typeABoxHomotopy (H.lTensor hB) ψ ∈ N.typeABoxTensor (Mm'.lTensor hB) :=
  typeABoxHomotopy_mem_typeABoxTensor
    (UngradedAInfinityRightModule.IsStrictlyUnital.lTensor Mm hB hMm)
    (UngradedAInfinityRightModule.IsStrictlyUnital.lTensor Mm' hB hMm')
    (fun st => ungradedTensorDifferential_tmul_eq_zero (hιA st.1) (hιB st.2))
    (UngradedAInfinityRightModuleHom.IsStrictlyUnital.lTensor hB hf)
    (UngradedAInfinityRightModuleHom.IsStrictlyUnital.lTensor hB hg)
    (UngradedAInfinityRightModuleHom.Homotopy.IsStrictlyUnital.lTensor hB hH) hψ

include hN in
/-- **`M ⊠ f` is a morphism** from `M ⊠ N` to `M' ⊠ N`, for a bounded type `DD` structure and a
strictly unital morphism `f`. -/
theorem typeABoxTypeDMapOfHom_mem_morphisms {f : UngradedAInfinityRightModuleHom Mm Mm'}
    (hf : f.IsStrictlyUnital ιA) :
    typeABoxTypeDMapOfHom hB N σ bM σ' bM' f ∈
      morphisms (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM)
        (N.typeABoxTypeD hB hMm' hbd' hιA hidemB hιB hbM') :=
  boxRowMatrix_mem_morphisms hB hidemB hbM hbM'
    (typeABoxMapOfHom_lTensor_smul_of_isBounded hB N hN f)
    (fun _ hψ => typeABoxMapOfHom_lTensor_mem hB hMm hMm' hιA hιB hf hψ) hMm hMm' hιA hιB

omit [DecidableEq X] [DecidableEq X'] in
include hN hMm hMm' hιA hιB hbM hbM' in
/-- **The action of `M ⊠ f` on induced modules is `T_{B ⊗ f}`**: for a function `φ` on the
generators of `M ⊠ N` fixed by their `B`-idempotents, the row vector of `φ ⬝ (M ⊠ f)` is
`T_{B ⊗ f}` of the row vector of `φ`. -/
theorem toBoxRow_continuationMap_typeABoxTypeDMapOfHom {f : UngradedAInfinityRightModuleHom Mm Mm'}
    (hf : f.IsStrictlyUnital ιA) {φ : N.boxGenerators σ → B}
    (hφ : ∀ p, φ p * ιB (N.idem p.val.2).2 = φ p) :
    N.toBoxRow σ' bM' (continuationMap R B (typeABoxTypeDMapOfHom hB N σ bM σ' bM' f) φ) =
      N.typeABoxMapOfHom (f.lTensor hB) (N.toBoxRow σ bM φ) :=
  toBoxRow_continuationMap_boxRowMatrix hB hbM hbM'
    (typeABoxMapOfHom_lTensor_smul_of_isBounded hB N hN f)
    (fun _ hψ => typeABoxMapOfHom_lTensor_mem hB hMm hMm' hιA hιB hf hψ) hφ

include hN in
/-- **`M ⊠ f` is a homomorphism**, `∂(M ⊠ f) = 0`, for a bounded type `DD` structure and a
strictly unital morphism `f`: the map `T_{B ⊗ f}` commutes with the box tensor differentials. -/
theorem morphismDifferential_typeABoxTypeDMapOfHom_eq_zero
    {f : UngradedAInfinityRightModuleHom Mm Mm'} (hf : f.IsStrictlyUnital ιA) :
    morphismDifferential (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM)
        (N.typeABoxTypeD hB hMm' hbd' hιA hidemB hιB hbM')
        (typeABoxTypeDMapOfHom hB N σ bM σ' bM' f) = 0 := by
  rw [typeABoxTypeDMapOfHom, morphismDifferential_boxRowMatrix hB hidemB hbM hbM'
    (typeABoxMapOfHom_lTensor_smul_of_isBounded hB N hN f)
    (fun _ hψ => typeABoxMapOfHom_lTensor_mem hB hMm hMm' hιA hιB hf hψ) hMm hMm' hιA hιB]
  -- `∂' ∘ T_{B ⊗ f} = T_{B ⊗ f} ∘ ∂`, so their sum vanishes in characteristic two.
  convert boxRowMatrix_zero N N σ bM σ' bM'
  refine LinearMap.ext fun φ => ?_
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    N.typeABoxDifferential_typeABoxMapOfHom_of_isBounded _ hN, add_self_eq_zero_of_charTwo R,
    LinearMap.zero_apply]

omit [DecidableEq S] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] in
include hN in
/-- **Additivity of `M ⊠ f` in `f`**, for a bounded type `DD` structure. -/
theorem typeABoxTypeDMapOfHom_add (f g : UngradedAInfinityRightModuleHom Mm Mm') :
    typeABoxTypeDMapOfHom hB N σ bM σ' bM' (f + g) =
      typeABoxTypeDMapOfHom hB N σ bM σ' bM' f + typeABoxTypeDMapOfHom hB N σ bM σ' bM' g := by
  rw [typeABoxTypeDMapOfHom, lTensor_add, N.typeABoxMapOfHom_add_of_isBounded hN, boxRowMatrix_add,
    typeABoxTypeDMapOfHom, typeABoxTypeDMapOfHom]

omit [Fintype X'] [DecidableEq X'] in
include hN in
/-- **`M ⊠ id = id`**: the identity morphism of `M` induces the identity morphism of `M ⊠ N`, for
a bounded type `DD` structure. -/
theorem typeABoxTypeDMapOfHom_id :
    typeABoxTypeDMapOfHom hB N σ bM σ bM (UngradedAInfinityRightModuleHom.id Mm) =
      (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM).idMorphism :=
  boxRowMatrix_eq_idMorphism hB hidemB hbM hMm hιA hιB fun ψ _ => by
    rw [lTensor_id, N.typeABoxMapOfHom_id_of_isBounded hN, LinearMap.id_apply]

omit [Fintype X] [DecidableEq X] [DecidableEq X'] in
include hN hMm hMm' hιA hidemB hιB hbM hbM' in
/-- **`M ⊠ −` preserves composites**: `(M ⊠ f) * (M' ⊠ g) = M ⊠ (g ∘ f)` for morphisms
`f : M → M'` and `g : M' → M''`, `f` strictly unital, and a bounded type `DD` structure. -/
theorem typeABoxTypeDMapOfHom_mul_typeABoxTypeDMapOfHom {σ'' : X'' → S}
    {bM'' : Module.Basis X'' R M''} {f : UngradedAInfinityRightModuleHom Mm Mm'}
    (hf : f.IsStrictlyUnital ιA) (g : UngradedAInfinityRightModuleHom Mm' Mm'') :
    typeABoxTypeDMapOfHom hB N σ bM σ' bM' f * typeABoxTypeDMapOfHom hB N σ' bM' σ'' bM'' g =
      typeABoxTypeDMapOfHom hB N σ bM σ'' bM'' (g.comp f) := by
  rw [typeABoxTypeDMapOfHom, typeABoxTypeDMapOfHom, boxRowMatrix_mul_boxRowMatrix hB hbM'
    (fun p => typeABoxMapOfHom_lTensor_mem hB hMm hMm' hιA hιB hf
      (single_mem_typeABoxTensor hB hidemB hbM p))
    (typeABoxMapOfHom_lTensor_smul_of_isBounded hB N hN g), typeABoxTypeDMapOfHom, lTensor_comp,
    N.typeABoxMapOfHom_comp_of_isBounded _ _ hN]

include hN in
/-- **`M ⊠ H` is a morphism** from `M ⊠ N` to `M' ⊠ N`, for a bounded type `DD` structure and a
strictly unital homotopy `H` between strictly unital morphisms. -/
theorem typeABoxTypeDHomotopy_mem_morphisms {f g : UngradedAInfinityRightModuleHom Mm Mm'}
    (hf : f.IsStrictlyUnital ιA) (hg : g.IsStrictlyUnital ιA) {H : Homotopy f g}
    (hH : H.IsStrictlyUnital ιA) :
    typeABoxTypeDHomotopy hB N σ bM σ' bM' H ∈
      morphisms (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM)
        (N.typeABoxTypeD hB hMm' hbd' hιA hidemB hιB hbM') :=
  boxRowMatrix_mem_morphisms hB hidemB hbM hbM'
    (typeABoxHomotopy_lTensor_smul_of_isBounded hB N hN H)
    (fun _ hψ => typeABoxHomotopy_lTensor_mem hB hMm hMm' hιA hιB hf hg hH hψ) hMm hMm' hιA hιB

include hN in
/-- **Homotopic morphisms of type `A` modules induce homotopic homomorphisms** of type `D`
structures over `B`: for a strictly unital homotopy `H` between strictly unital morphisms `f` and
`g` and a bounded type `DD` structure, `∂(M ⊠ H) = M ⊠ f + M ⊠ g`. -/
theorem morphismDifferential_typeABoxTypeDHomotopy {f g : UngradedAInfinityRightModuleHom Mm Mm'}
    (hf : f.IsStrictlyUnital ιA) (hg : g.IsStrictlyUnital ιA) {H : Homotopy f g}
    (hH : H.IsStrictlyUnital ιA) :
    morphismDifferential (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM)
        (N.typeABoxTypeD hB hMm' hbd' hιA hidemB hιB hbM')
        (typeABoxTypeDHomotopy hB N σ bM σ' bM' H) =
      typeABoxTypeDMapOfHom hB N σ bM σ' bM' f + typeABoxTypeDMapOfHom hB N σ bM σ' bM' g := by
  rw [typeABoxTypeDHomotopy, morphismDifferential_boxRowMatrix hB hidemB hbM hbM'
    (typeABoxHomotopy_lTensor_smul_of_isBounded hB N hN H)
    (fun _ hψ => typeABoxHomotopy_lTensor_mem hB hMm hMm' hιA hιB hf hg hH hψ) hMm hMm' hιA hιB,
    typeABoxTypeDMapOfHom, typeABoxTypeDMapOfHom, ← boxRowMatrix_add]
  congr 1
  exact LinearMap.ext fun φ =>
    (N.typeABoxMapOfHom_add_typeABoxMapOfHom_of_isBounded hN (H.lTensor hB) φ).symm

omit [DecidableEq X'] in
include hN hMm' hbM' in
/-- **Homotopy invariance of `M ⊠ N` in the type `A` module**, for a bounded type `DD` structure.
Let `f : M → M'` and `g : M' → M` be strictly unital morphisms of `A∞` modules and `H` a strictly
unital homotopy between `g ∘ f` and the identity of `M`. Then the induced homomorphisms `M ⊠ f`
and `M' ⊠ g` of type `D` structures over `B` satisfy `∂(M ⊠ H) = (M ⊠ f) * (M' ⊠ g) + id`, and
`M ⊠ H` is a morphism (`TauCeti.TypeDStructure.typeABoxTypeDHomotopy_mem_morphisms`). With the
same statement for `f ∘ g`, a homotopy equivalence of type `A` modules induces a homotopy
equivalence `M ⊠ N ≃ M' ⊠ N` of type `D` structures over `B`. -/
theorem morphismDifferential_typeABoxTypeDHomotopy_eq_mul_add_idMorphism
    {f : UngradedAInfinityRightModuleHom Mm Mm'} {g : UngradedAInfinityRightModuleHom Mm' Mm}
    (hf : f.IsStrictlyUnital ιA) (hg : g.IsStrictlyUnital ιA)
    {H : Homotopy (g.comp f) (UngradedAInfinityRightModuleHom.id Mm)} (hH : H.IsStrictlyUnital ιA) :
    morphismDifferential (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM)
        (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM) (typeABoxTypeDHomotopy hB N σ bM σ bM H) =
      typeABoxTypeDMapOfHom hB N σ bM σ' bM' f * typeABoxTypeDMapOfHom hB N σ' bM' σ bM g +
        (N.typeABoxTypeD hB hMm hbd hιA hidemB hιB hbM).idMorphism := by
  rw [morphismDifferential_typeABoxTypeDHomotopy hB hN hMm hMm hιA hidemB hιB hbM hbM
      (UngradedAInfinityRightModuleHom.IsStrictlyUnital.comp hg hf) isStrictlyUnital_id hH,
    typeABoxTypeDMapOfHom_mul_typeABoxTypeDMapOfHom hB hN hMm hMm' hιA hidemB hιB hbM hbM' hf g,
    typeABoxTypeDMapOfHom_id hB hN hMm hιA hidemB hιB hbM]

end Matrix

end TypeDStructure

end TauCeti

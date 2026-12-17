/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.LTensor
public import TauCeti.LowDimTopology.Bordered.TypeA.Invariance
public import TauCeti.LowDimTopology.Bordered.TypeA.TypeDD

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
homotopic to the identity of `M`.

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

## Main results

* `TauCeti.TypeDStructure.typeABoxMapOfHom_lTensor_smul_of_act_eq_zero` and
  `TauCeti.TypeDStructure.typeABoxHomotopy_lTensor_smul_of_act_eq_zero`: the maps and homotopies
  induced on `B ⊗ (M ⊠ N)` are `B`-linear, here for bounded modules, morphisms and homotopies.
* `TauCeti.TypeDStructure.typeABoxMapOfHom_lTensor_typeABoxMapOfHom_lTensor_add_of_act_eq_zero`:
  `T_{B ⊗ g} ∘ T_{B ⊗ f}` is homotopic to the identity of `B ⊗ (M ⊠ N)` when `g ∘ f` is homotopic
  to the identity of `M`.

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
    cone_act_eq_zero _ (hM₁ n hn) (Mm'.lTensor_act_eq_zero_of_le hB hM' n hn) <| by
      rw [add_map, lTensor_map_eq_zero hB (hf n (by omega)),
        lTensor_map_eq_zero hB (hg n (by omega)), add_zero]
  have hΦ (n : ℕ) (hn : K + 1 ≤ n) : (H.lTensor hB).toConeHom.map n = 0 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hn)
    ext a m <;> simp [hH (n + 1) (by omega)]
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

end TypeDStructure

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Decomposition
public import TauCeti.Algebra.DirectSum.Component

import TauCeti.Algebra.DirectSum.Internal

/-!
# Tensor products of internal decompositions

An ambient scalar-extension equivalence restricts to a linear equivalence on each internal
summand whose scalar extension maps onto a specified target submodule.

If `M` and `N` are internal direct sums of families of submodules `A i` and `B j`, then
`M ⊗ N` is the internal direct sum of the images `A i ⊗ B j`. Mathlib supplies the external
tensor-product/direct-sum equivalence and the decomposition obtained from one decomposed factor;
this file records the symmetric two-factor consequence for internal decompositions.

## Main results

* `TauCeti.DirectSum.map_homogeneousProj_comp_mapIncl` and `TauCeti.DirectSum.mapIncl_injective`:
  for decompositions of both factors, the tensor product of the homogeneous projections is a left
  inverse of the inclusion of `𝒜 i ⊗ ℬ k`, which is therefore injective.
* `TauCeti.DirectSum.exists_eq_sum_lTensor_homogeneousComponent` and
  `TauCeti.DirectSum.eq_sum_lTensor_homogeneousComponent`: for a decomposition of the second factor
  indexed by `ℕ`, a tensor is the sum of its components of bounded degree in the second factor.
* `DirectSum.IsInternal.tensorProduct`: the images of the tensor products of the summands form an
  internal decomposition of the ambient tensor product.
* `TensorProduct.iSup_map₂_mk_eq_top`: the images of the `U i ⊗ V j` span `M ⊗ N` when the `U i`
  span `M` and the `V j` span `N`.
* `iSupIndep.eq_iSup_map₂_tensorProductMk`: if moreover an independent family `W` of submodules of
  `M ⊗ N` has `U a ⊗ V b` mapping into `W (a + b)`, then `W c` is the sum of the images of the
  `U a ⊗ V (c - a)`.
-/

public section

open TensorProduct

namespace TauCeti.DirectSum

variable {ι κ R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [DecidableEq ι] [DecidableEq κ]
  (𝒜 : ι → Submodule R M) [DirectSum.Decomposition 𝒜]
  (ℬ : κ → Submodule R N) [DirectSum.Decomposition ℬ]

/-- For decompositions of both factors, tensoring the homogeneous projections onto `𝒜 i` and
`ℬ k` gives a left inverse of the inclusion `𝒜 i ⊗[R] ℬ k → M ⊗[R] N`. -/
@[simp]
theorem map_homogeneousProj_comp_mapIncl (i : ι) (k : κ) :
    TensorProduct.map (homogeneousProj 𝒜 i) (homogeneousProj ℬ k) ∘ₗ
      TensorProduct.mapIncl (𝒜 i) (ℬ k) = LinearMap.id := by
  rw [TensorProduct.mapIncl, ← TensorProduct.map_comp, homogeneousProj_comp_subtype,
    homogeneousProj_comp_subtype, TensorProduct.map_id]

/-- For decompositions of both factors, the inclusion `𝒜 i ⊗[R] ℬ k → M ⊗[R] N` is injective. -/
theorem mapIncl_injective (i : ι) (k : κ) :
    Function.Injective (TensorProduct.mapIncl (𝒜 i) (ℬ k)) :=
  Function.LeftInverse.injective (g := TensorProduct.map (homogeneousProj 𝒜 i)
    (homogeneousProj ℬ k)) (LinearMap.congr_fun (map_homogeneousProj_comp_mapIncl 𝒜 ℬ i k))

section Nat

variable (𝒞 : ℕ → Submodule R N) [DirectSum.Decomposition 𝒞]

/-- For a decomposition of `N` indexed by `ℕ`, the components of a tensor in `M ⊗[R] N` of large
degree in the second factor vanish, and the components of smaller degree sum to the tensor. -/
theorem exists_eq_sum_lTensor_homogeneousComponent (t : M ⊗[R] N) :
    ∃ m, ∀ n ≥ m, (homogeneousComponent 𝒞 n).lTensor M t = 0 ∧
      t = ∑ i ∈ Finset.range n, (homogeneousComponent 𝒞 i).lTensor M t := by
  classical
  induction t using TensorProduct.inductionOn with
  | add s t hs ht =>
    obtain ⟨m₁, h₁⟩ := hs
    obtain ⟨m₂, h₂⟩ := ht
    refine ⟨max m₁ m₂, fun n hn ↦ ?_⟩
    obtain ⟨a₁, b₁⟩ := h₁ n (le_trans (le_max_left _ _) hn)
    obtain ⟨a₂, b₂⟩ := h₂ n (le_trans (le_max_right _ _) hn)
    simp only [map_add, Finset.sum_add_distrib]
    exact ⟨by rw [a₁, a₂, add_zero], by rw [← b₁, ← b₂]⟩
  | tmul x y =>
    obtain ⟨m, hm⟩ := (DirectSum.decompose 𝒞 y).support.exists_nat_subset_range
    refine ⟨m, fun n hn ↦ ?_⟩
    have hsub := hm.trans (Finset.range_mono hn)
    simp only [LinearMap.lTensor_tmul, homogeneousComponent_apply]
    constructor
    · have h0 : DirectSum.decompose 𝒞 y n = 0 :=
        DFinsupp.notMem_support_iff.1 fun h ↦ Finset.notMem_range_self (hsub h)
      rw [h0, ZeroMemClass.coe_zero, tmul_zero]
    · rw [← tmul_sum, DirectSum.sum_decompose_of_support_subset 𝒞 y hsub]

/-- For a decomposition of `N` indexed by `ℕ`, if the components of a tensor in `M ⊗[R] N` of degree
at least `m` in the second factor vanish, then the components of smaller degree sum to the
tensor. -/
theorem eq_sum_lTensor_homogeneousComponent {m : ℕ} {t : M ⊗[R] N}
    (h : ∀ n ≥ m, (homogeneousComponent 𝒞 n).lTensor M t = 0) :
    t = ∑ i ∈ Finset.range m, (homogeneousComponent 𝒞 i).lTensor M t := by
  obtain ⟨m', h'⟩ := exists_eq_sum_lTensor_homogeneousComponent 𝒞 t
  rw [Finset.sum_subset (Finset.range_mono (le_max_left m m'))
    fun i _ hi ↦ h i (by simpa using hi)]
  exact (h' _ (le_max_right m m')).2

end Nat

end TauCeti.DirectSum

namespace DirectSum.IsInternal

section BaseChange

variable {ι R S M N : Type*} [DecidableEq ι] [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N] {A : ι → Submodule R M}
  {i : ι} {q : Submodule S N}

/-- An ambient scalar-extension equivalence restricts to the scalar extension of an internal
summand when its image is the specified target submodule. -/
noncomputable def summandBaseChangeEquiv (hA : IsInternal A) (e : S ⊗[R] M ≃ₗ[S] N)
    (h : ((A i).baseChange S).map e.toLinearMap = q) : S ⊗[R] A i ≃ₗ[S] q :=
  (LinearEquiv.ofBijective ((A i).toBaseChange S) (toBaseChange_bijective A hA i)).trans
    (e.ofSubmodules _ _ h)

/-- On pure tensors the summand comparison is the ambient scalar-extension equivalence. -/
@[simp]
theorem coe_summandBaseChangeEquiv_tmul (hA : IsInternal A) (e : S ⊗[R] M ≃ₗ[S] N)
    (h : ((A i).baseChange S).map e.toLinearMap = q) (s : S) (x : A i) :
    (hA.summandBaseChangeEquiv e h (s ⊗ₜ[R] x) : N) = e (s ⊗ₜ[R] (x : M)) := by
  simp only [summandBaseChangeEquiv, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply,
    LinearEquiv.ofSubmodules_apply, Submodule.coe_toBaseChange_tmul]

end BaseChange

universe u v w x y

variable {K : Type u} [CommSemiring K]
variable {M : Type v} {N : Type w} [AddCommMonoid M] [Module K M]
  [AddCommMonoid N] [Module K N]
variable {ι : Type x} {κ : Type y} [DecidableEq ι] [DecidableEq κ]
variable (A : ι → Submodule K M) (B : κ → Submodule K N)

/-- **Tensor products of internal decompositions are internal.** If `A` and `B` internally
decompose `M` and `N`, the images of `A i ⊗ B j` under the canonical map internally decompose
`M ⊗ N`.

The summand is written with `Submodule.map₂` because this is the canonical submodule of the
ambient tensor product spanned by pure tensors from the two factors. -/
theorem tensorProduct (hA : DirectSum.IsInternal A) (hB : DirectSum.IsInternal B) :
    DirectSum.IsInternal fun p : ι × κ ↦
      Submodule.map₂ (TensorProduct.mk K M N) (A p.1) (B p.2) := by
  let _ := hA.chooseDecomposition
  let _ := hB.chooseDecomposition
  -- The summand inclusions are split by the decompositions, so their tensor product is injective.
  have hinj (i : ι) (j : κ) : Function.Injective (mapIncl (A i) (B j)) :=
    TauCeti.DirectSum.mapIncl_injective A B i j
  let C := fun p : ι × κ ↦ Submodule.map₂ (TensorProduct.mk K M N) (A p.1) (B p.2)
  let e (p : ι × κ) : A p.1 ⊗[K] B p.2 ≃ₗ[K] C p :=
    (LinearEquiv.ofInjective _ (hinj p.1 p.2)).trans
      (LinearEquiv.ofEq _ _ (range_mapIncl (A p.1) (B p.2)))
  let E : M ⊗[K] N ≃ₗ[K] ⨁ p, C p :=
    TensorProduct.congr (decomposeLinearEquiv A) (decomposeLinearEquiv B) ≪≫ₗ
      TensorProduct.directSum K K (fun i ↦ A i) (fun j ↦ B j) ≪≫ₗ congrLinearEquiv e
  -- Recomposition is inverse to `E`: check it on the image of each summand `A i ⊗ B j`.
  have hcoe : coeLinearMap C = E.symm.toLinearMap := by
    refine linearMap_ext K fun p ↦ LinearMap.ext fun z ↦ ?_
    obtain ⟨x, rfl⟩ := (e p).surjective z
    rw [LinearMap.comp_apply, coeLinearMap_lof, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.eq_symm_apply]
    obtain ⟨i, j⟩ := p
    induction x using TensorProduct.inductionOn with
    | tmul a b => simp [E, e, coe_congrLinearEquiv]
    | add x y hx hy => simp_all
  let _ : Decomposition C := .ofLinearMap C E.toLinearMap
    (by rw [hcoe, LinearEquiv.symm_comp]) (by rw [hcoe, LinearEquiv.comp_symm])
  exact Decomposition.isInternal C

end DirectSum.IsInternal

section Span

variable {R M N ι κ : Type*}

/-- If families `U` and `V` of submodules span `M` and `N`, then the images of the `U i ⊗ V j`
span `M ⊗ N`. -/
theorem TensorProduct.iSup_map₂_mk_eq_top [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {U : ι → Submodule R M} {V : κ → Submodule R N}
    (hU : ⨆ i, U i = ⊤) (hV : ⨆ j, V j = ⊤) :
    ⨆ p : ι × κ, Submodule.map₂ (TensorProduct.mk R M N) (U p.1) (V p.2) = ⊤ := by
  rw [← TensorProduct.map₂_mk_top_top_eq_top, ← hU, ← hV, Submodule.map₂_iSup_left, iSup_prod]
  simp only [Submodule.map₂_iSup_right]

/-- **The pieces of a tensor product of graded modules.** Let `U` and `V` be families of
submodules spanning `M` and `N`, indexed by an additive group, and let `W` be an independent family
of submodules of `M ⊗ N` with `U a ⊗ V b` mapping into `W (a + b)`. Then `W c` is the sum of the
images of the `U a ⊗ V (c - a)`. -/
theorem iSupIndep.eq_iSup_map₂_tensorProductMk [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup ι] {U : ι → Submodule R M} {V : ι → Submodule R N}
    {W : ι → Submodule R (M ⊗[R] N)} (hW : iSupIndep W) (hU : ⨆ a, U a = ⊤)
    (hV : ⨆ b, V b = ⊤)
    (hle : ∀ a b, Submodule.map₂ (TensorProduct.mk R M N) (U a) (V b) ≤ W (a + b)) (c : ι) :
    W c = ⨆ a, Submodule.map₂ (TensorProduct.mk R M N) (U a) (V (c - a)) := by
  have h : (fun c ↦ ⨆ a, Submodule.map₂ (TensorProduct.mk R M N) (U a) (V (c - a))) ≤ W :=
    fun c ↦ iSup_le fun a ↦ (hle a (c - a)).trans_eq (by rw [add_sub_cancel])
  refine (congrFun ((hW.le_iff_eq_of_iSup_eq_top ?_).1 h) c).symm
  rw [eq_top_iff, ← TensorProduct.iSup_map₂_mk_eq_top hU hV]
  exact iSup_le fun p ↦ le_iSup_of_le (p.1 + p.2) (le_iSup_of_le p.1 (by rw [add_sub_cancel_left]))

end Span

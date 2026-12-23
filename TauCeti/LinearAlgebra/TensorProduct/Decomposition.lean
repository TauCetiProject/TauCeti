/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Decomposition
public import TauCeti.Algebra.DirectSum.Component

/-!
# Tensor products of internal decompositions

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
  have hadd {s t : M ⊗[R] N}
      (hs : ∃ m, ∀ n ≥ m, (homogeneousComponent 𝒞 n).lTensor M s = 0 ∧
        s = ∑ i ∈ Finset.range n, (homogeneousComponent 𝒞 i).lTensor M s)
      (ht : ∃ m, ∀ n ≥ m, (homogeneousComponent 𝒞 n).lTensor M t = 0 ∧
        t = ∑ i ∈ Finset.range n, (homogeneousComponent 𝒞 i).lTensor M t) :
      ∃ m, ∀ n ≥ m, (homogeneousComponent 𝒞 n).lTensor M (s + t) = 0 ∧
        s + t = ∑ i ∈ Finset.range n, (homogeneousComponent 𝒞 i).lTensor M (s + t) := by
    obtain ⟨m₁, h₁⟩ := hs
    obtain ⟨m₂, h₂⟩ := ht
    refine ⟨max m₁ m₂, fun n hn ↦ ?_⟩
    obtain ⟨a₁, b₁⟩ := h₁ n (le_trans (le_max_left _ _) hn)
    obtain ⟨a₂, b₂⟩ := h₂ n (le_trans (le_max_right _ _) hn)
    simp only [map_add, Finset.sum_add_distrib]
    exact ⟨by rw [a₁, a₂, add_zero], by rw [← b₁, ← b₂]⟩
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => exact hadd hs ht
  | tmul x y =>
    induction y using DirectSum.Decomposition.inductionOn 𝒞 with
    | zero => exact ⟨0, by simp⟩
    | add y z hy hz => simpa only [tmul_add] using hadd hy hz
    | @homogeneous j y =>
      refine ⟨j + 1, fun n hn ↦ ?_⟩
      have hy (i : ℕ) : homogeneousComponent 𝒞 i (y : N) = if j = i then (y : N) else 0 := by
        rw [homogeneousComponent_apply, ← homogeneousProj_apply,
          coe_homogeneousProj_apply_of_mem _ y.property]
      simp only [LinearMap.lTensor_tmul, hy]
      refine ⟨by rw [ite_eq_right (by omega), tmul_zero], ?_⟩
      rw [Finset.sum_eq_single_of_mem j (by simp; omega)
        (fun i _ hi ↦ by rw [ite_eq_right (Ne.symm hi), tmul_zero])]
      simp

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

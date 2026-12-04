/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.Flat.Basic

import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Vanishing
import Mathlib.RingTheory.Flat.EquationalCriterion
import TauCeti.LinearAlgebra.PiTensorProduct.Fin
import TauCeti.LinearAlgebra.PiTensorProduct.Map

/-!
# Factorization of tensor-power kernels into flat modules

Mathlib's equational criterion for flatness
(`Module.Flat.exists_factorization_of_finitePresentation` and
`Module.Flat.exists_factorization_of_apply_eq_zero_of_free`) factors a linear map from a
finitely presented module into a flat module through a finite free module while preserving the
vanishing of a single element. This file records the tensor-power counterpart: if `M` is flat,
`N` is finitely presented, and the `n`-th tensor-power map induced by `f : N →ₗ[R] M` kills a
tensor `t : ⨂[R]^n N`, then `f` factors through a finite free module `Fin l → R` whose `n`-th
tensor-power map already kills `t`.

## Main results

* `Module.Flat.exists_factorization_of_tensorPower_map_eq_zero`: a linear map from a finitely
  presented module into a flat module whose `n`-th tensor-power map kills a tensor factors through
  a finite free module whose `n`-th tensor-power map already kills that tensor.
-/

public section

open scoped BigOperators TensorProduct

namespace Module.Flat

variable {R : Type*} [CommRing R]

private theorem tensorMap_sum_tmul_single {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {k l : ℕ} (φ : A →ₗ[R] B) (a : Fin k → Fin l → R)
    (s : Fin k → A) :
    TensorProduct.map φ (Fintype.linearCombination R a)
        (∑ i : Fin k, s i ⊗ₜ[R] Pi.single i (1 : R)) =
      ∑ j : Fin l, φ (∑ i : Fin k, a i j • s i) ⊗ₜ[R] Pi.single j (1 : R) := by
  have hterm (i : Fin k) :
      φ (s i) ⊗ₜ[R] a i = ∑ j : Fin l, (a i j • φ (s i)) ⊗ₜ[R] Pi.single j (1 : R) := by
    calc φ (s i) ⊗ₜ[R] a i
        = φ (s i) ⊗ₜ[R] (∑ j : Fin l, a i j • Pi.single j (1 : R)) := by rw [← pi_eq_sum_univ']
      _ = ∑ j : Fin l, (a i j • φ (s i)) ⊗ₜ[R] Pi.single j (1 : R) := by
          simp only [TensorProduct.tmul_sum, TensorProduct.smul_tmul]
  simp only [map_sum, TensorProduct.map_tmul, Fintype.linearCombination_apply_single,
    one_smul, hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_smul, TensorProduct.sum_tmul]

section Module

variable {M : Type*} [AddCommGroup M] [Module R M]

private abbrev FactorsKernel {k n : ℕ}
    (f : (Fin k → R) →ₗ[R] M) (t : ⨂[R]^n (Fin k → R)) : Prop :=
  ∃ (l : ℕ) (g : (Fin k → R) →ₗ[R] (Fin l → R)) (f' : (Fin l → R) →ₗ[R] M),
    f' ∘ₗ g = f ∧ PiTensorProduct.map (fun _ ↦ g) t = 0

private theorem exists_factorization_family {n : ℕ}
    (hstep : ∀ {k : ℕ} (f : (Fin k → R) →ₗ[R] M) (t : ⨂[R]^n (Fin k → R)),
      PiTensorProduct.map (fun _ ↦ f) t = 0 → FactorsKernel f t)
    {k l : ℕ} (f : (Fin k → R) →ₗ[R] M) (t : Fin l → ⨂[R]^n (Fin k → R))
    (ht : ∀ j, PiTensorProduct.map (fun _ ↦ f) (t j) = 0) :
    ∃ (m : ℕ) (g : (Fin k → R) →ₗ[R] (Fin m → R)) (f' : (Fin m → R) →ₗ[R] M),
      f' ∘ₗ g = f ∧ ∀ j, PiTensorProduct.map (fun _ ↦ g) (t j) = 0 := by
  induction l generalizing k with
  | zero => exact ⟨k, LinearMap.id, f, LinearMap.comp_id _, fun j ↦ Fin.elim0 j⟩
  | succ l ih =>
    obtain ⟨m₁, g₁, f₁, hf₁, ht₁⟩ := ih f (fun j ↦ t j.castSucc) (fun j ↦ ht j.castSucc)
    have hlast : PiTensorProduct.map (fun _ : Fin n ↦ f₁)
        (PiTensorProduct.map (fun _ : Fin n ↦ g₁) (t (Fin.last l))) = 0 := by
      have hcomp := LinearMap.congr_fun
        (PiTensorProduct.map_comp (fun _ : Fin n ↦ f₁) (fun _ : Fin n ↦ g₁)) (t (Fin.last l))
      simp only [LinearMap.comp_apply, hf₁] at hcomp
      rw [← hcomp, ht (Fin.last l)]
    obtain ⟨m₂, g₂, f₂, hf₂, ht₂⟩ := hstep f₁ _ hlast
    refine ⟨m₂, g₂ ∘ₗ g₁, f₂, by rw [← LinearMap.comp_assoc, hf₂, hf₁], Fin.lastCases ?_ fun j ↦ ?_⟩
    · rw [PiTensorProduct.map_comp, LinearMap.comp_apply, ht₂]
    · rw [PiTensorProduct.map_comp, LinearMap.comp_apply, ht₁ j, map_zero]

private theorem exists_factorization_fin_succ [Flat R M] {n : ℕ}
    (ih : ∀ {k : ℕ} (f : (Fin k → R) →ₗ[R] M) (t : ⨂[R]^n (Fin k → R)),
      PiTensorProduct.map (fun _ ↦ f) t = 0 → FactorsKernel f t)
    {k : ℕ} (f : (Fin k → R) →ₗ[R] M) (t : ⨂[R]^(n + 1) (Fin k → R))
    (ht : PiTensorProduct.map (fun _ ↦ f) t = 0) :
    FactorsKernel f t := by
  -- Decompose `t` along the last factor via `finSnocEquiv` and `piScalarRight`.
  let eF := PiTensorProduct.finSnocEquiv R (fun _ : Fin (n + 1) ↦ Fin k → R)
  let eM := PiTensorProduct.finSnocEquiv R (fun _ : Fin (n + 1) ↦ M)
  let s : Fin k → ⨂[R]^n (Fin k → R) := TensorProduct.piScalarRight R R _ (Fin k) (eF.symm t)
  have ht_eq : t = eF (∑ i : Fin k, s i ⊗ₜ[R] Pi.single i (1 : R)) := by
    apply eF.symm.injective
    apply (TensorProduct.piScalarRight R R _ (Fin k)).injective
    ext i
    simp [s, Pi.single_apply]
  -- Apply the equational criterion for vanishing to obtain a first factorization `f = f₁ ∘ g₁`.
  have hsum : ∑ i : Fin k,
      PiTensorProduct.map (fun _ : Fin n ↦ f) (s i) ⊗ₜ[R] f (Pi.single i (1 : R)) = 0 := by
    apply eM.injective
    have hmap := PiTensorProduct.map_finSnocEquiv R (fun _ : Fin (n + 1) ↦ f)
      (∑ i : Fin k, s i ⊗ₜ[R] Pi.single i (1 : R))
    rw [show PiTensorProduct.finSnocEquiv R (fun _ : Fin (n + 1) ↦ Fin k → R) _ = t from ht_eq.symm,
      ht] at hmap
    simpa only [eM, map_sum, TensorProduct.map_tmul, map_zero] using hmap.symm
  obtain ⟨l, a, y, hay, has⟩ :=
    TensorProduct.vanishesTrivially_of_sum_tmul_eq_zero_of_rTensor_injective R
      (Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective) hsum
  let g₁ : (Fin k → R) →ₗ[R] (Fin l → R) := Fintype.linearCombination R a
  let f₁ : (Fin l → R) →ₗ[R] M := Fintype.linearCombination R y
  have hf₁ : f₁ ∘ₗ g₁ = f := by
    refine (Pi.basisFun R (Fin k)).ext fun i ↦ ?_
    simp [g₁, f₁, Fintype.linearCombination_apply, hay i]
  -- Recurse on the `Fin l`-indexed family of degree-`n` tensors killed by `f₁`.
  let u : Fin l → ⨂[R]^n (Fin l → R) :=
    fun j ↦ PiTensorProduct.map (fun _ : Fin n ↦ g₁) (∑ i : Fin k, a i j • s i)
  have hu : ∀ j, PiTensorProduct.map (fun _ : Fin n ↦ f₁) (u j) = 0 := fun j ↦ by
    have hcomp : PiTensorProduct.map (fun _ : Fin n ↦ f₁) ∘ₗ
        PiTensorProduct.map (fun _ : Fin n ↦ g₁) = PiTensorProduct.map (fun _ : Fin n ↦ f) := by
      rw [← PiTensorProduct.map_comp, hf₁]
    have hval := LinearMap.congr_fun hcomp (∑ i : Fin k, a i j • s i)
    dsimp only [u, LinearMap.comp_apply] at hval ⊢
    rw [hval, map_sum]
    simp only [map_smul, has j]
  obtain ⟨m, g₂, f₂, hf₂, hg₂⟩ := exists_factorization_family ih f₁ u hu
  -- Compose the two factorizations and verify the composite kills `t`.
  refine ⟨m, g₂ ∘ₗ g₁, f₂, by rw [← LinearMap.comp_assoc, hf₂, hf₁], ?_⟩
  have hg := LinearMap.congr_fun
    (PiTensorProduct.map_comp (fun _ : Fin (n + 1) ↦ g₂) (fun _ : Fin (n + 1) ↦ g₁)) t
  rw [hg, LinearMap.comp_apply, ht_eq]
  dsimp only [eF, g₁]
  rw [PiTensorProduct.map_finSnocEquiv, tensorMap_sum_tmul_single,
    PiTensorProduct.map_finSnocEquiv, map_sum, Finset.sum_eq_zero]
  · exact map_zero _
  · intro j _
    rw [TensorProduct.map_tmul, hg₂ j, TensorProduct.zero_tmul]

private theorem exists_factorization_fin [Flat R M] :
    ∀ {n k : ℕ} (f : (Fin k → R) →ₗ[R] M) (t : ⨂[R]^n (Fin k → R)),
      PiTensorProduct.map (fun _ ↦ f) t = 0 → FactorsKernel f t
  | 0, k, f, t, ht => by
    have ht0 : t = 0 := (PiTensorProduct.isEmptyEquiv (Fin 0)).injective <| by
      have h0 := congrArg (PiTensorProduct.isEmptyEquiv (Fin 0)) ht
      simpa only [TauCeti.PiTensorProduct.isEmptyEquiv_map, RingHom.id_apply, map_zero] using h0
    exact ⟨k, LinearMap.id, f, LinearMap.comp_id _, by rw [ht0, map_zero]⟩
  | n + 1, k, f, t, ht =>
    exists_factorization_fin_succ (fun f' t' ht' ↦ exists_factorization_fin f' t' ht') f t ht

/-- Let `M` be a flat module over a commutative ring `R`, `N` a finitely presented `R`-module,
`f : N →ₗ[R] M` a linear map, and `t : ⨂[R]^n N` a tensor killed by
`PiTensorProduct.map (fun _ ↦ f)`. Then `f` factors as `f' ∘ₗ g` through a finite free module
`Fin l → R` whose `n`-th tensor-power map already kills `t`. -/
theorem exists_factorization_of_tensorPower_map_eq_zero [Flat R M] {N : Type*}
    [AddCommGroup N] [Module R N] [FinitePresentation R N] {n : ℕ}
    (f : N →ₗ[R] M) (t : ⨂[R]^n N) (ht : PiTensorProduct.map (fun _ ↦ f) t = 0) :
    ∃ (l : ℕ) (g : N →ₗ[R] (Fin l → R)) (f' : (Fin l → R) →ₗ[R] M),
      f' ∘ₗ g = f ∧ PiTensorProduct.map (fun _ ↦ g) t = 0 := by
  -- First factor `f` through a finite free module `Fin k → R`.
  obtain ⟨k, g₀, f₀, hf₀⟩ := exists_factorization_of_finitePresentation f
  let e := Finsupp.linearEquivFunOnFinite R R (Fin k)
  let g₁ : N →ₗ[R] (Fin k → R) := e.toLinearMap ∘ₗ g₀
  let f₁ : (Fin k → R) →ₗ[R] M := f₀ ∘ₗ e.symm.toLinearMap
  have hf₁ : f₁ ∘ₗ g₁ = f := by
    ext x
    simp [f₁, g₁, hf₀]
  have ht₁ : PiTensorProduct.map (fun _ : Fin n ↦ f₁)
      (PiTensorProduct.map (fun _ : Fin n ↦ g₁) t) = 0 := by
    have hcomp := LinearMap.congr_fun
      (PiTensorProduct.map_comp (fun _ : Fin n ↦ f₁) (fun _ : Fin n ↦ g₁)) t
    simp only [LinearMap.comp_apply, hf₁] at hcomp
    rw [← hcomp, ht]
  -- Factor `f₁` further so that the tensor-power map kills the image of `t`.
  obtain ⟨l, g₂, f', hf', ht₂⟩ := exists_factorization_fin f₁ _ ht₁
  refine ⟨l, g₂ ∘ₗ g₁, f', by rw [← LinearMap.comp_assoc, hf', hf₁], ?_⟩
  have hcomp := LinearMap.congr_fun
    (PiTensorProduct.map_comp (fun _ : Fin n ↦ g₂) (fun _ : Fin n ↦ g₁)) t
  simpa only [LinearMap.comp_apply, ht₂] using hcomp

end Module

end Module.Flat

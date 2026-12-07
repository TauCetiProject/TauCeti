/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Pi

/-!
# Finite powers of finite direct sums

Transports a finite direct-sum decomposition `M ≃ₗ[A] ⨁ i : s, F i` to a finite power `ι → M`,
producing an `A`-linear equivalence `(ι → M) ≃ₗ[A] ⨁ p : (Σ _ : ι, s), F p.snd`.

## Main definitions

* `LinearEquiv.piDirectSum`: given `d : M ≃ₗ[A] ⨁ i : s, F i` with `Fintype ι` and `Fintype s`,
  the `A`-linear equivalence `(ι → M) ≃ₗ[A] ⨁ p : (Σ _ : ι, s), F p.snd`.
-/

public section

open scoped DirectSum

namespace LinearEquiv

/-- Transport a finite direct-sum decomposition `M ≃ₗ[A] ⨁ i : s, F i` to a finite power `ι → M`,
identifying `ι → M` with `⨁ p : (Σ _ : ι, s), F p.snd`. -/
noncomputable def piDirectSum {A M ι s : Type*} [Semiring A] [AddCommMonoid M]
    [Module A M] [Fintype ι] [Fintype s]
    {F : s → Type*} [∀ i, AddCommMonoid (F i)] [∀ i, Module A (F i)]
    (d : M ≃ₗ[A] ⨁ i : s, F i) : (ι → M) ≃ₗ[A] ⨁ p : (Σ _ : ι, s), F p.snd :=
  (LinearEquiv.piCongrRight fun _ : ι ↦
    d.trans (DirectSum.linearEquivFunOnFintype A s F)).trans <|
    (LinearEquiv.piCurry A fun (_ : ι) (x : s) ↦ F x).symm.trans
      (DirectSum.linearEquivFunOnFintype A (Σ _ : ι, s) fun p ↦ F p.snd).symm

/-- Componentwise evaluation of `LinearEquiv.piDirectSum`. -/
@[simp]
theorem piDirectSum_apply {A M ι s : Type*} [Semiring A] [AddCommMonoid M]
    [Module A M] [Fintype ι] [Fintype s]
    {F : s → Type*} [∀ i, AddCommMonoid (F i)] [∀ i, Module A (F i)]
    (d : M ≃ₗ[A] ⨁ i : s, F i) (f : ι → M) (p : Σ _ : ι, s) :
    d.piDirectSum (ι := ι) f p = d (f p.fst) p.snd := by
  rcases p with ⟨i, j⟩
  have h := congrFun
    ((DirectSum.linearEquivFunOnFintype A (Σ _ : ι, s) fun p ↦ F p.snd).apply_symm_apply
      (Sigma.uncurry ((piCongrRight fun _ : ι ↦
        d.trans (DirectSum.linearEquivFunOnFintype A s F)) f))) ⟨i, j⟩
  simp only [piDirectSum, LinearEquiv.trans_apply, LinearEquiv.piCurry_symm_apply]
  refine h.trans ?_
  simp only [Sigma.uncurry, LinearEquiv.piCongrRight_apply, LinearEquiv.trans_apply,
    DirectSum.linearEquivFunOnFintype_apply]

end LinearEquiv

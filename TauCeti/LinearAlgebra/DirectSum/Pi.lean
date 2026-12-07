/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Pi
import TauCeti.Data.DFinsupp.Sigma

/-!
# Finite powers of direct sums

Transports a direct-sum decomposition `M ≃ₗ[A] ⨁ i : s, F i` to a finite power `ι → M`,
producing an `A`-linear equivalence `(ι → M) ≃ₗ[A] ⨁ p : (Σ _ : ι, s), F p.snd` without requiring
the summand index type `s` to be finite.

## Main definitions

* `LinearEquiv.piDirectSum`: given `d : M ≃ₗ[A] ⨁ i : s, F i` with `Fintype ι`, the `A`-linear
  equivalence `(ι → M) ≃ₗ[A] ⨁ p : (Σ _ : ι, s), F p.snd`.

## Main results

* `DirectSum.linearEquivFunOnFintype_symm_apply`: componentwise evaluation of the inverse of
  `DirectSum.linearEquivFunOnFintype`.
* `DirectSum.sigmaLcurryEquiv_symm_apply`: componentwise evaluation of the inverse of
  `DirectSum.sigmaLcurryEquiv`.
* `LinearEquiv.piDirectSum_apply`: componentwise evaluation of `LinearEquiv.piDirectSum`.
-/

public section

open scoped DirectSum

/-- Componentwise evaluation of the inverse of `DirectSum.linearEquivFunOnFintype`. -/
@[simp]
theorem DirectSum.linearEquivFunOnFintype_symm_apply (A ι : Type*) {M : ι → Type*}
    [Semiring A] [Fintype ι] [∀ i, AddCommMonoid (M i)] [∀ i, Module A (M i)]
    (f : ∀ i, M i) (i : ι) :
    (DirectSum.linearEquivFunOnFintype A ι M).symm f i = f i := by
  simpa [DirectSum.linearEquivFunOnFintype_apply] using
    congr_fun ((DirectSum.linearEquivFunOnFintype A ι M).apply_symm_apply f) i

/-- Componentwise evaluation of the inverse of `DirectSum.sigmaLcurryEquiv`. -/
@[simp]
theorem DirectSum.sigmaLcurryEquiv_symm_apply (A : Type*) {ι : Type*} {α : ι → Type*}
    {δ : ∀ i, α i → Type*} [Semiring A] [DecidableEq ι]
    [∀ i j, AddCommMonoid (δ i j)] [∀ i j, Module A (δ i j)]
    (f : ⨁ (i : ι) (j : α i), δ i j) (p : Σ i, α i) :
    (DirectSum.sigmaLcurryEquiv A (δ := δ)).symm f p = f p.fst p.snd := by
  rcases p with ⟨i, j⟩
  rw [sigmaLcurryEquiv, DFinsupp.sigmaCurryLEquiv_symm_apply, DFinsupp.sigmaCurryEquiv_symm_apply,
    DFinsupp.sigmaUncurry_apply]

namespace LinearEquiv

/-- Transport a direct-sum decomposition `M ≃ₗ[A] ⨁ i : s, F i` to a finite power `ι → M`,
identifying `ι → M` with `⨁ p : (Σ _ : ι, s), F p.snd`. -/
noncomputable def piDirectSum {A M ι s : Type*} [Semiring A] [AddCommMonoid M]
    [Module A M] [Fintype ι]
    {F : s → Type*} [∀ i, AddCommMonoid (F i)] [∀ i, Module A (F i)]
    (d : M ≃ₗ[A] ⨁ i : s, F i) : (ι → M) ≃ₗ[A] ⨁ p : (Σ _ : ι, s), F p.snd :=
  letI := Classical.decEq ι
  (LinearEquiv.piCongrRight fun _ : ι ↦ d).trans <|
    (DirectSum.linearEquivFunOnFintype A ι fun _ : ι ↦ ⨁ i : s, F i).symm.trans
      (DirectSum.sigmaLcurryEquiv A (δ := fun (_ : ι) (x : s) ↦ F x)).symm

/-- Componentwise evaluation of `LinearEquiv.piDirectSum`. -/
@[simp]
theorem piDirectSum_apply {A M ι s : Type*} [Semiring A] [AddCommMonoid M]
    [Module A M] [Fintype ι]
    {F : s → Type*} [∀ i, AddCommMonoid (F i)] [∀ i, Module A (F i)]
    (d : M ≃ₗ[A] ⨁ i : s, F i) (f : ι → M) (p : Σ _ : ι, s) :
    d.piDirectSum (ι := ι) f p = d (f p.fst) p.snd := by
  rcases p with ⟨i, j⟩
  simp [piDirectSum]

end LinearEquiv

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.DFinsupp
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
-/

public section

open scoped DirectSum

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
      (DFinsupp.sigmaCurryLEquiv (R := A) (α := fun _ : ι ↦ s)
        (M := fun (_ : ι) (x : s) ↦ F x)).symm

/-- Componentwise evaluation of `LinearEquiv.piDirectSum`. -/
@[simp]
theorem piDirectSum_apply {A M ι s : Type*} [Semiring A] [AddCommMonoid M]
    [Module A M] [Fintype ι]
    {F : s → Type*} [∀ i, AddCommMonoid (F i)] [∀ i, Module A (F i)]
    (d : M ≃ₗ[A] ⨁ i : s, F i) (f : ι → M) (p : Σ _ : ι, s) :
    d.piDirectSum (ι := ι) f p = d (f p.fst) p.snd := by
  classical
  rcases p with ⟨i, j⟩
  rw [piDirectSum, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    DFinsupp.sigmaCurryLEquiv_symm_apply, DFinsupp.sigmaCurryEquiv_symm_apply,
    DFinsupp.sigmaUncurry_apply]
  have h := congr_fun
    ((DirectSum.linearEquivFunOnFintype A ι fun _ : ι ↦ ⨁ i : s, F i).apply_symm_apply
      (LinearEquiv.piCongrRight (fun _ : ι ↦ d) f)) i
  simpa [DirectSum.linearEquivFunOnFintype_apply] using congrArg (fun g ↦ g j) h

end LinearEquiv

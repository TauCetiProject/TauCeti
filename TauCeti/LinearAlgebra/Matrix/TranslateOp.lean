/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Pi

import Mathlib.Data.Matrix.Basic

/-!
# Matrix-weighted translation operators

Given translations `tr : α → G → G`, coefficient matrices `A : α → Matrix ι ι k` and a finite set
`s` of indices, the operator `matrixTranslateOp s tr A` on functions `G × ι → k` sends `φ` to
`(g, i) ↦ ∑ u ∈ s, ∑ b, A u i b * φ (tr u g, b)`. This is the shape of a Hecke operator acting
on vector-valued functions, with `A u` the coefficient matrix of the coset representative `u`.

## Main results

* `TauCeti.matrixTranslateOp`: the matrix-weighted translation endomorphism of `G × ι → k`.
* `TauCeti.matrixTranslateOp_eq_smul_of_intertwine`: if `M` intertwines `A` with `ρ` and
  `∑ u ∈ s, f (tr u g) = μ • f g`, then `(g, i) ↦ (M *ᵥ (ρ g *ᵥ f g)) i` lies in
  the `μ`-eigenspace of `matrixTranslateOp s tr A`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`New.GaloisRep.exists_padicModel_hecke_contraction` in
`src/Lib/GaloisRep/WeightCongruence.lean`.
Ports the approach of @weiwensangsang,
[Tau Ceti PR #54323](https://github.com/TauCetiProject/TauCeti/pull/54323).
-/

public section

namespace TauCeti

open Matrix Finset

variable {k G ι α : Type*} [CommSemiring k] [Fintype ι]

/-- The `k`-linear endomorphism of `G × ι → k` summing matrix-weighted translates,
`(g, i) ↦ ∑ u ∈ s, ∑ b, A u i b * φ (tr u g, b)`. -/
noncomputable def matrixTranslateOp (s : Finset α) (tr : α → G → G) (A : α → Matrix ι ι k) :
    Module.End k (G × ι → k) :=
  ∑ u ∈ s, LinearMap.pi fun z : G × ι ↦ ∑ b : ι, A u z.2 b • LinearMap.proj (tr u z.1, b)

@[simp]
theorem matrixTranslateOp_apply (s : Finset α) (tr : α → G → G) (A : α → Matrix ι ι k)
    (φ : G × ι → k) (z : G × ι) :
    matrixTranslateOp s tr A φ z = ∑ u ∈ s, ∑ b : ι, A u z.2 b * φ (tr u z.1, b) := by
  simp [matrixTranslateOp]

/-- **Intertwining eigenspace identity.** If `A u * M * ρ (tr u g) = M * ρ g` for all `u ∈ s`
and `g`, and `∑ u ∈ s, f (tr u g) = μ • f g`, then the twisted function
`F : (g, i) ↦ (M *ᵥ (ρ g *ᵥ f g)) i` satisfies the eigenvector equation `T F = μ • F` for
`T = matrixTranslateOp s tr A`: it lies in the `μ`-eigenspace of `T`, and may be zero. -/
theorem matrixTranslateOp_eq_smul_of_intertwine {ι' : Type*} [Fintype ι'] (s : Finset α)
    (tr : α → G → G) (A : α → Matrix ι ι k) (M : Matrix ι ι' k) (ρ : G → Matrix ι' ι' k)
    (f : G → ι' → k) (μ : k) (hM : ∀ u ∈ s, ∀ g, A u * M * ρ (tr u g) = M * ρ g)
    (hf : ∀ g, ∑ u ∈ s, f (tr u g) = μ • f g) :
    matrixTranslateOp s tr A (fun z : G × ι ↦ (M *ᵥ (ρ z.1 *ᵥ f z.1)) z.2) =
      μ • fun z : G × ι ↦ (M *ᵥ (ρ z.1 *ᵥ f z.1)) z.2 := by
  ext ⟨g, i⟩
  rw [matrixTranslateOp_apply]
  calc _ = ∑ u ∈ s, (M *ᵥ (ρ g *ᵥ f (tr u g))) i := sum_congr rfl fun u hu ↦ by
          rw [← mulVec_apply_eq_sum]
          simp only [mulVec_mulVec, ← Matrix.mul_assoc, hM u hu g]
    _ = _ := by
      rw [← Finset.sum_apply, ← mulVec_sum, ← mulVec_sum, hf g, mulVec_smul, mulVec_smul]
      rfl

end TauCeti

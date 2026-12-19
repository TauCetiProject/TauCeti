/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Extending finite sums linearly to all functions

The finitely supported functions `ι → K` form a subspace of all functions, and the sum `∑ᶠ` is
linear on it. A linear functional on a subspace of a vector space extends to the whole space, so
some linear functional on all functions `ι → K` sums the finitely supported ones
(`TauCeti.exists_linearMap_eq_finsum`). `TauCeti.finsumExtension` is a choice of one.

## Formalization source

Generalized from `New.exists_linearMap_eq_sum` (stated for `ℂ`) in
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6`,
`src/New/Determinant/Exchange/MatchingPartners.lean`, Apache 2.0, which descends from
`lsernau/grh-lean`.
-/

public section

namespace TauCeti

variable (K : Type*) [Field K]

/-- Some linear functional on all `K`-valued functions on `ι` sums every finitely supported
function. -/
theorem exists_linearMap_eq_finsum (ι : Type*) :
    ∃ ℓ : (ι → K) →ₗ[K] K, ∀ f : ι → K, f.support.Finite → ℓ f = ∑ᶠ i, f i := by
  classical
  -- Extend the sum of the values from the finitely supported functions to all functions.
  obtain ⟨ℓ, hℓ⟩ := Finsupp.lcoeFun.dualMap_surjective_of_injective DFunLike.coe_injective
    (Finsupp.linearCombination K (1 : ι → K))
  refine ⟨ℓ, fun f hf ↦ ?_⟩
  have h := LinearMap.congr_fun hℓ (Finsupp.ofSupportFinite f hf)
  simp only [LinearMap.dualMap_apply, Finsupp.lcoeFun_apply, Finsupp.ofSupportFinite_coe] at h
  rw [h, finsum_eq_sum f hf, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [Pi.one_apply, smul_eq_mul, mul_one, Finsupp.ofSupportFinite_coe]
  -- Both index sets are the support of `f`.
  congr 1

/-- A linear functional on all `K`-valued functions on `ι` that is the sum `∑ᶠ` on finitely
supported functions (`TauCeti.finsumExtension_apply`). Off these functions it is a choice. -/
noncomputable def finsumExtension (ι : Type*) : (ι → K) →ₗ[K] K :=
  (exists_linearMap_eq_finsum K ι).choose

/-- The extension sums every finitely supported function. -/
theorem finsumExtension_apply {K ι : Type*} [Field K] (f : ι → K) (hf : f.support.Finite) :
    finsumExtension K ι f = ∑ᶠ i, f i :=
  (exists_linearMap_eq_finsum K ι).choose_spec f hf

end TauCeti

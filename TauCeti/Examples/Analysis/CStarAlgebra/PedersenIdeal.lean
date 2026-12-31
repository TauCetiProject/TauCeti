/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.CStarAlgebra.PedersenIdeal.CompactOperator
public import TauCeti.Analysis.Normed.Operator.Compact.OrthogonalProjection
public import TauCeti.Examples.Analysis.Normed.Lp.Diagonal.HarmonicDiagonal

/-!
# The Pedersen ideal of `K(ℓ²)`

The Pedersen ideal of the C⋆-algebra `K(ℓ²)` of compact operators on `ℓ²(ℕ, ℂ)` is the ideal of
finite-rank operators (`TauCeti.mem_pedersenIdeal_compactOperatorIdeal_iff`). This file checks
the two sides of that description:

* the compact diagonal operator `j = diag(1/(n+1))` (`TauCeti.Examples.HarmonicDiagonal.j`) has
  infinite rank, so it is not in `Ped(K(ℓ²))`
  (`TauCeti.PedersenIdealExample.j_notMem_pedersenIdeal`);
* the orthogonal projection onto any finite-dimensional subspace lies in `Ped(K(ℓ²))`
  (`TauCeti.PedersenIdealExample.starProjection_mem_pedersenIdeal`).

Hence `Ped(K(ℓ²))` is a dense two-sided ideal that is not closed
(`TauCeti.PedersenIdealExample.not_isClosed_pedersenIdeal`): the algebraic Pedersen ideal differs
from its norm closure `K(ℓ²)`.
-/

public section

open scoped lp
open TauCeti.Examples.HarmonicDiagonal

namespace TauCeti.PedersenIdealExample

/-- The compact diagonal operator `j = diag(1/(n+1))` on `ℓ²(ℕ, ℂ)` is not in the Pedersen ideal
of `K(ℓ²)`: it is injective on the infinite-dimensional space `ℓ²`, so it has infinite rank. -/
theorem j_notMem_pedersenIdeal :
    (⟨j ℂ, mem_compactOperatorIdeal.mpr isCompactOperator_j⟩ : compactOperatorIdeal ℂ ℓ²(ℕ, ℂ)) ∉
      pedersenIdeal (compactOperatorIdeal ℂ ℓ²(ℕ, ℂ)) := by
  rw [mem_pedersenIdeal_compactOperatorIdeal_iff]
  intro h
  have : Module.Finite ℂ (LinearMap.range (j ℂ : L2 ℂ →ₗ[ℂ] L2 ℂ)) := Module.Finite.iff_fg.mpr h
  have : Module.Finite ℂ (L2 ℂ) := .equiv (LinearEquiv.ofInjective _ injective_j).symm
  exact Module.Finite.not_linearIndependent_of_infinite _
    (lp.linearIndependent_single_one (𝕜 := ℂ) (ι := ℕ) (p := 2))

/-- The orthogonal projection onto a finite-dimensional subspace of `ℓ²(ℕ, ℂ)` lies in the
Pedersen ideal of `K(ℓ²)`. -/
theorem starProjection_mem_pedersenIdeal (U : Submodule ℂ ℓ²(ℕ, ℂ)) [FiniteDimensional ℂ U] :
    (⟨U.starProjection, mem_compactOperatorIdeal.mpr U.isCompactOperator_starProjection⟩ :
      compactOperatorIdeal ℂ ℓ²(ℕ, ℂ)) ∈ pedersenIdeal (compactOperatorIdeal ℂ ℓ²(ℕ, ℂ)) :=
  mem_pedersenIdeal_compactOperatorIdeal_iff.mpr U.hasFiniteRange_starProjection

/-- The Pedersen ideal of `K(ℓ²)` is dense but not closed. -/
theorem not_isClosed_pedersenIdeal :
    ¬ IsClosed (pedersenIdeal (compactOperatorIdeal ℂ ℓ²(ℕ, ℂ)) :
      Set (compactOperatorIdeal ℂ ℓ²(ℕ, ℂ))) := fun h ↦ j_notMem_pedersenIdeal <| by
  rw [← SetLike.mem_coe, ← h.closure_eq, dense_pedersenIdeal.closure_eq]
  exact Set.mem_univ _

end TauCeti.PedersenIdealExample

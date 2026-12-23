/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.CStarAlgebra.PedersenIdeal.CompactOperator
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.Normed.Operator.Compact.OrthogonalProjection
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Pedersen ideal of `K(ℓ²)`

The Pedersen ideal of the C⋆-algebra `K(ℓ²)` of compact operators on `ℓ²(ℕ, ℂ)` is the ideal of
finite-rank operators (`TauCeti.mem_pedersenIdeal_compactOperatorIdeal_iff`). This file checks
the two sides of that description:

* the diagonal operator `diag(1/(n+1))` is compact, but has infinite rank, so it is not in
  `Ped(K(ℓ²))` (`TauCeti.PedersenIdealExample.diagonalCLM_notMem_pedersenIdeal`);
* the orthogonal projection onto any finite-dimensional subspace lies in `Ped(K(ℓ²))`
  (`TauCeti.PedersenIdealExample.starProjection_mem_pedersenIdeal`).

Hence `Ped(K(ℓ²))` is a dense two-sided ideal that is not closed
(`TauCeti.PedersenIdealExample.not_isClosed_pedersenIdeal`): the algebraic Pedersen ideal differs
from its norm closure `K(ℓ²)`.
-/

public section

open Filter Topology
open scoped lp

namespace TauCeti.PedersenIdealExample

/-- The diagonal operator `diag(1/(n+1))` on `ℓ²(ℕ, ℂ)` is compact. -/
theorem isCompactOperator_diagonalCLM :
    IsCompactOperator (lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ antitone_one_div_add_one)) := by
  refine lp.isCompactOperator_diagonalCLM _ ?_
  simp_rw [lp.norm_ofAntitone_apply, Nat.cofinite_eq_atTop]
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- The compact diagonal operator `diag(1/(n+1))` on `ℓ²(ℕ, ℂ)` is not in the Pedersen ideal of
`K(ℓ²)`, because it has infinite rank. -/
theorem diagonalCLM_notMem_pedersenIdeal :
    (⟨lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ antitone_one_div_add_one),
        mem_compactOperatorIdeal.mpr isCompactOperator_diagonalCLM⟩ :
      compactOperatorIdeal ℂ ℓ²(ℕ, ℂ)) ∉ pedersenIdeal (compactOperatorIdeal ℂ ℓ²(ℕ, ℂ)) := by
  rw [mem_pedersenIdeal_compactOperatorIdeal_iff, lp.hasFiniteRange_diagonalCLM_iff]
  simpa [Nat.cast_add_one_ne_zero] using Set.infinite_univ (α := ℕ)

/-- The orthogonal projection onto a finite-dimensional subspace of `ℓ²(ℕ, ℂ)` lies in the
Pedersen ideal of `K(ℓ²)`. -/
theorem starProjection_mem_pedersenIdeal (U : Submodule ℂ ℓ²(ℕ, ℂ)) [FiniteDimensional ℂ U] :
    (⟨U.starProjection, mem_compactOperatorIdeal.mpr U.isCompactOperator_starProjection⟩ :
      compactOperatorIdeal ℂ ℓ²(ℕ, ℂ)) ∈ pedersenIdeal (compactOperatorIdeal ℂ ℓ²(ℕ, ℂ)) :=
  mem_pedersenIdeal_compactOperatorIdeal_iff.mpr U.hasFiniteRange_starProjection

/-- The Pedersen ideal of `K(ℓ²)` is dense but not closed. -/
theorem not_isClosed_pedersenIdeal :
    ¬ IsClosed (pedersenIdeal (compactOperatorIdeal ℂ ℓ²(ℕ, ℂ)) :
      Set (compactOperatorIdeal ℂ ℓ²(ℕ, ℂ))) := fun h ↦ diagonalCLM_notMem_pedersenIdeal <| by
  rw [← SetLike.mem_coe, ← h.closure_eq, dense_pedersenIdeal.closure_eq]
  exact Set.mem_univ _

end TauCeti.PedersenIdealExample

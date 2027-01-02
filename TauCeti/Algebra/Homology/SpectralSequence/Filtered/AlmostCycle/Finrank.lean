/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.AlmostCycle
import TauCeti.LinearAlgebra.Quotient.Subquotient.Finrank

/-!
# Rank loss at a single entry of the spectral sequence of a filtered cochain complex

For a finite-dimensional entry the decrease in dimension from one almost-cycle page
to the next is the sum of the incoming and outgoing ranks. The other entries may be
infinite dimensional.
-/

public section

open Module Submodule TauCeti.BigradedDifferential

universe v

namespace CochainComplex.SubmoduleFiltration

variable {𝕜 : Type*} [Field 𝕜] {K : CochainComplex (ModuleCat.{v} 𝕜) ℕ}
  (𝓕 : SubmoduleFiltration K)

/-- The next page is the homology of the present one. Adding the two incident ranks
to its dimension recovers the original dimension at `(s, k)`. -/
theorem finrank_page_succ_add_ranks (r s : ℤ) (k : ℕ) [FiniteDimensional 𝕜 (𝓕.page r s k)] :
    finrank 𝕜 (𝓕.page (r + 1) s k) + finrank 𝕜 (boundaries (𝓕.pageD r) s k) +
      finrank 𝕜 (LinearMap.range (𝓕.pageD r s (s + r) rfl k)) =
        finrank 𝕜 (𝓕.page r s k) := by
  have h := boundaries_le_cycles (𝓕.pageD r) (𝓕.pageD_pageD_apply r) s k
  have hc : cycles (𝓕.pageD r) s k = LinearMap.ker (𝓕.pageD r s (s + r) rfl k) := by
    ext x
    exact mem_cycles_iff (𝓕.pageD r) x
  rw [(𝓕.pageSuccEquiv r s k).finrank_eq]
  refine (congrArg (· + finrank 𝕜 (LinearMap.range (𝓕.pageD r s (s + r) rfl k)))
    (Submodule.finrank_subquotient_add_finrank h)).trans ?_
  rw [hc, add_comm]
  exact (𝓕.pageD r s (s + r) rfl k).finrank_range_add_finrank_ker

end CochainComplex.SubmoduleFiltration

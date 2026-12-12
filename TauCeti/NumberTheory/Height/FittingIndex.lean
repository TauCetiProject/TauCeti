/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.ColengthIndex
public import TauCeti.RingTheory.FittingIdeal.ColengthDvd

/-!
# Index bounds from Fitting ideals

Let `L ι` be the submodule of vectors integral at the pair `ι`. Suppose that at every pair `ι` a
finitely generated `ι.integers`-submodule `M` of `V` contains the finite family `y`, and that the
zeroth Fitting ideal of `M / (M ∩ L ι)` contains `ℓ(ι) ^ j` for a natural number `j` at most the
budget `e ℓ(ι)` of the prime `ℓ(ι)`. If `∑_{ℓ ∈ S} e ℓ · log ℓ ≤ δ` for every finite set `S` of
primes, then `y` has index at most `δ`.

The integers at a pair form a valuation ring, so the Fitting ideal condition at `ι` is the colength
bound `M ⊸_{ℓ(ι) ^ j} M ∩ L ι` (`Submodule.colengthDvd_iff_mem_fittingIdeal`), the hypothesis of
`TauCeti.PrimePadicIso.indexLe_of_colengthDvd`. By
`Submodule.exists_mem_fittingIdeal_iff_exists_colengthDvd`, the hypothesis at `ι` holds exactly
when the colength bound holds for some submodule containing the family, finitely generated or not.

## Main results

* `TauCeti.PrimePadicIso.indexLe_of_mem_fittingIdeal`: the index bound of a finite family from
  Fitting ideal bounds at every pair.

## References

* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207 (`New.TwistedLattice.indexLe_of_colengthDvd`, stated
  with colength bounds).
-/

public section

open scoped NNReal

namespace TauCeti.PrimePadicIso

/-- **Index bounds from Fitting ideals.** Let `e ℓ ≥ 0` be budgets for the primes with
`∑_{ℓ ∈ S} e ℓ · log ℓ ≤ δ` for every finite set `S` of primes. Suppose that at every pair `ι`
some finitely generated `ι.integers`-submodule `M` of `V` contains the family `y`, and that
`ℓ(ι) ^ j ∈ Fitt₀(M / (M ∩ L ι))` for a natural number `j ≤ e ℓ(ι)`. Then `y` has index at
most `δ` relative to `L`. The submodule `M` and the exponent `j` may depend on the pair. -/
theorem indexLe_of_mem_fittingIdeal {V I : Type*} [AddCommGroup V] [Module ℂ V]
    [Fintype I] [DecidableEq I] {L : (ι : PrimePadicIso) → Submodule ι.integers V}
    {y : I → V} {δ : ℝ} (e : ℕ → ℝ≥0)
    (hbudget : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∑ p ∈ S, (e p : ℝ) * Real.log p ≤ δ)
    (hlocal : ∀ ι : PrimePadicIso,
      ∃ (M : Submodule ι.integers V) (_ : Module.Finite ι.integers M), (∀ i, y i ∈ M) ∧
        ∃ j : ℕ, (j : ℝ) ≤ e ι.prime ∧
          (ι.prime : ι.integers) ^ j ∈ fittingIdeal ι.integers (M ⧸ (L ι).comap M.subtype) 0) :
    IndexLe L y δ :=
  indexLe_of_colengthDvd e hbudget fun ι ↦
    let ⟨M, _, hy, j, hj, hfit⟩ := hlocal ι
    ⟨M, hy, j, hj, Submodule.colengthDvd_iff_mem_fittingIdeal.2 hfit⟩

end TauCeti.PrimePadicIso

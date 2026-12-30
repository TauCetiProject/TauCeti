/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.MaxCompact
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FockUnitary
public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact

/-!
# The maximal compact subgroup of `G_∞(s)` in the Fock model

The components of an element of the maximal compact subgroup of `G_∞(s)` in the unitary groups of
the Fock model are unitary matrices, so they lie in the maximal compact subgroups `K_s` of these
groups.
Hence they are block diagonal for the signs.

## Main results

* `TauCeti.fockUnitaryAt_mem_maxCompact`: the components lie in `K_s`.
* `TauCeti.fockUnitaryAt_apply_eq_zero_of_mem_maxCompact`: the entries between different signs
  vanish.

## References

This is used in the proof of `New.Exchange.coneIntegrand_detVector` in
`src/Lib/SiegelWeil/Tower/TestVector.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
-/

public section

open Matrix NumberField

namespace TauCeti

variable {E ι : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] [Fintype ι]
  [DecidableEq ι] (Φ : CMType E) (w : InfinitePlace E) {s : ι → ℤˣ}
  {g : infiniteAdelicUnitaryGroup E s}

/-- The components of an element of the maximal compact subgroup of `G_∞(s)`, read through `Φ_w`,
lie in the maximal compact subgroup of the unitary group of the Fock model. -/
theorem fockUnitaryAt_mem_maxCompact (hg : g ∈ infiniteAdelicUnitaryGroup.maxCompact E s) :
    (fockUnitaryAt Φ w s g : GL ι ℂ) ∈ Fock.maxCompact s := by
  refine (Fock.mem_maxCompact_iff s).2 ⟨(fockUnitaryAt Φ w s g).property, ?_⟩
  rw [infiniteAdelicUnitaryGroup.mem_maxCompact_iff, mem_unitarySubgroup_iff,
    mem_unitary_units_iff] at hg
  rw [mem_unitarySubgroup_iff, mem_unitary_units_iff, coe_fockUnitaryAt, CMType.coe_unitaryAt]
  exact Matrix.map_mem_unitary _ (Φ.infiniteAdeleToComplex_star w) hg

/-- The components of an element of the maximal compact subgroup of `G_∞(s)`, read through `Φ_w`,
do not mix the signs. -/
theorem fockUnitaryAt_apply_eq_zero_of_mem_maxCompact
    (hg : g ∈ infiniteAdelicUnitaryGroup.maxCompact E s) {i j : ι} (hij : s i ≠ s j) :
    ((fockUnitaryAt Φ w s g : GL ι ℂ) : Matrix ι ι ℂ) i j = 0 :=
  Fock.mem_blockDiagonalSubalgebra_iff_apply_eq_zero.1
    (Fock.mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1
      (fockUnitaryAt_mem_maxCompact Φ w hg)).2 i j hij

end TauCeti

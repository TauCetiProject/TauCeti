/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.MaxCompact
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FockUnitary

/-!
# The maximal compact subgroup of `G_∞(s)` in the Fock model

An element of the maximal compact subgroup of `G_∞(s)` is unitary for the form `diag s` and for the
identity form, so it commutes with `diag s`. Hence its components in the unitary groups of the Fock
model are block diagonal for the signs.

## Main results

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

/-- The components of an element of the maximal compact subgroup of `G_∞(s)`, read through `Φ_w`,
do not mix the signs. -/
theorem fockUnitaryAt_apply_eq_zero_of_mem_maxCompact {E ι : Type*} [Field E] [CharZero E]
    [Algebra.IsIntegral ℚ E] [IsCMField E] [Fintype ι] [DecidableEq ι] (Φ : CMType E)
    (w : InfinitePlace E) {s : ι → ℤˣ} {g : infiniteAdelicUnitaryGroup E s}
    (hg : g ∈ infiniteAdelicUnitaryGroup.maxCompact E s) {i j : ι} (hij : s i ≠ s j) :
    ((fockUnitaryAt Φ w s g : GL ι ℂ) : Matrix ι ι ℂ) i j = 0 := by
  have h_unit : ((fockUnitaryAt Φ w s g : GL ι ℂ) : Matrix ι ι ℂ) ∈ unitary (Matrix ι ι ℂ) := by
    rw [infiniteAdelicUnitaryGroup.mem_maxCompact_iff, mem_unitarySubgroup_iff,
      mem_unitary_units_iff] at hg
    rw [coe_fockUnitaryAt, CMType.coe_unitaryAt]
    exact Matrix.map_mem_unitary _ (Φ.infiniteAdeleToComplex_star w) hg
  exact Fock.mem_blockDiagonalSubalgebra_iff_apply_eq_zero.1 (Fock.mem_blockDiagonalSubalgebra.2
    ((Matrix.mem_unitary_iff_commute_of_mem_unitaryGroupOf Fock.isUnit_signMatrix
      (fockUnitaryAt Φ w s g).property).1 h_unit)) i j hij

end TauCeti

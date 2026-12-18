/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Topology.Algebra.Valued.PrimeResidueField

/-!
# Residue characteristic of normed extensions of the p-adic numbers

Since `p` has norm less than one, it vanishes in the residue field. This supplies the
characteristic hypothesis for `residueFieldEquivOfNatCast`, which identifies the residue
field with `ZMod p` when every residue class has a natural number representative.
-/

public section

open scoped NormedField Valued

namespace TauCeti

-- CharP takes the characteristic as an output parameter, so instance search cannot infer
-- the prime from an arbitrary extension field.
/-- Every normed field extension of the p-adic numbers has residue characteristic `p`. -/
theorem charP_residueField_of_normedAlgebra_padic (p : ℕ) [Fact p.Prime]
    (L : Type*) [NormedField L] [IsUltrametricDist L] [NormedAlgebra ℚ_[p] L] :
    CharP 𝓀[L] p := by
  rw [charP_residueField_iff_norm_lt_one, ← map_natCast (algebraMap ℚ_[p] L), norm_algebraMap']
  exact Padic.norm_p_lt_one

end TauCeti

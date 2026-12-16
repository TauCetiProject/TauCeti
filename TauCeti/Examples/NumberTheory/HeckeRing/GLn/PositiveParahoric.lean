/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.HeckeRing.GLn.PositiveParahoric

import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Checks: the Hecke ring of the positive parahoric monoid

For `GL₂` over the `p`-adic integers with two blocks of size one, `K` the maximal ideal and `ϖ`
the image of `p` in `ℚ_p`, the parahoric `𝒬` is the Iwahori subgroup. It forms a Hecke pair with
the positive parahoric monoid `Δ`, and in the Hecke ring the operator
`T_{(1, 0)} = [𝒬 diag(p, 1) 𝒬]` satisfies `T_{(1, 0)} * T_{(1, 0)} = T_{(2, 0)}`: its square is
the single double coset of `diag(p ^ 2, 1)`, with multiplicity one and no other terms.
-/

public section

open Matrix IsLocalRing

namespace TauCeti.Examples.PositiveParahoricHecke

variable (p : ℕ) [Fact p.Prime] (ϖ : ℚ_[p]ˣ)

/-- At Iwahori level in `GL₂(ℚ_p)`, the positive parahoric monoid and the Iwahori subgroup form a
Hecke pair. -/
local instance : IsHeckeTriple (positiveParahoricMonoid (id : Fin 2 → Fin 2) (maximalIdeal ℤ_[p]) ϖ)
    ((blockCongruenceSubgroup id ⊤ (maximalIdeal ℤ_[p])).map
      (GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p])))
    ((blockCongruenceSubgroup id ⊤ (maximalIdeal ℤ_[p])).map
      (GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]))) :=
  isHeckeTriple_positiveParahoricMonoid (IsDiscreteValuationRing.not_a_field ℤ_[p]) ϖ

/-- For two blocks, the exponent tuple `(k, 0)` with `k ≥ 0` is positive. -/
private theorem antitone_pair {k : ℤ} (hk : 0 ≤ k) : Antitone ![k, 0] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- At Iwahori level in `GL₂(ℚ_p)`, `T_{(1, 0)} * T_{(1, 0)} = T_{(2, 0)}`. -/
example (hϖ : algebraMap ℤ_[p] ℚ_[p] p = ϖ) :
    positiveParahoricHeckeElem id (maximalIdeal ℤ_[p]) ℤ ϖ (antitone_pair zero_le_one) *
        positiveParahoricHeckeElem id (maximalIdeal ℤ_[p]) ℤ ϖ (antitone_pair zero_le_one) =
      positiveParahoricHeckeElem id (maximalIdeal ℤ_[p]) ℤ ϖ (antitone_pair zero_le_two) := by
  rw [positiveParahoricHeckeElem_mul ℤ ϖ (ringJacobson_eq_maximalIdeal ℤ_[p]).ge
    (IsFractionRing.injective ℤ_[p] ℚ_[p]) hϖ]
  refine positiveParahoricHeckeElem_congr ℤ ϖ _ _ ?_
  ext i
  fin_cases i <;> simp

end TauCeti.Examples.PositiveParahoricHecke

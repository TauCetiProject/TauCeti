/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.LowerGram
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedFrame

/-!
# Archimedean frames of the lower theta chain

At stage `j` the lower space has the Gram matrix `lowerChainGram`: the identity on a definite
block and a string of length `m - 1 - j` whose reversed pairs are hyperbolic and whose middle
vector, if any, has norm `-N`. Over the infinite adeles of the host, it is carried to the
diagonal matrix of any sign vector with exactly `⌊(m - j) / 2⌋` entries `-1` by an invertible
matrix. This is the archimedean frame from which the point of the lower space is built.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.exists_star_mul_lowerChainGram_mul_eq_diagonal_sign`:
  the archimedean frame of the lower space.

## References

The frame `h_frame` in the proof of `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt` in
`New/UpperBound/Objects/Rows.lean` of [lsernau/grh-lean][short-proof] (Apache 2.0, Copyright
2026 Anthropic, PBC), there for the signs `New.Data.signsY`, here for every sign vector with the
same number of entries `-1`.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/Rows.lean
-/

public section

open Matrix NumberField
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "m" => (2 ^ D.e : ℕ)
local notation "E" => P.hostField (22 * D.e)
local notation "Y" j => Fin (D.lowerChainDefiniteRank j) ⊕ Fin (D.lowerChainStringLength j)

/-- The host is integral over `ℚ`, which the star structure of its infinite adeles needs. -/
local instance (n : ℕ) : Algebra.IsIntegral ℚ (P.hostField n) := by
  let : FiniteDimensional ℚ (P.hostField n) := (P.instNumberFieldHostField n).to_finiteDimensional
  exact Algebra.IsIntegral.of_finite ℚ _

/-- **Archimedean frames of the lower space.** For every sign vector `ε` on the coordinates of
the lower space at stage `j` with exactly `⌊(m - j) / 2⌋` entries `-1`, some invertible matrix
`y` over the infinite adeles of the host satisfies `y* J y = diag(ε)`, with `J` the Gram matrix
`lowerChainGram`. -/
theorem exists_star_mul_lowerChainGram_mul_eq_diagonal_sign (j : ℕ) {ε : (Y j) → ℤˣ}
    (hε : (Finset.univ.filter fun i ↦ ε i = -1).card = (m - j) / 2) :
    ∃ y : GL (Y j) (InfiniteAdeleRing E),
      star (y : Matrix (Y j) (Y j) (InfiniteAdeleRing E)) *
          (D.lowerChainGram E j).map (algebraMap E (InfiniteAdeleRing E)) * y =
        diagonal fun i ↦ ((ε i : ℤ) : InfiniteAdeleRing E) := by
  have hε' : (Finset.univ.filter fun i ↦ ε i = -1).card = (D.lowerChainStringLength j + 1) / 2 := by
    rw [hε, lowerChainStringLength_def]
    omega
  obtain ⟨y, hy⟩ :=
    exists_star_mul_gradedGram_mul_eq_diagonal_sign E (Nat.cast_pos.mpr D.prime_N.pos) hε'
  rw [map_natCast] at hy
  exact ⟨y, by rwa [lowerChainGram_map, lowerChainGram_def]⟩

end TauCeti.OneSidedBound.AdmissibleData

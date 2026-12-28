/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Minimum

/-!
# Inner products of minimal vectors of the Leech lattice

The Leech lattice has no vector of norm `2`, so the sum and the difference of two of its minimal
vectors, which are vectors of norm `4`, are zero or have norm at least `4`. This bounds the inner
product of two minimal vectors: it is `4` or `-4`, when the vectors are equal or opposite, or an
integer between `-2` and `2`.

## Main results

* `TauCeti.leechLattice_norm_add_of_mem_vectorsOfNorm_four`,
  `TauCeti.leechLattice_norm_sub_of_mem_vectorsOfNorm_four`: the sum and the difference of two
  minimal vectors `x` and `y` of the Leech lattice have norms `8 + 2 B(x, y)` and
  `8 - 2 B(x, y)`.
* `TauCeti.leechLattice_integralForm_eq_or_of_mem_vectorsOfNorm_four`: the inner product of two
  minimal vectors of the Leech lattice is `4`, `-4`, or between `-2` and `2`.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 10.
-/

public section

namespace TauCeti

open IntegralLattice

/-- The sum of two minimal vectors `x` and `y` of the Leech lattice has norm `8 + 2 B(x, y)`. -/
theorem leechLattice_norm_add_of_mem_vectorsOfNorm_four {x y : leechLattice}
    (hx : x ∈ leechLattice.vectorsOfNorm 4) (hy : y ∈ leechLattice.vectorsOfNorm 4) :
    leechLattice.norm ((x : Fin 24 → ℚ) + y) = 8 + 2 * (leechLattice.integralForm x y : ℚ) := by
  rw [mem_vectorsOfNorm] at hx hy
  rw [leechLattice.norm_add, hx, hy, integralForm_cast]
  ring

/-- The difference of two minimal vectors `x` and `y` of the Leech lattice has norm
`8 - 2 B(x, y)`. -/
theorem leechLattice_norm_sub_of_mem_vectorsOfNorm_four {x y : leechLattice}
    (hx : x ∈ leechLattice.vectorsOfNorm 4) (hy : y ∈ leechLattice.vectorsOfNorm 4) :
    leechLattice.norm ((x : Fin 24 → ℚ) - y) = 8 - 2 * (leechLattice.integralForm x y : ℚ) := by
  rw [mem_vectorsOfNorm] at hx hy
  rw [leechLattice.norm_sub, hx, hy, integralForm_cast]
  ring

/-- **The inner product of two minimal vectors of the Leech lattice** is `4`, `-4`, or an integer
between `-2` and `2`: the vectors `x - y` and `x + y` are zero or have norm at least `4`. -/
theorem leechLattice_integralForm_eq_or_of_mem_vectorsOfNorm_four {x y : leechLattice}
    (hx : x ∈ leechLattice.vectorsOfNorm 4) (hy : y ∈ leechLattice.vectorsOfNorm 4) :
    leechLattice.integralForm x y = 4 ∨ leechLattice.integralForm x y = -4 ∨
      (-2 ≤ leechLattice.integralForm x y ∧ leechLattice.integralForm x y ≤ 2) := by
  have hsub := leechLattice_norm_sub_of_mem_vectorsOfNorm_four hx hy
  have hadd := leechLattice_norm_add_of_mem_vectorsOfNorm_four hx hy
  have h1 : (leechLattice.integralForm x y : ℚ) = 4 ∨
      (leechLattice.integralForm x y : ℚ) ≤ 2 := by
    by_cases h : (x : Fin 24 → ℚ) - y = 0
    · rw [h, leechLattice.norm_zero] at hsub
      exact Or.inl (by linarith)
    · have := four_le_norm_leechLattice (sub_mem x.property y.property) h
      exact Or.inr (by linarith)
  have h2 : (leechLattice.integralForm x y : ℚ) = -4 ∨
      -2 ≤ (leechLattice.integralForm x y : ℚ) := by
    by_cases h : (x : Fin 24 → ℚ) + y = 0
    · rw [h, leechLattice.norm_zero] at hadd
      exact Or.inl (by linarith)
    · have := four_le_norm_leechLattice (add_mem x.property y.property) h
      exact Or.inr (by linarith)
  rcases h1 with h1 | h1
  · exact Or.inl (by exact_mod_cast h1)
  · rcases h2 with h2 | h2
    · exact Or.inr (Or.inl (by exact_mod_cast h2))
    · exact Or.inr (Or.inr ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩)

end TauCeti

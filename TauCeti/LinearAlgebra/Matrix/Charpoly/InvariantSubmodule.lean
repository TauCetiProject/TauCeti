/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Charpoly.Quotient
import Mathlib.Algebra.Star.Pi

/-!
# Matrices with an invariant subspace

Let `g` be a square matrix over a field `K` that preserves a subspace of `K^n` other than `⊥` and
`⊤`. Its characteristic polynomial, the product of those of `g` on the subspace and on the quotient
(`LinearMap.not_irreducible_charpoly_of_le_comap`), is not irreducible. This file applies this to
two kinds of subspaces.

If `g x = x ω` for square matrices `x ≠ 0` and `ω`, then `g` preserves the range of `x`. So if the
characteristic polynomial of `g` is irreducible, then `x` is invertible.

Let `J` be a nonzero matrix over a field `K` with involution, and `⟨x, y⟩ = xᴴ J y` the form it
defines on `K^n`. A nonzero subspace `W` on which this form vanishes is not all of `K^n`, since
`J ≠ 0`. So the characteristic polynomial of a matrix `g` with `g W ⊆ W` is not irreducible.

## Main results

* `Matrix.det_ne_zero_of_irreducible_charpoly_of_mul_eq_mul`: if `g` has irreducible characteristic
  polynomial and `g x = x ω` with `x ≠ 0`, then `x` is invertible.
* `Matrix.not_irreducible_charpoly_of_isotropic`: for a nonzero `J`, a matrix `g` with
  `g W ⊆ W` for a nonzero subspace `W` of `K^n` on which `⟨x, y⟩ = xᴴ J y` vanishes has a
  characteristic polynomial that is not irreducible.

## References

* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, file `Lib/Adelic/TraceFormula/IsotropicStabiliser.lean`
  (`New.IsIsotropicFrame.not_irreducible_charpoly`), for the statement.
-/

public section

namespace Matrix

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- If `g` has irreducible characteristic polynomial and `g x = x ω` for some nonzero matrix `x`,
then `x` is invertible: its range is stable under `g`. -/
theorem det_ne_zero_of_irreducible_charpoly_of_mul_eq_mul {g x ω : Matrix n n K}
    (hg : Irreducible g.charpoly) (hx : x ≠ 0) (h : g * x = x * ω) : x.det ≠ 0 := by
  have hle : LinearMap.range x.mulVecLin ≤ (LinearMap.range x.mulVecLin).comap g.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    exact ⟨ω *ᵥ v, by simp [mulVec_mulVec, h]⟩
  have hbot : LinearMap.range x.mulVecLin ≠ ⊥ := by
    rwa [ne_eq, LinearMap.range_eq_bot, ← mulVecLin_zero, mulVecLin_injective.eq_iff]
  have htop : LinearMap.range x.mulVecLin = ⊤ := by
    by_contra htop
    exact g.mulVecLin.not_irreducible_charpoly_of_le_comap hle hbot htop (by simpa using hg)
  rw [← det_mulVecLin]
  exact (LinearMap.isUnit_det _ ((LinearMap.isUnit_iff_range_eq_top _).2 htop)).ne_zero

variable [StarRing K]

/-- **A matrix keeping a nonzero isotropic subspace has a reducible characteristic polynomial.**
Let `J` be nonzero and `W` a nonzero subspace of `K^n` on which the form `⟨x, y⟩ = xᴴ J y`
vanishes. If `g W ⊆ W`, then the characteristic polynomial of `g` is not irreducible. Neither
`J` hermitian or invertible nor `g` unitary is needed. -/
theorem not_irreducible_charpoly_of_isotropic {J g : Matrix n n K} (hJ : J ≠ 0)
    {W : Submodule K (n → K)} (hbot : W ≠ ⊥)
    (hiso : ∀ x ∈ W, ∀ y ∈ W, star x ⬝ᵥ J *ᵥ y = 0) (hg : ∀ x ∈ W, g *ᵥ x ∈ W) :
    ¬ Irreducible g.charpoly := by
  rw [← charpoly_mulVecLin]
  refine LinearMap.not_irreducible_charpoly_of_le_comap _ (W := W) hg hbot fun htop ↦ hJ ?_
  ext a b
  simpa [← Pi.single_star, single_dotProduct, mulVec_single_one] using
    hiso (Pi.single a 1) (by simp [htop]) (Pi.single b 1) (by simp [htop])

end Matrix

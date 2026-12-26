/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.LinearAlgebra.Matrix.CharP

/-!
# Lifts of projective transformations of prime power order

Over a perfect commutative ring of exponential characteristic `p`, a lift of a projective
transformation killed by `p ^ n` is the sum of a scalar matrix and a matrix whose `p ^ n`-th
power vanishes. For two-dimensional representations over a perfect field of characteristic
`p`, the kernel of the nilpotent part supplies an eigenvector and hence a fixed point on the
projective line.
-/

public section

namespace Matrix.ProjGenLinGroup

/-- Over a perfect ring of exponential characteristic `p`, a lift of a projective
transformation killed by `p ^ n` differs from a scalar by a matrix with vanishing
`p ^ n`-th power. -/
theorem exists_sub_scalar_pow_pow_eq_zero_of_mk_pow_pow_eq_one
    {R m : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    {p n : ℕ} [ExpChar R p] [PerfectRing R p] {a : GL m R} (h : mk a ^ p ^ n = 1) :
    ∃ μ : R, ((a : Matrix m m R) - scalar m μ) ^ p ^ n = 0 := by
  rcases isEmpty_or_nonempty m with hm | hm
  · exact ⟨0, Subsingleton.elim _ _⟩
  rw [← map_pow, mk_eq_one, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at h
  obtain ⟨c, hc⟩ := h
  obtain ⟨μ, rfl⟩ := (iterateFrobeniusEquiv R p n).surjective c
  refine ⟨μ, ?_⟩
  rw [sub_pow_expChar_pow_of_commute p n (scalar_commute μ (Commute.all μ) _).symm,
    ← map_pow, ← iterateFrobeniusEquiv_def, hc, Units.val_pow_eq_pow_val, sub_self]

end Matrix.ProjGenLinGroup

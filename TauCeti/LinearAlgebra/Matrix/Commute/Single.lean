/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Commutation with the matrix units

For an element `x` of a noncommutative ring `R` and a matrix `M` over `R`, the relations
`x Mᵢⱼ - Mᵢⱼ x = δ_{b i} Mₐⱼ - δ_{j a} Mᵢb` say that `M` commutes with `x • 1 - E_ba`
(`Matrix.commute_scalar_sub_single_iff`). So they pass from `M` to its powers
(`Matrix.mul_pow_apply_sub_pow_apply_mul`). This is how a matrix unit `x = Eₐb` acts by commutators
on the powers of a matrix of generators of `gl n`.

A matrix commuting with every off-diagonal matrix unit is scalar
(`Matrix.mem_range_scalar_of_commute_single`). Over a reduced ring the only unipotent scalar matrix
is the identity, so a unipotent matrix commuting with every off-diagonal matrix unit is the
identity (`Matrix.eq_one_of_isNilpotent_sub_one_of_commute_single`).
-/

public section

namespace Matrix

section Ring

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R] {M : Matrix n n R} {x : R} {a b : n}

/-- A matrix `M` commutes with `x • 1 - E_ba` if and only if the commutators of `x` with the
entries of `M` are `δ_{b i} Mₐⱼ - δ_{j a} Mᵢb`. -/
theorem commute_scalar_sub_single_iff :
    Commute (scalar n x - single b a 1) M ↔
      ∀ i j, x * M i j - M i j * x = (if b = i then M a j else 0) - if j = a then M i b else 0 := by
  have h1 (i j : n) : (single b a (1 : R) * M : Matrix n n R) i j = if b = i then M a j else 0 := by
    simp [Matrix.mul_apply, single_apply, ite_and]
  have h2 (i j : n) : (M * single b a (1 : R) : Matrix n n R) i j = if j = a then M i b else 0 := by
    simp [Matrix.mul_apply, single_apply, ite_and, eq_comm]
  rw [commute_iff_eq, sub_mul, mul_sub, sub_eq_sub_iff_sub_eq_sub, ← Matrix.ext_iff]
  simp only [Matrix.sub_apply, h1, h2, scalar_apply, diagonal_mul, mul_diagonal]

/-- If the commutators of `x` with the entries of `M` are `δ_{b i} Mₐⱼ - δ_{j a} Mᵢb`, then the same
holds for every power of `M`. -/
theorem mul_pow_apply_sub_pow_apply_mul
    (h : ∀ i j, x * M i j - M i j * x = (if b = i then M a j else 0) - if j = a then M i b else 0)
    (r : ℕ) (i j : n) :
    x * (M ^ r) i j - (M ^ r) i j * x =
      (if b = i then (M ^ r) a j else 0) - if j = a then (M ^ r) i b else 0 :=
  commute_scalar_sub_single_iff.1 ((commute_scalar_sub_single_iff.2 h).pow_right r) i j

end Ring

section IsReduced

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R] [IsReduced R]

/-- A unipotent matrix over a reduced ring which commutes with every off-diagonal matrix unit is
the identity. -/
theorem eq_one_of_isNilpotent_sub_one_of_commute_single {M : Matrix n n R}
    (hM : IsNilpotent (M - 1)) (h : Pairwise fun i j ↦ Commute (single i j 1) M) : M = 1 := by
  obtain ⟨c, rfl⟩ := mem_range_scalar_of_commute_single h
  cases isEmpty_or_nonempty n
  · exact Subsingleton.elim _ _
  have hc : IsNilpotent (c - 1) := by
    rwa [← map_one (scalar n), ← map_sub, IsNilpotent.map_iff fun _ _ h ↦ scalar_inj.1 h] at hM
  rw [sub_eq_zero.1 hc.eq_zero, map_one]

end IsReduced

end Matrix

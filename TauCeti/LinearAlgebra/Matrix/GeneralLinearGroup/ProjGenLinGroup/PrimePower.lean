/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.CharP
import TauCeti.RingTheory.Perfect.Basic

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

/-- Over a perfect ring of exponential characteristic `p`, a two-dimensional
lift of a projective transformation killed by `p ^ n` has discriminant zero. -/
theorem discr_eq_zero_of_mk_pow_pow_eq_one {R : Type*} [CommRing R]
    {p n : ℕ} [ExpChar R p] [PerfectRing R p] {a : GL (Fin 2) R}
    (hn : mk a ^ p ^ n = 1) : a.val.discr = 0 := by
  obtain ⟨μ, hpow⟩ := exists_sub_scalar_pow_pow_eq_zero_of_mk_pow_pow_eq_one hn
  by_cases hp : p = 1
  · rw [hp, one_pow, pow_one, sub_eq_zero] at hpow
    rw [hpow]
    simp [discr_fin_two]
    ring
  have : IsReduced R := TauCeti.isReduced_of_perfectRing_of_ne_one hp
  have ht := (Matrix.isNilpotent_trace_of_isNilpotent ⟨_, hpow⟩).eq_zero
  have hd := congrArg Matrix.det hpow
  rw [det_pow, det_zero, pow_eq_zero_iff (expChar_pow_pos R p n).ne'] at hd
  simp [discr_fin_two, trace_fin_two, det_fin_two, scalar_apply] at ht hd ⊢
  grind

end Matrix.ProjGenLinGroup

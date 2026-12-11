/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Mirror
public import Mathlib.Algebra.Polynomial.RuleOfSigns
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Data.List.SignVariations

/-!
# Sign variations of reversed polynomials

The number of sign variations `Polynomial.signVariations p` of the coefficients of `p` does not
see the order in which the coefficients are read, nor zero coefficients at either end. So it is
unchanged by multiplication by a power of `X`, by the reversal `Polynomial.reverse`, by the
mirror `Polynomial.mirror`, and by the reflection `Polynomial.reflect N` at any bound `N` on the
degree.

On coefficient lists: multiplying by `X ^ k` appends `k` zeros to `Polynomial.coeffList`, and the
coefficients of `p`, read from the constant term upwards, are `natTrailingDegree p` zeros
followed by the coefficients of `p.reverse` from its leading term downwards.

Reflection is the substitution `x ↦ 1 / x` followed by clearing denominators, so these
statements say that `x ↦ 1 / x` keeps the number of sign variations. In Descartes' method on an
interval `[a, b]` it is what makes the count symmetric in `a` and `b` (Basu–Pollack–Roy,
*Algorithms in Real Algebraic Geometry*, §10.2).
-/

public section

namespace Polynomial

variable {R : Type*} [Semiring R]

/-- Multiplying a nonzero polynomial by `X ^ k` appends `k` zeros to its list of coefficients,
which runs from the leading coefficient down to the constant term. -/
theorem coeffList_mul_X_pow {p : R[X]} (hp : p ≠ 0) (k : ℕ) :
    (p * X ^ k).coeffList = p.coeffList ++ List.replicate k 0 := by
  have : Nontrivial R := nontrivial_iff.mp (nontrivial_of_ne p 0 hp)
  have hpk : p * X ^ k ≠ 0 := by
    rw [Ne, ← leadingCoeff_eq_zero, leadingCoeff_mul_X_pow, leadingCoeff_eq_zero]
    exact hp
  rw [coeffList_of_ne_zero hpk, coeffList_of_ne_zero hp, natDegree_mul_X_pow k hp]
  refine List.ext_getElem (by simp; omega) fun i h₁ h₂ ↦ ?_
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range,
    List.getElem_append, List.length_map, List.length_reverse, List.getElem_replicate,
    coeff_mul_X_pow']
  simp only [List.length_append, List.length_map, List.length_reverse, List.length_range,
    List.length_replicate] at h₁ h₂
  split_ifs with hk hi hi
  · congr 1
    omega
  · omega
  · omega
  · rfl

/-- Read from the constant term upwards, the coefficients of a nonzero polynomial `p` are
`natTrailingDegree p` zeros followed by the coefficients of `p.reverse` read from its leading
term downwards. -/
theorem reverse_coeffList {p : R[X]} (hp : p ≠ 0) :
    p.coeffList.reverse = List.replicate p.natTrailingDegree 0 ++ p.reverse.coeffList := by
  have hrev : p.reverse ≠ 0 := mt reverse_eq_zero.mp hp
  have ht : p.natTrailingDegree ≤ p.natDegree := natTrailingDegree_le_natDegree p
  rw [coeffList_of_ne_zero hp, coeffList_of_ne_zero hrev, reverse_natDegree]
  refine List.ext_getElem (by simp; omega) fun i h₁ h₂ ↦ ?_
  simp only [List.length_reverse, List.length_map, List.length_range] at h₁
  simp only [List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map,
    List.length_reverse, List.length_range, List.getElem_append, List.length_replicate,
    List.getElem_replicate, coeff_reverse]
  split_ifs with hi
  · exact coeff_eq_zero_of_lt_natTrailingDegree (by omega)
  · rw [revAt_le (by omega)]
    congr 1
    omega

section LinearOrder

variable [LinearOrder R]

/-- Multiplying by a power of `X` does not change the number of sign variations. -/
@[simp]
theorem signVariations_mul_X_pow (p : R[X]) (k : ℕ) :
    (p * X ^ k).signVariations = p.signVariations := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rw [signVariations, coeffList_mul_X_pow hp, List.signVariations_append_replicate_zero,
    signVariations]

/-- Multiplying by a power of `X` on the left does not change the number of sign variations. -/
@[simp]
theorem signVariations_X_pow_mul (p : R[X]) (k : ℕ) :
    (X ^ k * p).signVariations = p.signVariations := by
  rw [(commute_X_pow p k).eq, signVariations_mul_X_pow]

/-- Reversing the coefficients does not change the number of sign variations. -/
@[simp]
theorem signVariations_reverse (p : R[X]) : p.reverse.signVariations = p.signVariations := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rw [signVariations, signVariations, ← List.signVariations_reverse p.coeffList,
    reverse_coeffList hp, List.signVariations_append, List.signVariations_eq_zero_of_forall_eq_zero
      fun _ hx ↦ List.eq_of_mem_replicate hx,
    List.lastSign_eq_zero_iff.mpr fun _ hx ↦ List.eq_of_mem_replicate hx]
  simp

/-- The mirror of a polynomial has the same number of sign variations. -/
@[simp]
theorem signVariations_mirror (p : R[X]) : p.mirror.signVariations = p.signVariations := by
  rw [mirror, signVariations_mul_X_pow, signVariations_reverse]

/-- Reflection at a bound on the degree does not change the number of sign variations: the
substitution `x ↦ 1 / x` keeps the sign variations of `xᴺ p(1 / x)`. -/
theorem signVariations_reflect {p : R[X]} {N : ℕ} (hp : p.natDegree ≤ N) :
    (p.reflect N).signVariations = p.signVariations := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [reflect_add_eq_mul_X_pow le_rfl, signVariations_mul_X_pow, ← reverse,
    signVariations_reverse]

end LinearOrder

end Polynomial

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.BigOperators.Finset.Filter

/-!
# Cancelling a pair of generators of a matrix

Gaussian elimination cancels a pair of generators `p`, `q` whose entry `a = D p q` of a square
matrix `D` is a unit. Writing `D` in the block form `[[a, v], [w, N]]` with respect to the pair,
over any ring, the **Schur complement** `N - w a⁻¹ v` (`Matrix.cancelPair`) on the remaining
generators `{j // j ≠ p ∧ j ≠ q}` has entries `D j l - D j q * a⁻¹ * D p l`, the inverse being
`Ring.inverse`. It squares to zero when `D` does (`Matrix.cancelPair_mul_self_eq_zero`). The
matrix `Matrix.cancelPairInclusion D p q`, read by rows, sends each remaining generator `j` to
`j - D j q a⁻¹ p`; it intertwines the Schur complement with `D`
(`Matrix.cancelPair_mul_cancelPairInclusion`).

Read as differentials of complexes of free modules, these give the complex after the
cancellation and the comparison chain map to the complex of `D`; see
`TauCeti.Algebra.Homology.ModuleCat.GradedMatrix`.

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  209–244, §3, on cancelling a pair of generators.
-/

public section

noncomputable section

namespace Matrix

variable {ι R : Type*} [Ring R]

/-- **Cancelling a pair of generators.** The Schur complement `N - w a⁻¹ v` of the entry
`a = D p q` of a square matrix `D`, in the block form `[[a, v], [w, N]]` with respect to the pair
`(p, q)`: the matrix on the generators other than `p` and `q` with entries
`D j l - D j q * a⁻¹ * D p l`, the inverse being `Ring.inverse`. -/
def cancelPair (D : Matrix ι ι R) (p q : ι) :
    Matrix {j // j ≠ p ∧ j ≠ q} {j // j ≠ p ∧ j ≠ q} R :=
  of fun j l ↦ D j l - D j q * Ring.inverse (D p q) * D p l

/-- The entries of the Schur complement of `D p q`. -/
@[simp]
theorem cancelPair_apply (D : Matrix ι ι R) (p q : ι) (j l : {j // j ≠ p ∧ j ≠ q}) :
    D.cancelPair p q j l = D j l - D j q * Ring.inverse (D p q) * D p l :=
  (rfl)

variable [DecidableEq ι]

/-- The matrix comparing the Schur complement of `a = D p q` with `D`, read by rows: it sends each
generator `j` other than `p` and `q` to `j - D j q a⁻¹ p`. -/
def cancelPairInclusion (D : Matrix ι ι R) (p q : ι) : Matrix {j // j ≠ p ∧ j ≠ q} ι R :=
  of fun j k ↦ (if (j : ι) = k then 1 else 0) - if k = p then D j q * Ring.inverse (D p q) else 0

/-- The entries of the matrix comparing the Schur complement of `D p q` with `D`. -/
@[simp]
theorem cancelPairInclusion_apply (D : Matrix ι ι R) (p q : ι) (j : {j // j ≠ p ∧ j ≠ q})
    (k : ι) : D.cancelPairInclusion p q j k =
      (if (j : ι) = k then 1 else 0) - if k = p then D j q * Ring.inverse (D p q) else 0 :=
  (rfl)

variable [Fintype ι] {D : Matrix ι ι R} {p q : ι}

/-- **The Schur complement of a differential is a differential.** If `D * D = 0` and the entry
`D p q` is a unit, then the Schur complement of `D p q` squares to zero. -/
theorem cancelPair_mul_self_eq_zero (hDD : D * D = 0) (ha : IsUnit (D p q)) :
    D.cancelPair p q * D.cancelPair p q = 0 := by
  ext j l
  set u := Ring.inverse (D p q)
  have hu : D p q * u = 1 := Ring.mul_inverse_cancel _ ha
  have hu' : u * D p q = 1 := Ring.inverse_mul_cancel _ ha
  -- Each term is a function of the generator `m`, which vanishes at `p` and at `q`.
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simp only [cancelPair_apply]
  rw [Finset.sum_subtype_eq_sum_of_mem Finset.univ (fun _ _ ↦ Finset.mem_univ _)
    (fun m ↦ (D j m - D j q * u * D p m) * (D m l - D m q * u * D p l)) fun m _ hm ↦ by
      obtain rfl | rfl : m = p ∨ m = q := by tauto
      · rw [hu, one_mul, sub_self, mul_zero]
      · rw [mul_assoc (D j m), hu', mul_one, sub_self, zero_mul]]
  calc ∑ m, (D j m - D j q * u * D p m) * (D m l - D m q * u * D p l)
      = ∑ m, D j m * D m l - D j q * u * ∑ m, D p m * D m l - (∑ m, D j m * D m q) * u * D p l +
          D j q * u * (∑ m, D p m * D m q) * u * D p l := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by noncomm_ring
    _ = 0 := by simp [← Matrix.mul_apply, hDD]

/-- **The comparison with the Schur complement commutes with the differentials.** If `D * D = 0`
and the entry `D p q` is a unit, then `cancelPair D p q * Φ = Φ * D` for the matrix `Φ` sending
each remaining generator `j` to `j - D j q a⁻¹ p`. -/
theorem cancelPair_mul_cancelPairInclusion (hDD : D * D = 0) (ha : IsUnit (D p q)) :
    D.cancelPair p q * D.cancelPairInclusion p q = D.cancelPairInclusion p q * D := by
  ext j k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [cancelPair_apply, cancelPairInclusion_apply]
  set u := Ring.inverse (D p q)
  have hu : D p q * u = 1 := Ring.mul_inverse_cancel _ ha
  have hu' : u * D p q = 1 := Ring.inverse_mul_cancel _ ha
  -- Each term on the left is a function of the generator `m`, which vanishes at `p` and at `q`.
  rw [Finset.sum_subtype_eq_sum_of_mem Finset.univ (fun _ _ ↦ Finset.mem_univ _)
    (fun m ↦ (D j m - D j q * u * D p m) *
      ((if m = k then 1 else 0) - if k = p then D m q * u else 0)) fun m _ hm ↦ by
      obtain rfl | rfl : m = p ∨ m = q := by tauto
      · by_cases hk : k = m
        · subst hk; simp [hu]
        · simp [hk, Ne.symm hk]
      · rw [mul_assoc (D j m), hu', mul_one, sub_self, zero_mul]]
  -- The column `q` of `D * D` vanishes, so the correction by `D m q a⁻¹` contributes nothing.
  have hq : ∑ m, (D j m - D j q * u * D p m) * (if k = p then D m q * u else 0) = 0 := by
    split_ifs
    · rw [Finset.sum_congr rfl fun m _ ↦ (show (D j m - D j q * u * D p m) * (D m q * u) =
          D j m * D m q * u - D j q * u * (D p m * D m q) * u by noncomm_ring),
        Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      simp [← Matrix.mul_apply, hDD]
    · simp
  rw [Finset.sum_congr rfl fun m _ ↦ mul_sub _ _ _, Finset.sum_sub_distrib, hq, sub_zero]
  conv_rhs => rw [Finset.sum_congr rfl fun m _ ↦ sub_mul _ _ _, Finset.sum_sub_distrib]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Matrix

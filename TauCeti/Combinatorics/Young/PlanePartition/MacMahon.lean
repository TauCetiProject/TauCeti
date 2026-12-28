/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QInteger
public import TauCeti.Combinatorics.Young.PlanePartition.Box
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.PlanePartition

/-!
# MacMahon's box formula for plane partitions

The generating polynomial by size of the plane partitions with at most `a` rows, at most `b` columns
and no part larger than `c` is MacMahon's product
`∏_(i < a) ∏_(j < b) [i + j + c + 1]_q / [i + j + 1]_q`. Here it is stated with the denominators
cleared, over every commutative semiring. At `q = 1` the product counts the plane partitions in the
box: for `a = b = c = 2` there are `(3 · 4 · 4 · 5) / (1 · 2 · 2 · 3) = 20`.

The formula for the antitone maps `Fin a × Fin b → Fin (c + 1)` is
`TauCeti.sum_boxPlanePartition_mul_prod`, a principal specialization of the Schur polynomial of a
rectangle. The equivalence `TauCeti.PlanePartition.boxEquiv` carries it to plane partitions.

## Main results

* `TauCeti.PlanePartition.boxPoly_mul_prod`: MacMahon's box formula for the generating polynomial
  `TauCeti.PlanePartition.boxPoly`.
* `TauCeti.PlanePartition.card_isInBox_mul_prod`: the number of plane partitions in a box.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Section 7.21.
* D. M. Bressoud, *Proofs and Confirmations*, Chapter 3.
-/

public section

open Finset

namespace TauCeti

open QCrys

namespace PlanePartition

/-- **MacMahon's box formula for plane partitions.** The generating polynomial by size of the plane
partitions with at most `a` rows, at most `b` columns and no part larger than `c` satisfies
`(∑_π X ^ |π|) · ∏_(i < a) ∏_(j < b) [i + j + 1]_X = ∏_(i < a) ∏_(j < b) [i + j + c + 1]_X`,
where `[m]_X = 1 + X + ⋯ + X ^ (m - 1)` is the `q`-integer at `q = X`. -/
theorem boxPoly_mul_prod (R : Type*) [CommSemiring R] (a b c : ℕ) :
    boxPoly R a b c * ∏ i ∈ range a, ∏ j ∈ range b, qInteger Polynomial.X (i + j + 1) =
      ∏ i ∈ range a, ∏ j ∈ range b, qInteger Polynomial.X (i + j + c + 1) := by
  rw [boxPoly_eq_sum_boxPlanePartition, sum_boxPlanePartition_mul_prod]

/-- **The number of plane partitions in a box**: the number of plane partitions with at most `a`
rows, at most `b` columns and no part larger than `c`, times `∏_(i < a) ∏_(j < b) (i + j + 1)`, is
`∏_(i < a) ∏_(j < b) (i + j + c + 1)`. -/
theorem card_isInBox_mul_prod (a b c : ℕ) :
    Nat.card {π : PlanePartition // π.IsInBox a b c} *
        ∏ i ∈ range a, ∏ j ∈ range b, (i + j + 1) =
      ∏ i ∈ range a, ∏ j ∈ range b, (i + j + c + 1) := by
  rw [Nat.card_congr (boxEquiv a b c), Nat.card_eq_fintype_card, card_boxPlanePartition_mul_prod]

/-! The `2 × 2 × 2` box contains twenty plane partitions. -/

example : Nat.card {π : PlanePartition // π.IsInBox 2 2 2} = 20 := by
  have h := card_isInBox_mul_prod 2 2 2
  simp only [prod_range_succ, prod_range_zero] at h
  omega

end PlanePartition

end TauCeti

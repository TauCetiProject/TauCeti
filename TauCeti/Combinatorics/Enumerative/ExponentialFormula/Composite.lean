/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.LowerIntervalSum
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Block-product sums of a composite power series

The *exponential coefficients* of a power series `u` over a commutative ring are the elements
`m! [Xᵐ] u`. Weighting each block `B` of a set partition by the exponential coefficient of `u` of
index `#B`, and summing the products of these weights over the partitions of an `n`-element set into
`k` blocks, gives the value `B_{n,k}(u₁, u₂, …)` of the partial Bell polynomial at the exponential
coefficients of `u`. The infinite matrix `B(u)` with these entries is the *Bell matrix* of `u`, also
called its iteration matrix. The coefficient `u₀` does not occur, since blocks are nonempty.

This file proves that Bell matrices turn composition into the matrix product: if `g(0) = 0`, then
`B(f(g)) = B(g) B(f)`. Since the Bell matrix of `X` is the identity, the Bell matrix of the
compositional inverse of `g` is the inverse of the Bell matrix of `g`. Bell matrices are lower
triangular, so all the sums are finite. The entries are written out as sums over set partitions.

The Bell matrix of `u` is the matrix of lower-interval sums
(`TauCeti.PartitionIncidence.lowerIntervalSum`) of the sequence of incidence functions on the
partition lattices that is multiplicative with the exponential coefficients of `u`. By the formula
for the coefficients of a composite, the convolution of the sequences of `g` and of `f` is the
sequence of `f(g)`, and lower-interval sums turn convolution into the matrix product. No factorial
has to be inverted, so the result holds over every commutative ring.

## Main results

* `PowerSeries.sum_finpartition_prod_factorial_mul_coeff_subst`: the Bell matrix of a composite,
  `B_{n,k}(f(g)) = ∑ⱼ B_{n,j}(g) B_{j,k}(f)`.
* `PowerSeries.sum_finpartition_prod_factorial_mul_coeff_X`: the Bell matrix of `X` is the identity
  matrix.
* `PowerSeries.sum_finpartition_mul_finpartition_substInvOfIsUnit_right` and
  `PowerSeries.sum_finpartition_mul_finpartition_substInvOfIsUnit_left`: the Bell matrices of `g`
  and of its compositional inverse are inverse to each other.

## References

* L. Comtet, *Advanced Combinatorics*, Reidel, 1974, Theorem 3.7A, [7e], p. 145.
* J. Pitman, *Combinatorial Stochastic Processes*, Lecture Notes in Mathematics 1875, Springer,
  2006, Exercise 1.2.4, p. 19.
-/

public section

open Finset
open scoped Nat

namespace PowerSeries

variable {R α : Type*} [DecidableEq α]

section CommRing

variable [CommRing R]

/-- **The Bell matrix of a composite** (Comtet, Theorem 3.7A). Over a commutative ring, let `g` be a
power series with `g(0) = 0`. Then the sum, over the partitions of a finite set `s` into `k` blocks,
of the products of the exponential coefficients `(#B)! [X^#B] f(g)` over the blocks `B` is
`∑ⱼ B_{#s,j}(g) B_{j,k}(f)`, where `B_{n,k}(u)` denotes the same sum for the series `u` over the
partitions of an `n`-element set, the value of the partial Bell polynomial at the exponential
coefficients of `u`. In matrix form, `B(f(g)) = B(g) B(f)`. -/
theorem sum_finpartition_prod_factorial_mul_coeff_subst (f : R⟦X⟧) {g : R⟦X⟧}
    (hg : constantCoeff g = 0) (s : Finset α) (k : ℕ) :
    ∑ P : Finpartition s with #P.parts = k, ∏ B ∈ P.parts, ((#B)! : R) * coeff #B (f.subst g) =
      ∑ j ∈ range (#s + 1),
        (∑ P : Finpartition s with #P.parts = j, ∏ B ∈ P.parts, ((#B)! : R) * coeff #B g) *
          ∑ Q : Finpartition (univ : Finset (Fin j)) with #Q.parts = k,
            ∏ B ∈ Q.parts, ((#B)! : R) * coeff #B f := by
  obtain ⟨F, hF, -⟩ :=
    TauCeti.PartitionIncidence.existsUnique_isMultiplicativeWith fun m => (m ! : R) * coeff m g
  obtain ⟨G, hG, -⟩ :=
    TauCeti.PartitionIncidence.existsUnique_isMultiplicativeWith fun m => (m ! : R) * coeff m f
  -- The convolution `F * G` is the multiplicative sequence of the composite `f(g)`.
  have hFG : (F * G).IsMultiplicativeWith fun m => (m ! : R) * coeff m (f.subst g) := by
    refine (hF.mul hG).isMultiplicativeWith_iff.2 fun n _ => ?_
    rw [factorial_mul_coeff_subst_eq_sum_finpartition f hg,
      sum_finpartition_eq_sum_range_card_parts, card_fin]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun P hP => by rw [(mem_filter.1 hP).2]
  simp_rw [hFG.sum_finpartition_prod_eq_lowerIntervalSum,
    hF.sum_finpartition_prod_eq_lowerIntervalSum, hG.sum_finpartition_prod_eq_lowerIntervalSum,
    TauCeti.PartitionIncidence.lowerIntervalSum_mul F hG.isMultiplicative, card_fin]

end CommRing

/-- **The Bell matrix of `X` is the identity.** The sum, over the partitions of a finite set `s`
into `k` blocks, of the products of the exponential coefficients of `X` at the block sizes is `1` if
`#s = k` and `0` otherwise: only the partition into singletons contributes. -/
theorem sum_finpartition_prod_factorial_mul_coeff_X [CommSemiring R] (s : Finset α) (k : ℕ) :
    ∑ P : Finpartition s with #P.parts = k,
      ∏ B ∈ P.parts, ((#B)! : R) * coeff #B (X : R⟦X⟧) = if #s = k then 1 else 0 := by
  have h : (1 : TauCeti.PartitionIncidence R).IsMultiplicativeWith fun m =>
      (m ! : R) * coeff m (X : R⟦X⟧) :=
    TauCeti.PartitionIncidence.isMultiplicativeWith_one.isMultiplicativeWith_iff.2 fun n _ => by
      rw [coeff_X, mul_ite, mul_one, mul_zero]
      split_ifs with hn <;> simp [hn]
  rw [h.sum_finpartition_prod_eq_lowerIntervalSum, TauCeti.PartitionIncidence.lowerIntervalSum_one]

section CommRing

variable [CommRing R]

/-- **The Bell matrix of the compositional inverse**, as a right inverse. If `g(0) = 0` and `g'(0)`
is a unit, then `B(g) B(h)` is the identity matrix, where `h` is the compositional inverse of `g`
and `B(u)` is the matrix of the block-product sums of the exponential coefficients of `u`. -/
theorem sum_finpartition_mul_finpartition_substInvOfIsUnit_right {g : R⟦X⟧}
    (hg : constantCoeff g = 0) (hg' : IsUnit (coeff 1 g)) (s : Finset α) (k : ℕ) :
    ∑ j ∈ range (#s + 1),
      (∑ P : Finpartition s with #P.parts = j, ∏ B ∈ P.parts, ((#B)! : R) * coeff #B g) *
        ∑ Q : Finpartition (univ : Finset (Fin j)) with #Q.parts = k,
          ∏ B ∈ Q.parts, ((#B)! : R) * coeff #B (g.substInvOfIsUnit hg') =
      if #s = k then 1 else 0 := by
  rw [← sum_finpartition_prod_factorial_mul_coeff_subst _ hg, subst_substInvOfIsUnit_left _ hg,
    sum_finpartition_prod_factorial_mul_coeff_X]

/-- **The Bell matrix of the compositional inverse**, as a left inverse. If `g(0) = 0` and `g'(0)`
is a unit, then `B(h) B(g)` is the identity matrix, where `h` is the compositional inverse of `g`
and `B(u)` is the matrix of the block-product sums of the exponential coefficients of `u`. -/
theorem sum_finpartition_mul_finpartition_substInvOfIsUnit_left {g : R⟦X⟧}
    (hg : constantCoeff g = 0) (hg' : IsUnit (coeff 1 g)) (s : Finset α) (k : ℕ) :
    ∑ j ∈ range (#s + 1),
      (∑ P : Finpartition s with #P.parts = j,
        ∏ B ∈ P.parts, ((#B)! : R) * coeff #B (g.substInvOfIsUnit hg')) *
        ∑ Q : Finpartition (univ : Finset (Fin j)) with #Q.parts = k,
          ∏ B ∈ Q.parts, ((#B)! : R) * coeff #B g =
      if #s = k then 1 else 0 := by
  rw [← sum_finpartition_prod_factorial_mul_coeff_subst _ (constantCoeff_substInvOfIsUnit _ hg'),
    subst_substInvOfIsUnit_right _ hg, sum_finpartition_prod_factorial_mul_coeff_X]

end CommRing

end PowerSeries

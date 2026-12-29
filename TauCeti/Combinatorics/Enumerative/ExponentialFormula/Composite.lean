/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula.BellPolynomial.Basic
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.LowerIntervalSum
import TauCeti.RingTheory.PowerSeries.Subst.Inv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Bell matrices of composite power series

The *exponential coefficients* of a power series `u` are the elements `m! [Xᵐ] u`. The infinite
matrix `B(u)` whose `(n, k)` entry is the value `B_{n,k}(u₁, u₂, …)` of the partial Bell polynomial
`MvPolynomial.partialBell` at the exponential coefficients of `u` is the *Bell matrix* of `u`, also
called its iteration matrix. The constant coefficient of `u` does not occur in it.

This file proves that Bell matrices turn composition into the matrix product: over a commutative
ring, if `g(0) = 0`, then `B(f(g)) = B(g) B(f)`. Since the Bell matrix of `X` is the identity, the
Bell matrix of the compositional inverse of `g` is the inverse of the Bell matrix of `g`. Bell
matrices are lower triangular, so all the sums are finite. The Bell matrix of `g` and Mathlib's
`PowerSeries.substInvOfIsUnit` both ignore the constant coefficient of `g`, so the statements on
inverse matrices do not require `g(0) = 0`; in general they concern the compositional inverse of
`g - g(0)`.

The Bell matrix of `u` is the matrix of lower-interval sums
(`TauCeti.PartitionIncidence.lowerIntervalSum`) of the sequence of incidence functions on the
partition lattices that is multiplicative with the exponential coefficients of `u`. By the formula
for the coefficients of a composite, the convolution of the sequences of `g` and of `f` is the
sequence of `f(g)`, and lower-interval sums turn convolution into the matrix product. No factorial
has to be inverted, so the result holds over every commutative ring.

## Main results

* `PowerSeries.eval_partialBell_subst`: the Bell matrix of a composite,
  `B_{n,k}(f(g)) = ∑ⱼ B_{n,j}(g) B_{j,k}(f)`.
* `PowerSeries.eval_partialBell_X`: the Bell matrix of `X` is the identity matrix.
* `PowerSeries.eval_partialBell_add_C`: the Bell matrix ignores the constant coefficient.
* `PowerSeries.sum_eval_partialBell_mul_substInvOfIsUnit_right` and
  `PowerSeries.sum_eval_partialBell_mul_substInvOfIsUnit_left`: the Bell matrices of `g` and of its
  compositional inverse are inverse to each other.

## References

* L. Comtet, *Advanced Combinatorics*, Reidel, 1974, Theorem 3.7A, [7e], p. 145.
* J. Pitman, *Combinatorial Stochastic Processes*, Lecture Notes in Mathematics 1875, Springer,
  2006, Exercise 1.2.4, p. 19.
-/

public section

open Finset MvPolynomial
open scoped Nat

namespace PowerSeries

variable {R : Type*}

section CommRing

variable [CommRing R]

/-- **The Bell matrix of a composite** (Comtet, Theorem 3.7A). Over a commutative ring, let `g` be a
power series with `g(0) = 0`. Then `B_{n,k}(f(g)) = ∑ⱼ B_{n,j}(g) B_{j,k}(f)`, where `B_{n,k}(u)`
denotes the value of the partial Bell polynomial at the exponential coefficients `m! [Xᵐ] u` of `u`.
In matrix form, `B(f(g)) = B(g) B(f)`. -/
theorem eval_partialBell_subst (f : R⟦X⟧) {g : R⟦X⟧} (hg : constantCoeff g = 0) (n k : ℕ) :
    eval (fun m => (m ! : R) * coeff m (f.subst g)) (partialBell R n k) =
      ∑ j ∈ range (n + 1), eval (fun m => (m ! : R) * coeff m g) (partialBell R n j) *
        eval (fun m => (m ! : R) * coeff m f) (partialBell R j k) := by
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
  simp_rw [← hFG.lowerIntervalSum_eq_eval_partialBell, ← hF.lowerIntervalSum_eq_eval_partialBell,
    ← hG.lowerIntervalSum_eq_eval_partialBell,
    TauCeti.PartitionIncidence.lowerIntervalSum_mul F hG.isMultiplicative]

end CommRing

/-- **The Bell matrix of `X` is the identity.** The value of the partial Bell polynomial `B_{n,k}`
at the exponential coefficients of `X` is `1` if `n = k` and `0` otherwise. -/
@[simp]
theorem eval_partialBell_X [CommSemiring R] (n k : ℕ) :
    eval (fun m => (m ! : R) * coeff m (X : R⟦X⟧)) (partialBell R n k) =
      if n = k then 1 else 0 := by
  have h : (1 : TauCeti.PartitionIncidence R).IsMultiplicativeWith fun m =>
      (m ! : R) * coeff m (X : R⟦X⟧) :=
    TauCeti.PartitionIncidence.isMultiplicativeWith_one.isMultiplicativeWith_iff.2 fun n _ => by
      rw [coeff_X, mul_ite, mul_one, mul_zero]
      split_ifs with hn <;> simp [hn]
  rw [← h.lowerIntervalSum_eq_eval_partialBell, TauCeti.PartitionIncidence.lowerIntervalSum_one]

/-- The Bell matrix of a power series does not depend on its constant coefficient. -/
theorem eval_partialBell_add_C [CommSemiring R] (u : R⟦X⟧) (c : R) (n k : ℕ) :
    eval (fun m => (m ! : R) * coeff m (u + C c)) (partialBell R n k) =
      eval (fun m => (m ! : R) * coeff m u) (partialBell R n k) :=
  eval_partialBell_congr R n k fun m hm => by
    rw [map_add, coeff_C_of_ne_zero (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hm).1), add_zero]

section CommRing

variable [CommRing R]

/-- **The Bell matrix of the compositional inverse**, as a right inverse. If `g'(0)` is a unit, then
`B(g) B(h)` is the identity matrix, where `h` is the compositional inverse of `g - g(0)` and `B(u)`
is the matrix of the values of the partial Bell polynomials at the exponential coefficients of
`u`. -/
theorem sum_eval_partialBell_mul_substInvOfIsUnit_right {g : R⟦X⟧}
    (hg' : IsUnit (coeff 1 g)) (n k : ℕ) :
    ∑ j ∈ range (n + 1), eval (fun m => (m ! : R) * coeff m g) (partialBell R n j) *
      eval (fun m => (m ! : R) * coeff m (g.substInvOfIsUnit hg')) (partialBell R j k) =
      if n = k then 1 else 0 := by
  obtain ⟨u, hu, c, rfl⟩ : ∃ u : R⟦X⟧, constantCoeff u = 0 ∧ ∃ c, g = u + C c :=
    ⟨g - C (constantCoeff g), by simp, constantCoeff g, by simp⟩
  simp only [eval_partialBell_add_C, substInvOfIsUnit_add_C]
  rw [← eval_partialBell_subst _ hu, subst_substInvOfIsUnit_left _ hu, eval_partialBell_X]

/-- **The Bell matrix of the compositional inverse**, as a left inverse. If `g'(0)` is a unit, then
`B(h) B(g)` is the identity matrix, where `h` is the compositional inverse of `g - g(0)` and `B(u)`
is the matrix of the values of the partial Bell polynomials at the exponential coefficients of
`u`. -/
theorem sum_eval_partialBell_mul_substInvOfIsUnit_left {g : R⟦X⟧}
    (hg' : IsUnit (coeff 1 g)) (n k : ℕ) :
    ∑ j ∈ range (n + 1),
      eval (fun m => (m ! : R) * coeff m (g.substInvOfIsUnit hg')) (partialBell R n j) *
        eval (fun m => (m ! : R) * coeff m g) (partialBell R j k) =
      if n = k then 1 else 0 := by
  obtain ⟨u, hu, c, rfl⟩ : ∃ u : R⟦X⟧, constantCoeff u = 0 ∧ ∃ c, g = u + C c :=
    ⟨g - C (constantCoeff g), by simp, constantCoeff g, by simp⟩
  simp only [eval_partialBell_add_C, substInvOfIsUnit_add_C]
  rw [← eval_partialBell_subst _ (constantCoeff_substInvOfIsUnit _ _),
    subst_substInvOfIsUnit_right _ hu, eval_partialBell_X]

end CommRing

end PowerSeries

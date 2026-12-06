/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Combinatorics.Enumerative.Partition.WeightedGenFun

/-!
# Weighted vector partitions

A vector partition is a triple `(λ, μ, ν)` of native partitions of prescribed total size, with
`λ` having distinct parts. It has sign `(-1) ^ |λ|` and vector crank `|μ| - |ν|`, where `| · |`
counts parts. Swapping the last two components negates the crank and preserves the sign.

The Laurent-coefficient series of these signed counts equals the Euler product for the first
component divided by the two positive q-Pochhammer products with weights `z` and `z⁻¹`.
The coefficient identity is the convolution of the three native weighted partition series.

## References

* G. E. Andrews and F. G. Garvan, *Dyson's crank of a partition*, Bull. Amer. Math. Soc. 18
  (1988), 167–171, (1.4)–(1.11).
-/

public section

open Finset LaurentPolynomial PowerSeries
open TauCeti (formalQPochhammerTail constantCoeff_formalQPochhammerTail)

namespace Nat

/-- A vector partition of `n` has three component partitions totaling `n`, the first of which
has distinct parts. -/
structure VectorPartition (n : ℕ) where
  /-- The size of the first component. -/
  firstSize : ℕ
  /-- The size of the second component. -/
  secondSize : ℕ
  /-- The size of the third component. -/
  thirdSize : ℕ
  /-- The sum of the three sizes equals the total size. -/
  size_eq : firstSize + secondSize + thirdSize = n
  /-- The first component partition. -/
  first : firstSize.Partition
  /-- The second component partition. -/
  second : secondSize.Partition
  /-- The third component partition. -/
  third : thirdSize.Partition
  /-- The first component has no repeated parts. -/
  nodup_first_parts : first.parts.Nodup

namespace VectorPartition

variable {n : ℕ}

private abbrev VectorPartitionIndex (n : ℕ) :=
  Σ ab : ↥(antidiagonal n),
    (Σ ij : ↥(antidiagonal ab.val.1),
      ↥(Partition.distincts ij.val.1) × ij.val.2.Partition) × ab.val.2.Partition

private def vectorPartitionIndexEquiv (n : ℕ) : VectorPartition n ≃ VectorPartitionIndex n where
  toFun p :=
    ⟨⟨(p.firstSize + p.secondSize, p.thirdSize), mem_antidiagonal.2 p.size_eq⟩,
      ⟨⟨(p.firstSize, p.secondSize), mem_antidiagonal.2 rfl⟩,
        ⟨p.first, mem_filter.2 ⟨mem_univ _, p.nodup_first_parts⟩⟩, p.second⟩, p.third⟩
  invFun p :=
    ⟨p.2.1.1.val.1, p.2.1.1.val.2, p.1.val.2,
      ((mem_antidiagonal.1 p.2.1.1.property).symm ▸ mem_antidiagonal.1 p.1.property),
      p.2.1.2.1.val, p.2.1.2.2, p.2.2, (mem_filter.1 p.2.1.2.1.property).2⟩
  left_inv p := by cases p; rfl
  right_inv := by
    rintro ⟨⟨⟨a, k⟩, ha⟩, ⟨⟨⟨i, j⟩, hab⟩, p, q⟩, r⟩
    have h : i + j = a := mem_antidiagonal.1 hab
    subst a
    rfl

@[no_expose] instance (n : ℕ) : Fintype (VectorPartition n) :=
  Fintype.ofEquiv _ (vectorPartitionIndexEquiv n).symm

/-- The involution which interchanges the two unrestricted components of a vector partition. -/
def swap : Equiv.Perm (VectorPartition n) :=
  Function.Involutive.toPerm
    (fun p ↦ ⟨p.firstSize, p.thirdSize, p.secondSize,
      by rw [add_right_comm, p.size_eq], p.first, p.third, p.second, p.nodup_first_parts⟩)
    (fun p ↦ by cases p; rfl)

theorem swap_apply (p : VectorPartition n) :
    swap p = ⟨p.firstSize, p.thirdSize, p.secondSize,
      by rw [add_right_comm, p.size_eq], p.first, p.third, p.second, p.nodup_first_parts⟩ := by
  rfl

@[simp]
theorem swap_swap (p : VectorPartition n) : swap (swap p) = p :=
  swap.left_inv p

/-- The sign of a vector partition is `(-1)` to the number of parts of its first component. -/
def weight (p : VectorPartition n) : ℤ := (-1) ^ p.first.parts.card

theorem weight_def (p : VectorPartition n) : p.weight = (-1) ^ p.first.parts.card := by rfl

/-- The vector crank is the number of parts of the second component minus that of the third. -/
def statistic (p : VectorPartition n) : ℤ := (p.second.parts.card : ℤ) - p.third.parts.card

theorem statistic_def (p : VectorPartition n) :
    p.statistic = (p.second.parts.card : ℤ) - p.third.parts.card := by rfl

@[simp]
theorem weight_swap (p : VectorPartition n) : (swap p).weight = p.weight := by rfl

@[simp]
theorem statistic_swap (p : VectorPartition n) : (swap p).statistic = -p.statistic := by
  rw [swap_apply, statistic_def, statistic_def]
  exact (neg_sub _ _).symm

instance : Unique (VectorPartition 0) where
  default := ⟨0, 0, 0, rfl, default, default, default, by simp⟩
  uniq := by
    rintro ⟨a, b, c, h, p, q, r, hp⟩
    obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := by omega
    have hp₀ : p = default := Subsingleton.elim _ _
    have hq₀ : q = default := Subsingleton.elim _ _
    have hr₀ : r = default := Subsingleton.elim _ _
    subst p q r
    rfl

@[simp]
theorem weight_zero (p : VectorPartition 0) : p.weight = 1 := by
  rcases p with ⟨a, b, c, h, p, q, r, hp⟩
  have ha : a = 0 := by omega
  subst a
  simp [weight]

@[simp]
theorem statistic_zero (p : VectorPartition 0) : p.statistic = 0 := by
  rcases p with ⟨a, b, c, h, p, q, r, hp⟩
  obtain ⟨rfl, rfl⟩ : b = 0 ∧ c = 0 := by omega
  simp [statistic]

/-- The formal power series of all signed vector-crank counts. Its coefficients are Laurent
polynomials in the crank variable. -/
noncomputable def genFun (R : Type*) [Ring R] : PowerSeries R[T;T⁻¹] :=
  PowerSeries.mk fun n ↦
    ∑ p : VectorPartition n, LaurentPolynomial.C (p.weight : R) * T p.statistic

/-- The coefficient of degree `n` is the weighted Laurent sum over all vector partitions of `n`. -/
theorem coeff_genFun {R : Type*} [Ring R] (n : ℕ) :
    coeff n (genFun R) =
      ∑ p : VectorPartition n, LaurentPolynomial.C (p.weight : R) * T p.statistic :=
  coeff_mk _ _

/-- The unique empty triple contributes the constant polynomial one. -/
theorem coeff_zero_genFun {R : Type*} [Ring R] : coeff 0 (genFun R) = 1 := by
  simp [coeff_genFun, T_zero]

/-- The three factors of the vector series count the three component partitions. -/
theorem genFun_eq_mul {R : Type*} [Ring R] :
    genFun R = Partition.distinctPartGenFun (-1 : R[T;T⁻¹]) *
      Partition.partCountGenFun (T 1 : R[T;T⁻¹]) *
      Partition.partCountGenFun (T (-1) : R[T;T⁻¹]) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_genFun, coeff_mul]
  simp_rw [coeff_mul, Partition.coeff_distinctPartGenFun, Partition.coeff_partCountGenFun,
    sum_mul, mul_sum]
  let e := vectorPartitionIndexEquiv n
  have reindex := (e.sum_comp fun x ↦ LaurentPolynomial.C ((e.symm x).weight : R) *
    T (e.symm x).statistic)
  simp only [e.symm_apply_apply] at reindex
  rw [reindex]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, e, vectorPartitionIndexEquiv,
    Equiv.coe_fn_symm_mk, weight_def, statistic_def, Finset.sum_mul]
  rw [← sum_coe_sort (M := R[T;T⁻¹]) (antidiagonal n)]
  refine Fintype.sum_congr _ _ fun ab ↦ ?_
  rw [← sum_coe_sort (M := R[T;T⁻¹]) (antidiagonal ab.val.1)]
  refine Fintype.sum_congr _ _ fun ij ↦ ?_
  rw [← sum_coe_sort (M := R[T;T⁻¹]) (Partition.distincts ij.val.1)]
  refine Fintype.sum_congr _ _ fun p ↦ ?_
  rw [Finset.sum_comm]
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, map_pow, map_neg, map_one, T_pow,
    mul_neg, mul_one, sub_eq_add_neg, T_add, mul_assoc]

/-- The signed vector crank series is invariant under inversion of the Laurent variable. -/
theorem invert_coeff_genFun {R : Type*} [CommRing R] (n : ℕ) :
    invert (coeff n (genFun R)) = coeff n (genFun R) := by
  rw [coeff_genFun, map_sum]
  simpa only [map_mul, invert_C, invert_T, weight_swap, statistic_swap] using
    Equiv.sum_comp swap fun p : VectorPartition n ↦
      LaurentPolynomial.C (p.weight : R) * T p.statistic

/-- The coefficient of `X` records the three ways to place a singleton. -/
theorem coeff_one_genFun {R : Type*} [Ring R] :
    coeff 1 (genFun R) = T 1 + T (-1) - 1 := by
  rw [genFun_eq_mul, coeff_mul]
  simp_rw [coeff_mul, Partition.coeff_distinctPartGenFun, Partition.coeff_partCountGenFun]
  simp [Finset.Nat.antidiagonal_succ, Partition.distincts, sub_eq_add_neg, add_assoc,
    add_left_comm]

/-- The vector partition product is Euler's positive tail divided by the positive tails
with Laurent weights `z` and `z⁻¹`; the denominator has constant coefficient one. -/
theorem genFun_eq_formalQPochhammerTail_mul_invOfUnit {R : Type*} [CommRing R] :
    genFun R = formalQPochhammerTail (1 : R[T;T⁻¹]) *
      (formalQPochhammerTail (T 1 : R[T;T⁻¹]) *
        formalQPochhammerTail (T (-1) : R[T;T⁻¹])).invOfUnit 1 := by
  rw [genFun_eq_mul, Partition.distinctPartGenFun_eq_formalQPochhammerTail, neg_neg, mul_assoc]
  congr 1
  refine left_inv_eq_right_inv ?_
    (mul_invOfUnit _ _ (by simp [constantCoeff_formalQPochhammerTail]))
  rw [mul_mul_mul_comm, Partition.partCountGenFun_mul_formalQPochhammerTail,
    Partition.partCountGenFun_mul_formalQPochhammerTail, one_mul]

end VectorPartition
end Nat

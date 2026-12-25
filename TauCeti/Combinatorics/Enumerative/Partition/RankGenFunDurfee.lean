/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.RankCrank
public import TauCeti.Combinatorics.Enumerative.Partition.BoundedGenFun
import TauCeti.Combinatorics.Enumerative.Partition.DurfeeGenFun

/-!
# The Durfee-square formula for Dyson's rank generating series

After removing the Durfee square, transpose the piece to its right. Both resulting partitions have
parts bounded by the side length of the square. The difference between their numbers of parts is
the original rank. This gives
`∑_{d ≥ 0} X^(d²) / ((z X; X)_d (z⁻¹ X; X)_d)` for the rank generating series.

See [Garvan (1988), §7, equations (7.2)–(7.3)][Garvan1988] for the formula and
its Durfee-square proof, and [Zagier (2009), §7][Zagier2009] for the rank series.

The statement is the `m = 1` case of the Apache-2.0 AxiomMath HigherDyson3
[series definition](https://github.com/AxiomMath/HigherDyson3/blob/1ac34d8d93279abed3204f7a63e87d8236599346/HigherDyson3/Definitions.lean#L90-L94)
and [weighted counting theorem](https://github.com/AxiomMath/HigherDyson3/blob/1ac34d8d93279abed3204f7a63e87d8236599346/HigherDyson3/Dyson/CombinatorialGenSeries.lean#L33-L66).
The proof uses the sum over the partitions with a given Durfee square
(`Nat.Partition.sum_filter_durfeeSize_eq`) and weighted bounded partition series.

[Garvan1988]: https://doi.org/10.1090/S0002-9947-1988-0920146-8
[Zagier2009]: https://numdam.org/item/AST_2009__326__143_0/
-/

public section

open Finset LaurentPolynomial PowerSeries
open TauCeti (qPochhammer)

namespace Nat.Partition

/-- The coefficient of the rank series splits over the Durfee-square size. The two bounded
partitions carry weights `z` and `z⁻¹` per part, respectively. -/
theorem coeff_rankGenFun_eq_sum_boundedPartGenFun {R : Type*} [Semiring R] (n : ℕ) :
    coeff n (rankGenFun R) =
      ∑ d ∈ range (n + 1),
        coeff n (X ^ (d ^ 2) * (boundedPartGenFun (T 1 : R[T;T⁻¹]) d *
          boundedPartGenFun (T (-1) : R[T;T⁻¹]) d)) := by
  simp only [coeff_rankGenFun, sum_eq_sum_range_durfeeSize, rank_def]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [sum_filter_durfeeSize_eq n d fun r l ↦ (T ((r : ℤ) - l) : R[T;T⁻¹]), coeff_X_pow_mul']
  by_cases hd : d ^ 2 ≤ n
  · simp only [ite_eq_left hd, coeff_mul, coeff_boundedPartGenFun]
    refine sum_congr rfl fun k _ ↦ ?_
    simp_rw [sum_mul, mul_sum, T_pow, mul_neg, mul_one, ← T_add, sub_eq_add_neg]
    push_cast
    ring_nf
  · simp only [ite_eq_right hd]

/-- Dyson's rank generating series in degree `n` is the sum of the contributions from Durfee
squares of side `d`. Only `d² ≤ n` can contribute. -/
theorem coeff_rankGenFun_eq_durfee {R : Type*} [CommRing R] (n : ℕ) :
    coeff n (rankGenFun R) =
      ∑ d ∈ range (n + 1),
        coeff n (X ^ (d ^ 2) *
          ((qPochhammer (PowerSeries.C (T 1 : R[T;T⁻¹]) * X) X d).invOfUnit 1 *
            (qPochhammer (PowerSeries.C (T (-1) : R[T;T⁻¹]) * X) X d).invOfUnit 1)) := by
  simp only [coeff_rankGenFun_eq_sum_boundedPartGenFun,
    boundedPartGenFun_eq_invOfUnit_qPochhammer]

/-- Dyson's rank generating series is the formal Durfee-square sum. The finite prefix in
each coefficient gives its meaning over every commutative ring without a topology. -/
theorem rankGenFun_eq_durfee (R : Type*) [CommRing R] :
    rankGenFun R = PowerSeries.mk fun n ↦
      ∑ d ∈ range (n + 1),
        coeff n (X ^ (d ^ 2) *
          ((qPochhammer (PowerSeries.C (T 1 : R[T;T⁻¹]) * X) X d).invOfUnit 1 *
            (qPochhammer (PowerSeries.C (T (-1) : R[T;T⁻¹]) * X) X d).invOfUnit 1)) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_mk, coeff_rankGenFun_eq_durfee]

end Nat.Partition

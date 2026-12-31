/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Young.PlanePartition.GeneratingFunction
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Combinatorics.Enumerative.CombinatorialClass.Basic
import TauCeti.Combinatorics.Young.PlanePartition.Symmetric.Merge
import TauCeti.Data.Finset.NatAntidiagonal
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.ReverseTableau
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Littlewood
import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# The generating functions of symmetric plane partitions

Let `|π|` be the size and `tr π` the trace of a plane partition `π`. The symmetric plane partitions
with at most `r` rows have the generating function

`∑_π q^(tr π) x^|π| = ∏_(i < r) (1 - q x^(2i + 1))⁻¹ · ∏_(i < j < r) (1 - q² x^(2(i + j + 1)))⁻¹`.

It is proved over every commutative ring `R`, with the denominators cleared, as an identity between
power series in `x` over `R[q]`: the trace of a plane partition is at most its size, so the
coefficients are polynomials in `q`.

A symmetric plane partition of trace `k` with at most `r` rows is the merge with itself of a unique
reverse semistandard tableau `P` with entries below `r`, whose shape is a partition of `k`
(`TauCeti.BoundedReverseSSYT.mergeSelfEquivOfTrace`), and its size is `2 |P| + k`. So the symmetric
plane partitions of trace `k` have the generating function `∑_(μ ⊢ k) s_μ(x, x³, …, x^(2r - 1))` by
size, and the sum over `k` is given by Littlewood's identity for the sum of all Schur polynomials.

At `q = 1` this is the generating function by size of the symmetric plane partitions with at most
`r` rows. A plane partition of size at most `N` has at most `N` rows, so the case `r = N` determines
the generating function of all symmetric plane partitions up to degree `N`:

`∑_π x^|π| = ∏_(i ≥ 1) (1 - x^(2i - 1))⁻¹ (1 - x^(2i))^(-⌊i/2⌋)`,

the exponent `⌊i/2⌋` being the number of pairs `a < b` of natural numbers with `a + b + 1 = i`.

## Main results

* `TauCeti.PlanePartition.traceSizeSeries_isSymmetric_numRows_le_mul_prod`: the generating
  function by trace and size of the symmetric plane partitions with at most `r` rows.
* `TauCeti.PlanePartition.powerSeriesMk_natCard_isSymmetric_numRows_le_mul_prod`: their generating
  function by size.
* `TauCeti.PlanePartition.trunc_powerSeriesMk_natCard_isSymmetric_mul_prod`: the generating
  function by size of all symmetric plane partitions, up to any degree.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Theorem 7.20.4 and Corollary 7.20.5. As
  there, the generating function by trace and size is a specialization of the sum of all Schur
  functions (Corollary 7.13.8).
* C. Defant (AxiomProver), the repository `AxiomMath/EnumerativeCombinatorics`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0, file
  `EnumerativeCombinatorics/PlanePartition/GeneratingFunction.lean`: the theorems
  `hasSum_trace_size_symmPlanePartitionsR` and `hasSum_size_isSymmetric_planePartition`, which are
  proved there by counting symmetric matrices. The factors of the pairs `i < j` are collected by the
  value of `i + j` as in `prod_inv_one_sub_eq_prod_upperCellsSumLt`, in the file
  `EnumerativeCombinatorics/PlanePartition/Symmetric.lean`.
-/

public section

open Finset
open scoped Polynomial PowerSeries

namespace TauCeti

namespace PlanePartition

variable (R : Type*)

/-- The symmetric plane partitions of trace `k` with at most `r` rows have the generating function
`∑_(μ ⊢ k) s_μ(x, x³, …, x^(2r - 1))` by size. -/
private theorem powerSeriesMk_natCard_isSymmetric_trace_eq_sum [CommSemiring R] (r k : ℕ) :
    PowerSeries.mk (fun n => (Nat.card {π : PlanePartition //
        (π.IsSymmetric ∧ π.numRows ≤ r) ∧ π.trace = k ∧ π.size = n} : R)) =
      ∑ μ : k.Partition,
        MvPolynomial.aeval (fun i : Fin r => (PowerSeries.X : R⟦X⟧) ^ (2 * (i : ℕ) + 1))
          (schurPoly (Fin r) R μ) := by
  -- The Schur polynomial counts reverse tableaux by twice their size, with a factor `x` for each
  -- cell.
  have hμ (μ : k.Partition) :
      MvPolynomial.aeval (fun i : Fin r => (PowerSeries.X : R⟦X⟧) ^ (2 * (i : ℕ) + 1))
          (schurPoly (Fin r) R μ) =
        ∑ T : BoundedReverseSSYT r (YoungDiagram.ofPartition μ),
          PowerSeries.X ^ (2 * T.val.size + k) := by
    have h := aeval_mul_pow_schurPoly_eq_sum_boundedReverseSSYT (N := r) (R := R) μ PowerSeries.X
      ((PowerSeries.X : R⟦X⟧) ^ 2)
    simp only [← pow_mul, ← pow_succ'] at h
    simp only [h, mul_sum, ← pow_add, add_comm k]
  calc
    _ = ∑ x, PowerSeries.X ^ (BoundedReverseSSYT.mergeSelfEquivOfTrace r k x).val.size := by
      simpa only [and_assoc] using CombinatorialClass.powerSeriesMk_natCard_and_eq_sum_X_pow
        (BoundedReverseSSYT.mergeSelfEquivOfTrace r k) PlanePartition.size R
    _ = _ := by
      simp only [BoundedReverseSSYT.size_mergeSelfEquivOfTrace, Fintype.sum_sigma, hμ]

/-- The trace generating function of symmetric plane partitions, with the variables in the other
order: a power series in `q` over the power series in `x`. -/
private theorem powerSeriesMk_powerSeriesMk_natCard_isSymmetric_mul_prod [CommRing R] (r : ℕ) :
    PowerSeries.mk (fun k => PowerSeries.mk fun n => (Nat.card {π : PlanePartition //
        (π.IsSymmetric ∧ π.numRows ≤ r) ∧ π.trace = k ∧ π.size = n} : R)) *
      ((∏ i ∈ range r, (1 - PowerSeries.C (PowerSeries.X ^ (2 * i + 1)) * PowerSeries.X)) *
        ∏ i ∈ range r, ∏ j ∈ Ioo i r,
          (1 - PowerSeries.C (PowerSeries.X ^ (2 * (i + j + 1))) * PowerSeries.X ^ 2)) = 1 := by
  have hpairs (g : ℕ → ℕ → R⟦X⟧⟦X⟧) : ∏ i ∈ range r, ∏ j ∈ Ioo i r, g i j =
      ∏ p : Fin r × Fin r with p.1 < p.2, g p.1 p.2 := by
    rw [← univ_product_univ, prod_filter_product univ univ (· < ·) fun i j : Fin r => g i j]
    simp only [filter_lt_eq_Ioi, Fin.prod_prod_Ioi_eq_prod_range_prod_Ico,
      Ico_add_one_left_eq_Ioo]
  have hexp (i j : ℕ) : 2 * (i + j + 1) = 2 * i + 1 + (2 * j + 1) := by ring
  simpa only [powerSeriesMk_natCard_isSymmetric_trace_eq_sum, hpairs, hexp, pow_add,
    prod_range] using mk_sum_aeval_schurPoly_mul_prod_one_sub (R := R)
      fun i : Fin r => (PowerSeries.X : R⟦X⟧) ^ (2 * (i : ℕ) + 1)

/-- **The trace generating function of symmetric plane partitions**: for every `r`,
`(∑_π q^(tr π) x^|π|) · ∏_(i < r) (1 - q x^(2i + 1)) · ∏_(i < j < r) (1 - q² x^(2(i + j + 1))) = 1`,
where `π` runs over the symmetric plane partitions with at most `r` rows. -/
theorem traceSizeSeries_isSymmetric_numRows_le_mul_prod [CommRing R] (r : ℕ) :
    traceSizeSeries R (fun π => π.IsSymmetric ∧ π.numRows ≤ r) *
      (∏ i ∈ range r, (1 - PowerSeries.C (Polynomial.X : R[X]) * PowerSeries.X ^ (2 * i + 1))) *
      ∏ i ∈ range r, ∏ j ∈ Ioo i r,
        (1 - PowerSeries.C ((Polynomial.X : R[X]) ^ 2) * PowerSeries.X ^ (2 * (i + j + 1))) =
      1 := by
  -- Read the polynomials in `q` as power series and exchange the two variables.
  apply PowerSeries.map_injective Polynomial.coeToPowerSeries.ringHom (Polynomial.coe_injective R)
  have hfactor_one (m : ℕ) :=
    PowerSeries.map_coeToPowerSeries_one_sub_C_X_pow_mul_X_pow (R := R) 1 m
  simp only [pow_one] at hfactor_one
  simp only [map_mul, map_prod, map_coeToPowerSeries_traceSizeSeries,
    PowerSeries.map_coeToPowerSeries_one_sub_C_X_pow_mul_X_pow, hfactor_one, map_one]
  simp only [← map_mul, ← map_prod, mul_assoc,
    powerSeriesMk_powerSeriesMk_natCard_isSymmetric_mul_prod, map_one]

/-- **The generating function by size of symmetric plane partitions with a bounded number of
rows**: for every `r`,
`(∑_π x^|π|) · ∏_(i < r) (1 - x^(2i + 1)) · ∏_(i < j < r) (1 - x^(2(i + j + 1))) = 1`,
where `π` runs over the symmetric plane partitions with at most `r` rows. -/
theorem powerSeriesMk_natCard_isSymmetric_numRows_le_mul_prod [CommRing R] (r : ℕ) :
    PowerSeries.mk (fun n => (Nat.card {π : PlanePartition //
        π.IsSymmetric ∧ π.numRows ≤ r ∧ π.size = n} : R)) *
      (∏ i ∈ range r, (1 - PowerSeries.X ^ (2 * i + 1))) *
      ∏ i ∈ range r, ∏ j ∈ Ioo i r, (1 - PowerSeries.X ^ (2 * (i + j + 1))) = 1 := by
  simpa [and_assoc] using congrArg (PowerSeries.map (Polynomial.evalRingHom 1))
    (traceSizeSeries_isSymmetric_numRows_le_mul_prod R r)

/-- **The generating function by size of all symmetric plane partitions**,
`∑_π x^|π| = ∏_(i ≥ 1) (1 - x^(2i - 1))⁻¹ (1 - x^(2i))^(-⌊i/2⌋)`, up to degree `N`: the product of
the series with the inverses of the factors for `i ≤ N` is `1` up to degree `N`. In the statement
`i` starts from `0`. -/
theorem trunc_powerSeriesMk_natCard_isSymmetric_mul_prod [CommRing R] (N : ℕ) :
    PowerSeries.trunc (N + 1)
      (PowerSeries.mk (fun n => (Nat.card {π : PlanePartition //
          π.IsSymmetric ∧ π.size = n} : R)) *
        ∏ i ∈ range N,
          (1 - PowerSeries.X ^ (2 * i + 1)) * (1 - PowerSeries.X ^ (2 * i + 2)) ^ ((i + 1) / 2)) =
      1 := by
  -- A plane partition of size at most `N` has at most `N` rows.
  have hrows := PowerSeries.trunc_mk_natCard_congr (R := R) (α := PlanePartition) (m := N + 1)
    (p := fun n π => π.IsSymmetric ∧ π.size = n)
    (q := fun n π => π.IsSymmetric ∧ π.numRows ≤ N ∧ π.size = n) fun n hn π =>
      and_congr_right fun _ => by
        have := π.numRows_le_size
        omega
  -- The factors of the pairs `i < j` with `N ≤ i + j` are `1` up to degree `N`, and the others are
  -- collected by the value of `i + j`.
  have hpairs : PowerSeries.trunc (N + 1)
        (∏ k ∈ range N, (1 - PowerSeries.X ^ (2 * k + 2) : R⟦X⟧) ^ ((k + 1) / 2)) =
      PowerSeries.trunc (N + 1)
        (∏ i ∈ range N, ∏ j ∈ Ioo i N, (1 - PowerSeries.X ^ (2 * (i + j + 1)))) := by
    rw [← prod_finset_product' {p ∈ range N ×ˢ range N | p.1 < p.2} (range N) (Ioo · N) (by grind),
      PowerSeries.trunc_prod_one_sub_X_pow (t := range N) (g := fun p : ℕ × ℕ => p.1 + p.2)
        (e := fun k => 2 * (k + 1)) (by grind)]
    refine congrArg _ (prod_congr rfl fun k hk => congrArg _ ?_)
    rw [← Finset.Nat.card_filter_fst_lt_snd_antidiagonal]
    refine congrArg _ (Finset.ext fun p => ?_)
    simp only [mem_filter, mem_product, mem_range, mem_antidiagonal] at hk ⊢
    omega
  rw [prod_mul_distrib, ← mul_assoc, PowerSeries.trunc_mul_eq_of_trunc_eq
    (PowerSeries.trunc_mul_eq_of_trunc_eq hrows rfl) hpairs,
    powerSeriesMk_natCard_isSymmetric_numRows_le_mul_prod, PowerSeries.trunc_one]

end PlanePartition

end TauCeti

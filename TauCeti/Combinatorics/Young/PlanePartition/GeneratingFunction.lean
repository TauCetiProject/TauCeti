/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Young.PlanePartition.Basic
import TauCeti.Combinatorics.Young.PlanePartition.Merge
import TauCeti.Data.Finset.NatAntidiagonal
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.ReverseTableau
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow
import TauCeti.RingTheory.PowerSeries.Swap
import TauCeti.RingTheory.PowerSeries.Trunc
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The trace generating function of plane partitions and MacMahon's generating function

Let `|π|` be the size and `tr π` the trace of a plane partition `π`. The plane partitions with at
most `r` rows and at most `c` columns have the generating function

`∑_π q^(tr π) x^|π| = ∏_(i < r) ∏_(j < c) (1 - q x^(i + j + 1))⁻¹`.

At `q = 1` it counts them by size. A plane partition of size `n` has at most `n` rows and at most
`n` columns, so letting `c` and then `r` grow gives the generating functions

`∑_(π with at most r rows) x^|π| = ∏_(k ≥ 1) (1 - x^k)^(-min(k, r))` and
`∑_π x^|π| = ∏_(k ≥ 1) (1 - x^k)^(-k)`,

the second of which is MacMahon's. All identities are proved over every commutative ring with the
denominators cleared, and those with an infinite product are stated for the truncations, up to
every degree `N`.

A plane partition with at most `r` rows and at most `c` columns is the merge of two reverse
semistandard tableaux of a common shape `ν`, with entries below `c` and below `r`
(`TauCeti.BoundedReverseSSYT.mergeEquiv`). Its trace is `|ν|`, and its size is `|ν|` plus the sizes
of the two tableaux. So the plane partitions of trace `k` have the generating function
`∑_(ν ⊢ k) s_ν(1, x, …, x^(r-1)) s_ν(x, x², …, x^c)` by size, and the sum over `k` is given by the
Cauchy identity for Schur polynomials.

## Main definitions

* `TauCeti.PlanePartition.traceSizeSeries R p`: the generating function by trace and size of the
  plane partitions satisfying `p`, a power series in `x` over `R[q]`.

## Main results

* `TauCeti.PlanePartition.traceSizeSeries_mul_prod`: the trace generating function of the plane
  partitions with bounded numbers of rows and columns.
* `TauCeti.PlanePartition.mk_natCard_numRows_le_numCols_le_mul_prod`: their generating function by
  size.
* `TauCeti.PlanePartition.trunc_mk_natCard_numRows_le_mul_prod`: the generating function of the
  plane partitions with a bounded number of rows.
* `TauCeti.PlanePartition.trunc_mk_natCard_size_mul_prod`: MacMahon's generating function of all
  plane partitions.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Section 7.20: Theorem 7.20.1 and
  Corollaries 7.20.2 and 7.20.3.
* P. A. MacMahon, *Combinatory Analysis*, Vol. 2, for the generating functions by size.
* E. A. Bender and D. E. Knuth, *Enumeration of plane partitions*, J. Combin. Theory Ser. A 13
  (1972), 40–54, for the pairs of tableaux.
* E. R. Gansner, *The Hillman–Grassl correspondence and the enumeration of reverse plane
  partitions*, J. Combin. Theory Ser. A 30 (1981), 71–89, for the trace.
* C. Defant (AxiomProver), the repository `AxiomMath/EnumerativeCombinatorics`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0, file
  `EnumerativeCombinatorics/PlanePartition/GeneratingFunction.lean`. The theorems
  `traceSizeSeries_mul_prod`, `trunc_mk_natCard_numRows_le_mul_prod` and
  `trunc_mk_natCard_size_mul_prod` are its `hasSum_trace_size_planePartitionsRC`,
  `hasSum_size_planePartitionsR` and `hasSum_size_planePartition`, and the derivation of the last
  two from the first follows it. Its proof of the first applies the Robinson–Schensted–Knuth
  correspondence where the one here applies the Cauchy identity.
-/

public section

open Finset
open scoped Polynomial PowerSeries

namespace TauCeti

namespace PlanePartition

section Semiring

variable (R : Type*) [Semiring R] (p : PlanePartition → Prop)

/-- The **generating function by trace and size** of the plane partitions satisfying `p`: the power
series `∑_π q^(tr π) x^|π|` in `x`, whose coefficients are polynomials in `q` because the trace of a
plane partition is at most its size. -/
noncomputable def traceSizeSeries : R[X]⟦X⟧ :=
  PowerSeries.mk fun n => ∑ a ∈ range (n + 1),
    (Nat.card {π : PlanePartition // p π ∧ π.trace = a ∧ π.size = n} : R[X]) * Polynomial.X ^ a

/-- The coefficient of `x^n` in the generating function by trace and size is the polynomial in `q`
that counts the plane partitions of size `n` by trace. -/
theorem coeff_traceSizeSeries (n : ℕ) :
    PowerSeries.coeff n (traceSizeSeries R p) = ∑ a ∈ range (n + 1),
      (Nat.card {π : PlanePartition // p π ∧ π.trace = a ∧ π.size = n} : R[X]) *
        Polynomial.X ^ a :=
  PowerSeries.coeff_mk _ _

/-- The coefficient of `q^a x^n` in the generating function by trace and size is the number of plane
partitions of trace `a` and size `n`. -/
@[simp]
theorem coeff_coeff_traceSizeSeries (n a : ℕ) :
    (PowerSeries.coeff n (traceSizeSeries R p)).coeff a =
      (Nat.card {π : PlanePartition // p π ∧ π.trace = a ∧ π.size = n} : R) := by
  simp only [coeff_traceSizeSeries, Polynomial.finsetSum_coeff, Polynomial.coeff_natCast_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
  split_ifs with h
  · rfl
  · have : IsEmpty {π : PlanePartition // p π ∧ π.trace = a ∧ π.size = n} :=
      ⟨fun ⟨π, _, ha, hn⟩ => h (Nat.lt_succ_of_le (ha ▸ hn ▸ π.trace_le_size))⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]

/-- The generating function by trace and size is natural in the coefficient ring. -/
@[simp]
theorem map_mapRingHom_traceSizeSeries {S : Type*} [Semiring S] (f : R →+* S) :
    PowerSeries.map (Polynomial.mapRingHom f) (traceSizeSeries R p) = traceSizeSeries S p := by
  ext n a
  simp

end Semiring

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- Setting `q = 1` in the generating function by trace and size gives the generating function by
size. -/
@[simp]
theorem map_evalRingHom_one_traceSizeSeries (p : PlanePartition → Prop) :
    PowerSeries.map (Polynomial.evalRingHom 1) (traceSizeSeries R p) =
      PowerSeries.mk fun n => (Nat.card {π : PlanePartition // p π ∧ π.size = n} : R) := by
  ext n
  have hfin : Finite {π : PlanePartition // p π ∧ π.size = n} :=
    (finite_size_eq n).of_injective (Subtype.map id fun _ h => h.2)
      (Subtype.map_injective _ Function.injective_id)
  have hcard : Nat.card {π : PlanePartition // p π ∧ π.size = n} = ∑ a ∈ range (n + 1),
      Nat.card {π : PlanePartition // p π ∧ π.trace = a ∧ π.size = n} := by
    rw [← sum_natCard_and_of_existsUnique (fun π : PlanePartition => p π ∧ π.size = n)
      (fun π (a : Fin (n + 1)) => π.trace = a) fun π h =>
        ⟨⟨π.trace, Nat.lt_succ_of_le (h.2 ▸ π.trace_le_size)⟩, rfl, fun _ ha => Fin.ext ha.symm⟩,
      sum_range]
    exact sum_congr rfl fun a _ => Nat.card_congr (Equiv.subtypeEquivRight fun π => by tauto)
  simp [coeff_traceSizeSeries, hcard]

variable (r c : ℕ)

/-- The pairs of bounded reverse semistandard tableaux whose common shape is the diagram of a
partition of `k` are the plane partitions with bounded numbers of rows and columns and trace `k`. -/
private noncomputable def mergeEquivOfTrace (k : ℕ) :
    (Σ μ : k.Partition, BoundedReverseSSYT c (YoungDiagram.ofPartition μ) ×
      BoundedReverseSSYT r (YoungDiagram.ofPartition μ)) ≃
    {π : {π : PlanePartition // π.numRows ≤ r ∧ π.numCols ≤ c} // π.val.trace = k} :=
  let β (ν : YoungDiagram) := BoundedReverseSSYT c ν × BoundedReverseSSYT r ν
  (YoungDiagram.equivPartition.symm.sigmaCongrLeft (β := fun ν => β ν.val)).trans <|
    (Equiv.subtypeSigmaEquiv β (YoungDiagram.card · = k)).symm.trans <|
      (BoundedReverseSSYT.mergeEquiv r c).subtypeEquiv fun x => by
        rw [BoundedReverseSSYT.val_mergeEquiv_apply, ReverseSSYT.trace_merge]

private theorem size_mergeEquivOfTrace (k : ℕ) (x) :
    (mergeEquivOfTrace r c k x).val.val.size = x.2.1.val.size + x.2.2.val.size + k := by
  -- The first two equivalences only repackage the shape, so the underlying plane partition is by
  -- definition the one of `BoundedReverseSSYT.mergeEquiv`.
  have h : (mergeEquivOfTrace r c k x).val.val = x.2.1.val.merge x.2.2.val :=
    BoundedReverseSSYT.val_mergeEquiv_apply ⟨YoungDiagram.ofPartition x.1, x.2⟩
  rw [h, ReverseSSYT.size_merge, YoungDiagram.card_ofPartition]

/-- The plane partitions of trace `k` with at most `r` rows and at most `c` columns have the
generating function `∑_(μ ⊢ k) s_μ(1, x, …, x^(r-1)) s_μ(x, x², …, x^c)` by size. -/
private theorem mk_natCard_trace_eq_sum_aeval_schurPoly (k : ℕ) :
    PowerSeries.mk (fun n => (Nat.card {π : PlanePartition //
        (π.numRows ≤ r ∧ π.numCols ≤ c) ∧ π.trace = k ∧ π.size = n} : R)) =
      ∑ μ : k.Partition,
        MvPolynomial.aeval (fun i : Fin r => (PowerSeries.X : R⟦X⟧) ^ (i : ℕ))
          (schurPoly (Fin r) R μ) *
        MvPolynomial.aeval (fun j : Fin c => (PowerSeries.X : R⟦X⟧) ^ ((j : ℕ) + 1))
          (schurPoly (Fin c) R μ) := by
  -- The two factors count reverse tableaux by size, the second one with a factor `x` for each cell.
  have hr (N : ℕ) (μ : k.Partition) :
      MvPolynomial.aeval (fun i : Fin N => (PowerSeries.X : R⟦X⟧) ^ (i : ℕ))
          (schurPoly (Fin N) R μ) =
        ∑ T : BoundedReverseSSYT N (YoungDiagram.ofPartition μ), PowerSeries.X ^ T.val.size := by
    rw [← aeval_pow_diagramSchurPoly_eq_sum_boundedReverseSSYT (R := R),
      ← schurPoly_fin_toPartition N (YoungDiagram.card_ofPartition μ),
      YoungDiagram.toPartition_ofPartition]
  have hc (μ : k.Partition) :
      MvPolynomial.aeval (fun j : Fin c => (PowerSeries.X : R⟦X⟧) ^ ((j : ℕ) + 1))
          (schurPoly (Fin c) R μ) =
        PowerSeries.X ^ k * ∑ T : BoundedReverseSSYT c (YoungDiagram.ofPartition μ),
          PowerSeries.X ^ T.val.size := by
    simpa only [Pi.smul_def, smul_eq_mul, ← pow_succ', hr] using
      MvPolynomial.IsHomogeneous.aeval_smul_of_algebra (isHomogeneous_schurPoly (R := R) μ)
        (fun j : Fin c => (PowerSeries.X : R⟦X⟧) ^ (j : ℕ)) (PowerSeries.X : R⟦X⟧)
  calc
    _ = ∑ x, PowerSeries.X ^ (mergeEquivOfTrace r c k x).val.val.size := by
      ext n
      simp only [PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_X_pow, sum_boole]
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      refine congrArg _ (Nat.card_congr ?_)
      exact (Equiv.subtypeSubtypeEquivSubtypeInter _
        fun π : PlanePartition => π.trace = k ∧ π.size = n).symm.trans
        ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
          ((mergeEquivOfTrace r c k).subtypeEquiv fun _ => eq_comm).symm)
    _ = _ := by
      simp only [size_mergeEquivOfTrace, Fintype.sum_sigma, Fintype.sum_prod_type, hr, hc,
        mul_sum, sum_mul]
      exact sum_congr rfl fun μ _ => sum_congr rfl fun P _ => sum_congr rfl fun Q _ => by ring

end CommSemiring

section CommRing

variable (R : Type*) [CommRing R]

/-- **The trace generating function of plane partitions**: for all `r` and `c`,
`(∑_π q^(tr π) x^|π|) · ∏_(i < r) ∏_(j < c) (1 - q x^(i + j + 1)) = 1`, where `π` runs over the
plane partitions with at most `r` rows and at most `c` columns. -/
theorem traceSizeSeries_mul_prod (r c : ℕ) :
    traceSizeSeries R (fun π => π.numRows ≤ r ∧ π.numCols ≤ c) *
      ∏ i ∈ range r, ∏ j ∈ range c,
        (1 - PowerSeries.C (Polynomial.X : R[X]) * PowerSeries.X ^ (i + j + 1)) = 1 := by
  -- Read the polynomials in `q` as power series and exchange the two variables. The coefficients
  -- of the powers of `q` are then sums of products of Schur polynomials.
  apply PowerSeries.map_injective Polynomial.coeToPowerSeries.ringHom (Polynomial.coe_injective R)
  have hT : PowerSeries.map Polynomial.coeToPowerSeries.ringHom
        (traceSizeSeries R fun π => π.numRows ≤ r ∧ π.numCols ≤ c) =
      PowerSeries.swap (PowerSeries.mk fun k => PowerSeries.mk fun n =>
        (Nat.card {π : PlanePartition //
          (π.numRows ≤ r ∧ π.numCols ≤ c) ∧ π.trace = k ∧ π.size = n} : R)) := by
    ext n k
    simp
  have hfactor (m : ℕ) : PowerSeries.map Polynomial.coeToPowerSeries.ringHom
        (1 - PowerSeries.C (Polynomial.X : R[X]) * PowerSeries.X ^ m) =
      PowerSeries.swap (1 - PowerSeries.C (PowerSeries.X ^ m) * PowerSeries.X) := by
    simp [mul_comm]
  simp only [map_mul, map_prod, hfactor, hT, map_one]
  simp only [← map_mul, ← map_prod, mk_natCard_trace_eq_sum_aeval_schurPoly,
    mk_sum_aeval_schurPoly_mul_aeval_schurPoly, ← pow_add, ← add_assoc]
  simp only [prod_range, ← prod_mul_distrib, powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one,
    prod_const_one, map_one]

/-- **The generating function of plane partitions with bounded numbers of rows and columns**: for
all `r` and `c`, `(∑_π x^|π|) · ∏_(i < r) ∏_(j < c) (1 - x^(i + j + 1)) = 1`, where `π` runs over
the plane partitions with at most `r` rows and at most `c` columns. -/
theorem mk_natCard_numRows_le_numCols_le_mul_prod (r c : ℕ) :
    PowerSeries.mk (fun n => (Nat.card {π : PlanePartition //
        π.numRows ≤ r ∧ π.numCols ≤ c ∧ π.size = n} : R)) *
      ∏ i ∈ range r, ∏ j ∈ range c, (1 - PowerSeries.X ^ (i + j + 1)) = 1 := by
  simpa [map_evalRingHom_one_traceSizeSeries, and_assoc] using
    congrArg (PowerSeries.map (Polynomial.evalRingHom 1)) (traceSizeSeries_mul_prod R r c)

/-- Up to degree `N`, a series whose coefficient of `x^n` is the number of plane partitions with a
property `p n` depends only on the properties `p n` with `n ≤ N`. -/
private theorem trunc_mk_natCard_congr {N : ℕ} {p q : ℕ → PlanePartition → Prop}
    (h : ∀ n ≤ N, ∀ π, p n π ↔ q n π) :
    PowerSeries.trunc (N + 1) (PowerSeries.mk fun n => (Nat.card {π // p n π} : R)) =
      PowerSeries.trunc (N + 1) (PowerSeries.mk fun n => (Nat.card {π // q n π} : R)) :=
  PowerSeries.trunc_eq_trunc_iff.2 fun n hn => by
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      Nat.card_congr (Equiv.subtypeEquivRight (h n (Nat.lt_succ_iff.1 hn)))]

/-- **The generating function of plane partitions with at most `r` rows**,
`∑_π x^|π| = ∏_(k ≥ 1) (1 - x^k)^(-min(k, r))`, up to degree `N`: only the factors with `k ≤ N`
matter, and the product of the series with their inverses is `1` up to degree `N`. -/
theorem trunc_mk_natCard_numRows_le_mul_prod (r N : ℕ) :
    PowerSeries.trunc (N + 1)
      (PowerSeries.mk (fun n => (Nat.card {π : PlanePartition //
          π.numRows ≤ r ∧ π.size = n} : R)) *
        ∏ i ∈ range N, (1 - PowerSeries.X ^ (i + 1)) ^ min (i + 1) r) = 1 := by
  -- A plane partition of size at most `N` has at most `N` columns.
  have hcols := trunc_mk_natCard_congr R (N := N)
    (p := fun n π => π.numRows ≤ r ∧ π.size = n)
    (q := fun n π => π.numRows ≤ r ∧ π.numCols ≤ N ∧ π.size = n) fun n hn π => by
      have := π.numCols_le_size
      omega
  have hprod : PowerSeries.trunc (N + 1)
        (∏ k ∈ range N, (1 - PowerSeries.X ^ (k + 1) : R⟦X⟧) ^ min (k + 1) r) =
      PowerSeries.trunc (N + 1)
        (∏ i ∈ range r, ∏ j ∈ range N, (1 - PowerSeries.X ^ (i + j + 1))) := by
    rw [← prod_product', PowerSeries.trunc_prod_one_sub_X_pow fun _ _ => Nat.succ_ne_zero _]
    refine congrArg _ (prod_congr rfl fun k hk => ?_)
    simp only [Nat.succ_inj, Nat.card_filter_range_product_add_eq,
      Nat.sub_eq_zero_of_le (mem_range.1 hk), Nat.sub_zero]
  rw [PowerSeries.trunc_mul_eq_of_trunc_eq hcols hprod,
    mk_natCard_numRows_le_numCols_le_mul_prod, PowerSeries.trunc_one]

/-- **MacMahon's generating function of plane partitions**,
`∑_π x^|π| = ∏_(k ≥ 1) (1 - x^k)^(-k)`, up to degree `N`: only the factors with `k ≤ N` matter, and
the product of the series with their inverses is `1` up to degree `N`. -/
theorem trunc_mk_natCard_size_mul_prod (N : ℕ) :
    PowerSeries.trunc (N + 1)
      (PowerSeries.mk (fun n => (Nat.card {π : PlanePartition // π.size = n} : R)) *
        ∏ i ∈ range N, (1 - PowerSeries.X ^ (i + 1)) ^ (i + 1)) = 1 := by
  -- A plane partition of size at most `N` has at most `N` rows.
  have hrows := trunc_mk_natCard_congr R (N := N) (p := fun n π => π.size = n)
    (q := fun n π => π.numRows ≤ N ∧ π.size = n) fun n hn π => by
      have := π.numRows_le_size
      omega
  have hprod : ∏ k ∈ range N, (1 - PowerSeries.X ^ (k + 1) : R⟦X⟧) ^ (k + 1) =
      ∏ k ∈ range N, (1 - PowerSeries.X ^ (k + 1)) ^ min (k + 1) N :=
    prod_congr rfl fun k hk => by rw [min_eq_left (mem_range.1 hk)]
  rw [hprod, PowerSeries.trunc_mul_eq_of_trunc_eq hrows rfl,
    trunc_mk_natCard_numRows_le_mul_prod]

end CommRing

end PlanePartition

end TauCeti

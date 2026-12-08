/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.RankCrank
public import TauCeti.Combinatorics.Enumerative.Partition.VectorPartition

import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import TauCeti.RingTheory.QCalculus.FormalBinomial

/-!
# The crank generating function

The crank generating series `C(z; X) = ∑ₙ (∑_{λ ⊢ n} z^{crank λ}) Xⁿ` of Andrews and Garvan and the
signed vector crank series `V(z; X) = (X; X)_∞ / ((z X; X)_∞ (z⁻¹ X; X)_∞)` differ only in degree
one:

`C(z; X) = V(z; X) + (1 - z) X`.

Thus for every `n ≠ 1` the number of partitions of `n` with crank `m` equals the signed number of
vector partitions of `n` with vector crank `m`, and the crank counts of `n` are symmetric under
`m ↦ -m`. At `n = 1` the only partition `(1)` has crank `-1`, while the vector partitions of `1`
contribute `z + z⁻¹ - 1`.

## Main results

* `Nat.Partition.crankGenFun_eq_vectorPartition_genFun_add`: `C(z; X) = V(z; X) + (1 - z) X`.
* `Nat.Partition.coeff_crankGenFun_of_ne_one`: `C` and `V` agree in every degree `n ≠ 1`.
* `Nat.Partition.invert_coeff_crankGenFun_of_ne_one`,
  `Nat.Partition.card_filter_crank_eq_neg`: for `n ≠ 1`, the partitions of `n` with crank `m` are
  as many as those with crank `-m`.

## Proof

Sort the partitions by the number `o` of parts equal to `1`. Those with `o = 0` have the largest
part as crank, and contribute `(1 - X) / (z X; X)_∞ + (1 - z) X`. For `o ≥ 1`, removing the ones
leaves a partition with no part `1`, and the crank is `-o` plus the number of remaining parts
larger than `o`. These partitions contribute `z^{-o} X^o G_o`, where
`G_o = (1 - X) (z X; X)_o / ((X; X)_o (z X; X)_∞)` counts partitions without a part `1`, weighting
each part larger than `o` by `z`. On the other side, the formal q-binomial theorem with numerator
parameter `z X` and argument `z⁻¹ X` gives
`V = (1 - X) / (z X; X)_∞ · ∑_{o ≥ 0} (z X; X)_o z^{-o} X^o / (X; X)_o`, which is the same sum with
the correction `(1 - z) X` removed from the term `o = 0`.

## References

* G. E. Andrews and F. G. Garvan, *Dyson's crank of a partition*, Bull. Amer. Math. Soc. 18
  (1988), 167–171, Theorem 1 and its proof.
-/

public section

open Finset LaurentPolynomial PowerSeries PowerSeries.WithPiTopology
open TauCeti (formalQPochhammerTail qPochhammer qPochhammer_def qPochhammer_one qPochhammer_zero)

namespace Nat.Partition

variable {R : Type*} [CommRing R]

/-! ### Partitions sorted by their parts equal to one -/

/-- The weight giving a part `i ≠ 1` the factor `z` when `o < i`, and the part `1` with
multiplicity `c` the factor `g c`. -/
private noncomputable def crankWeight (o : ℕ) (g : ℕ → R[T;T⁻¹]) : ℕ → ℕ → R[T;T⁻¹] :=
  fun i c ↦ if i = 1 then g c else (if o < i then T 1 else 1) ^ c

private theorem toFinsupp_prod_crankWeight {n o : ℕ} (ho : 1 ≤ o) (g : ℕ → R[T;T⁻¹])
    (p : n.Partition) :
    p.parts.toFinsupp.prod (crankWeight o g) =
      (if 1 ∈ p.parts then g (p.parts.count 1) else 1) *
        T (Multiset.card (p.parts.filter (o < ·)) : ℤ) := by
  rw [Finsupp.prod, Multiset.toFinsupp_support]
  simp only [Multiset.toFinsupp_apply, crankWeight]
  rw [prod_ite, filter_eq']
  congr 1
  · split_ifs <;> simp_all
  · have h₁ : (if o < 1 then (T 1 : R[T;T⁻¹]) else 1) ^ p.parts.count 1 = 1 := by
      simp [show ¬o < 1 by omega]
    -- The parts larger than `o` are counted with their multiplicities.
    have hcard : Multiset.card (p.parts.filter (o < ·)) =
        ∑ i ∈ p.parts.toFinset with o < i, p.parts.count i := by
      rw [← Multiset.toFinset_sum_count_eq, Multiset.toFinset_filter]
      exact sum_congr rfl fun i hi ↦ Multiset.count_filter_of_pos (mem_filter.mp hi).2
    rw [filter_ne', prod_erase (f := fun x ↦ (if o < x then (T 1 : R[T;T⁻¹]) else 1) ^
      p.parts.count x) _ h₁, hcard, ← mul_one ((_ : ℕ) : ℤ), ← T_pow,
      ← prod_pow_eq_pow_sum, prod_filter]
    exact prod_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- The series `G_o` of partitions with no part `1`, weighting each part larger than `o` by
`z`. -/
private noncomputable def crankSeries (o : ℕ) : R[T;T⁻¹]⟦X⟧ :=
  genFun (crankWeight o fun _ ↦ 0)

/-- The factors of `Nat.Partition.hasProd_genFun` away from the part `1` are geometric series. -/
private theorem crankWeight_succ_succ (o : ℕ) (g : ℕ → R[T;T⁻¹]) {i : ℕ} (hi : i ≠ 0) (j : ℕ) :
    crankWeight o g (i + 1) (j + 1) • (X : R[T;T⁻¹]⟦X⟧) ^ ((i + 1) * (j + 1)) =
      (PowerSeries.C (if o < i + 1 then T 1 else 1) * X ^ (i + 1)) ^ (j + 1) := by
  rw [crankWeight, ite_eq_right (by omega), PowerSeries.smul_eq_C_mul, mul_pow, map_pow, pow_mul]

/-- The geometric series `1 + ∑_{j ≥ 1} (c X ^ m) ^ j` inverts `1 - c X ^ m` for `m ≥ 1`. -/
private theorem one_add_tsum_mul_one_sub [TopologicalSpace R] [DiscreteTopology R] (c : R)
    {m : ℕ} (hm : m ≠ 0) :
    (1 + ∑' j : ℕ, (PowerSeries.C c * X ^ m) ^ (j + 1)) * (1 - PowerSeries.C c * X ^ m) = 1 := by
  have h : constantCoeff (PowerSeries.C c * X ^ m : R⟦X⟧) = 0 := by simp [hm]
  have hs := (summable_pow_of_constantCoeff_eq_zero h).tsum_eq_zero_add
  rw [pow_zero] at hs
  rw [← hs]
  exact tsum_pow_mul_one_sub_of_constantCoeff_eq_zero h

/-- The finite product `(a X; X)_o` as a product over `ℕ` with factors `1` from index `o` on. -/
private theorem hasProd_ite_lt_one_sub_C_mul_X_pow {K : Type*} [CommRing K] [TopologicalSpace K]
    (a : K) (o : ℕ) :
    HasProd (fun i ↦ if i < o then 1 - PowerSeries.C a * X ^ (i + 1) else 1)
      (qPochhammer (PowerSeries.C a * X) X o) := by
  convert hasProd_prod_of_ne_finset_one (L := .unconditional ℕ) (s := range o)
    (f := fun i ↦ if i < o then 1 - PowerSeries.C a * X ^ (i + 1) else 1)
    fun i hi ↦ ite_eq_right (show ¬i < o by simpa using hi) using 1
  rw [qPochhammer_def]
  exact prod_congr rfl fun i hi ↦ by rw [ite_eq_left (show i < o by simpa using hi)]; ring

/-- `G_o (X; X)_o (z X; X)_∞ = (1 - X) (z X; X)_o` for `o ≥ 1`. -/
private theorem crankSeries_mul (o : ℕ) (ho : 1 ≤ o) :
    crankSeries (R := R) o * (qPochhammer X X o * formalQPochhammerTail (T 1)) =
      (1 - X) * qPochhammer (PowerSeries.C (T 1) * X) X o := by
  let _ : TopologicalSpace R[T;T⁻¹] := ⊥
  have _ : DiscreteTopology R[T;T⁻¹] := ⟨rfl⟩
  set c : ℕ → R[T;T⁻¹] := fun i ↦ if o < i + 1 then T 1 else 1
  have hfac (i : ℕ) : (1 + ∑' j, crankWeight (R := R) o (fun _ ↦ 0) (i + 1) (j + 1) •
      (X : R[T;T⁻¹]⟦X⟧) ^ ((i + 1) * (j + 1))) * (1 - PowerSeries.C (c i) * X ^ (i + 1)) =
      if i = 0 then 1 - X else 1 := by
    rcases eq_or_ne i 0 with rfl | hi
    · simp [crankWeight, c, show o ≠ 0 by omega]
    · simp_rw [crankWeight_succ_succ (R := R) o (fun _ ↦ 0) hi, ite_eq_right hi]
      exact one_add_tsum_mul_one_sub _ (by omega)
  have hk : HasProd (fun i ↦ if i < o then 1 - X ^ (i + 1) else 1)
      (qPochhammer (X : R[T;T⁻¹]⟦X⟧) X o) := by
    simpa using hasProd_ite_lt_one_sub_C_mul_X_pow (1 : R[T;T⁻¹]) o
  have hg := hasProd_ite_lt_one_sub_C_mul_X_pow (T 1 : R[T;T⁻¹]) o
  have hkl (i : ℕ) : (if i < o then (1 : R[T;T⁻¹]⟦X⟧) - X ^ (i + 1) else 1) *
      (1 - PowerSeries.C (T 1) * X ^ (i + 1)) = (1 - PowerSeries.C (c i) * X ^ (i + 1)) *
        (if i < o then 1 - PowerSeries.C (T 1) * X ^ (i + 1) else 1) := by
    by_cases h : i < o
    · simp only [c, ite_eq_left h, ite_eq_right (show ¬o < i + 1 by omega), map_one, one_mul]
    · simp only [c, ite_eq_right h, ite_eq_left (show o < i + 1 by omega), one_mul, mul_one]
  refine ((hasProd_genFun _).mul (hk.mul (TauCeti.hasProd_formalQPochhammerTail _))).unique ?_
  convert (hasProd_ite_eq 0 (1 - X : R[T;T⁻¹]⟦X⟧)).mul hg using 1
  funext i
  rw [hkl, ← mul_assoc, hfac]

/-- `∑_λ g(o₁(λ)) z^{#{parts > o}}`, where `o₁(λ)` is the number of ones, is
`(1 + ∑_{c ≥ 1} g(c) X^c) G_o`. -/
private theorem genFun_crankWeight (o : ℕ) (ho : 1 ≤ o) :
    genFun (crankWeight o fun c ↦ if c = o then (1 : R[T;T⁻¹]) else 0) =
      (1 + X ^ o) * crankSeries o := by
  let _ : TopologicalSpace R[T;T⁻¹] := ⊥
  have _ : DiscreteTopology R[T;T⁻¹] := ⟨rfl⟩
  rw [crankSeries]
  refine (hasProd_genFun _).unique ?_
  convert (hasProd_ite_eq 0 (1 + X ^ o : R[T;T⁻¹]⟦X⟧)).mul
    (hasProd_genFun (crankWeight (R := R) o fun _ ↦ 0)) using 1
  funext i
  have hone (g : ℕ → R[T;T⁻¹]) (c : ℕ) : crankWeight o g (0 + 1) c = g c := by simp [crankWeight]
  rcases eq_or_ne i 0 with rfl | hi
  · have h : ∑' j : ℕ, (if j + 1 = o then (1 : R[T;T⁻¹]) else 0) • (X : R[T;T⁻¹]⟦X⟧) ^ (j + 1) =
        X ^ o := by
      rw [tsum_eq_single (o - 1) fun j hj ↦ by simp [show j + 1 ≠ o by omega]]
      simp [show o - 1 + 1 = o by omega]
    simp only [hone, zero_add, one_mul, ite_true, zero_smul, tsum_zero, add_zero,
      mul_one, h]
  · simp only [ite_eq_right hi, one_mul]
    congr 2
    funext j
    simp [crankWeight, hi]

/-- For `o ≥ 1`, the partitions of `N` with exactly `o` parts equal to `1`, weighted by `z` to the
number of parts larger than `o`, are counted by `X ^ o G_o`. -/
private theorem sum_filter_count_one_eq_coeff (N : ℕ) {o : ℕ} (ho : 1 ≤ o) :
    ∑ p : N.Partition with p.parts.count 1 = o,
        (T (Multiset.card (p.parts.filter (o < ·)) : ℤ) : R[T;T⁻¹]) =
      coeff N (X ^ o * crankSeries o) := by
  have h := congrArg (coeff N) (genFun_crankWeight (R := R) o ho)
  rw [add_mul, one_mul, map_add] at h
  rw [eq_sub_of_add_eq' h.symm, crankSeries, coeff_genFun, coeff_genFun, ← sum_sub_distrib,
    sum_filter]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [toFinsupp_prod_crankWeight ho, toFinsupp_prod_crankWeight ho]
  by_cases h1 : 1 ∈ p.parts
  · split_ifs <;> simp_all
  · simp [h1, show (0 : ℕ) ≠ o by omega]

/-- Weighting each partition by `z` to its largest part gives `1 / (z X; X)_∞`, by conjugation. -/
private theorem sum_T_sup_eq_coeff (N : ℕ) :
    ∑ p : N.Partition, (T (p.parts.sup : ℤ) : R[T;T⁻¹]) =
      coeff N (partCountGenFun (T 1 : R[T;T⁻¹])) := by
  rw [coeff_partCountGenFun]
  calc ∑ p : N.Partition, (T (p.parts.sup : ℤ) : R[T;T⁻¹])
      = ∑ p : N.Partition, T (p.conjugate.parts.sup : ℤ) :=
        (Equiv.sum_comp (Function.Involutive.toPerm _ conjugate_conjugate)
          fun p : N.Partition ↦ (T (p.parts.sup : ℤ) : R[T;T⁻¹])).symm
    _ = _ := sum_congr rfl fun p _ ↦ by rw [sup_conjugate_parts, T_pow, mul_one]

/-- Adding a part `1` to the partitions of `M` gives those of `M + 1` that contain a `1`. -/
private theorem sum_filter_one_mem_T_sup (M : ℕ) :
    ∑ p : (M + 1).Partition with 1 ∈ p.parts, (T (p.parts.sup : ℤ) : R[T;T⁻¹]) =
      coeff M (partCountGenFun (T 1 : R[T;T⁻¹])) + if M = 0 then T 1 - 1 else 0 := by
  rw [sum_subtype (p := fun p : (M + 1).Partition ↦ 1 ∈ p.parts) _ (fun _ ↦ by simp),
    ← Equiv.sum_comp (partitionWithPartEquiv le_rfl (by omega : 1 ≤ M + 1)).symm]
  simp only [partitionWithPartEquiv_symm_apply_parts, Multiset.sup_cons]
  rw [← sum_T_sup_eq_coeff]
  rcases eq_or_ne M 0 with rfl | hM
  · simp [T_zero]
  · rw [ite_eq_right hM, add_zero]
    refine sum_congr rfl fun q _ ↦ ?_
    obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero (q.parts_ne_zero hM)
    rw [max_eq_right ((q.parts_pos hi).trans_le (Multiset.le_sup hi))]

/-- The partitions with no part `1`, weighted by `z` to the largest part, are counted by
`(1 - X) / (z X; X)_∞ + (1 - z) X`. -/
private theorem sum_filter_count_one_eq_zero_eq_coeff (N : ℕ) :
    ∑ p : N.Partition with p.parts.count 1 = 0, (T (p.parts.sup : ℤ) : R[T;T⁻¹]) =
      coeff N ((1 - X) * partCountGenFun (T 1 : R[T;T⁻¹]) + PowerSeries.C (1 - T 1) * X) := by
  rcases N with _ | M
  · simp [T_zero]
  · have h := sum_filter_add_sum_filter_not univ (fun p : (M + 1).Partition ↦ 1 ∈ p.parts)
      fun p ↦ (T (p.parts.sup : ℤ) : R[T;T⁻¹])
    simp only [Multiset.count_eq_zero, sum_filter_one_mem_T_sup, sum_T_sup_eq_coeff] at h ⊢
    rw [eq_sub_of_add_eq' h]
    simp only [map_add, map_sub, sub_mul, one_mul, coeff_succ_X_mul, coeff_C_mul, coeff_X]
    split_ifs <;> first | omega | ring

/-! ### The two sums over the number of ones -/

/-- The term `o` of the vector crank series: `(1 - X) / (z X; X)_∞` for `o = 0`, and
`z^{-o} X^o G_o` otherwise. -/
private noncomputable def vectorCrankTerm (o : ℕ) : R[T;T⁻¹]⟦X⟧ :=
  if o = 0 then (1 - X) * partCountGenFun (T 1)
  else PowerSeries.C (T (-o)) * (X ^ o * crankSeries o)

/-- The contribution of the partitions with `o` parts equal to `1` to the crank series. -/
private noncomputable def crankTerm (o : ℕ) : R[T;T⁻¹]⟦X⟧ :=
  vectorCrankTerm o + if o = 0 then PowerSeries.C (1 - T 1) * X else 0

private theorem coeff_crankGenFun_eq_sum_crankTerm (N : ℕ) :
    coeff N (crankGenFun R) = ∑ o ∈ range (N + 1), coeff N (crankTerm o) := by
  rw [coeff_crankGenFun, ← sum_fiberwise_of_maps_to (t := range (N + 1))
    (g := fun p : N.Partition ↦ p.parts.count 1) fun p _ ↦ mem_range.mpr
      (Nat.lt_succ_of_le ((Multiset.count_le_card 1 p.parts).trans (card_parts_le p)))]
  refine sum_congr rfl fun o _ ↦ ?_
  rcases eq_or_ne o 0 with rfl | ho
  · simp only [crankTerm, vectorCrankTerm, ite_true, ← sum_filter_count_one_eq_zero_eq_coeff]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [crank_of_one_notMem (Multiset.count_eq_zero.mp (mem_filter.mp hp).2)]
  · rw [crankTerm, vectorCrankTerm, ite_eq_right ho, ite_eq_right ho, add_zero, coeff_C_mul,
      ← sum_filter_count_one_eq_coeff N (by omega), mul_sum]
    refine sum_congr rfl fun p hp ↦ ?_
    have hc : p.parts.count 1 = o := (mem_filter.mp hp).2
    rw [crank_of_one_mem (Multiset.count_ne_zero.mp (hc ▸ ho)), hc, sub_eq_add_neg, T_add,
      mul_comm]

/-- The crank series is the sum of the contributions of the partitions with `o` ones. -/
private theorem hasSum_crankTerm [TopologicalSpace R[T;T⁻¹]] :
    HasSum crankTerm (crankGenFun R) := by
  refine (hasSum_iff_hasSum_coeff _).mpr fun N ↦ ?_
  rw [coeff_crankGenFun_eq_sum_crankTerm]
  refine hasSum_sum_of_ne_finset_zero fun o ho ↦ ?_
  have hN : N < o := by simpa using ho
  rw [crankTerm, vectorCrankTerm, ite_eq_right (by omega), ite_eq_right (by omega), add_zero,
    coeff_C_mul, coeff_X_pow_mul', ite_eq_right (by omega), mul_zero]

/-- The formal q-binomial theorem with numerator parameter `z X` and argument `z⁻¹ X`, multiplied
by `(1 - X) / (z X; X)_∞`, expands the vector crank series. -/
private theorem hasSum_vectorCrankTerm [TopologicalSpace R[T;T⁻¹]] [DiscreteTopology R[T;T⁻¹]] :
    HasSum vectorCrankTerm (VectorPartition.genFun R) := by
  set F := partCountGenFun (T 1 : R[T;T⁻¹])
  have hF : F * formalQPochhammerTail (T 1) = 1 := partCountGenFun_mul_formalQPochhammerTail _
  have hq :=
    TauCeti.hasSum_qPochhammer_mul_pow_mul_invOfUnit_qPochhammer (T 1 : R[T;T⁻¹]) (T (-1)) 1
  rw [← T_add, add_neg_cancel, T_zero, map_one, one_mul, pow_one, qPochhammer_one] at hq
  convert hq.mul_left ((1 - X) * F) using 1
  · funext n
    have hu : qPochhammer (X : R[T;T⁻¹]⟦X⟧) X n * (qPochhammer X X n).invOfUnit 1 = 1 :=
      mul_invOfUnit _ _ (by simp [qPochhammer_def, map_prod])
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [vectorCrankTerm, ite_true]
      simp only [qPochhammer_zero, one_mul, pow_zero] at hu ⊢
      rw [hu, mul_one]
    · have hG := crankSeries_mul (R := R) n (by omega)
      rw [vectorCrankTerm, ite_eq_right hn, mul_pow, ← map_pow, T_pow, mul_neg_one]
      linear_combination
        (PowerSeries.C (T (-n : ℤ)) * X ^ n * F * (qPochhammer X X n).invOfUnit 1) * hG -
          (PowerSeries.C (T (-n : ℤ)) * X ^ n * crankSeries n * qPochhammer X X n *
            (qPochhammer X X n).invOfUnit 1) * hF -
          (PowerSeries.C (T (-n : ℤ)) * X ^ n * crankSeries n) * hu
  · have hv := mul_invOfUnit (formalQPochhammerTail (T 1 : R[T;T⁻¹]) *
      formalQPochhammerTail (T (-1))) 1 (by simp)
    have hw := mul_invOfUnit ((1 - X) * formalQPochhammerTail (T (-1) : R[T;T⁻¹])) 1 (by simp)
    rw [VectorPartition.genFun_eq_formalQPochhammerTail_mul_invOfUnit]
    set t₁ := formalQPochhammerTail (1 : R[T;T⁻¹])
    set v := (formalQPochhammerTail (T 1 : R[T;T⁻¹]) * formalQPochhammerTail (T (-1))).invOfUnit 1
    set w := ((1 - X) * formalQPochhammerTail (T (-1) : R[T;T⁻¹])).invOfUnit 1
    linear_combination ((1 - X) * F * t₁ * w) * hv -
      (t₁ * v * (1 - X) * formalQPochhammerTail (T (-1)) * w) * hF - (t₁ * v) * hw

/-! ### The crank generating function -/

variable (R) in
/-- **The crank generating function** of Andrews and Garvan:
`C(z; X) = V(z; X) + (1 - z) X`, where `V(z; X) = (X; X)_∞ / ((z X; X)_∞ (z⁻¹ X; X)_∞)` is the
signed vector crank series. -/
theorem crankGenFun_eq_vectorPartition_genFun_add :
    crankGenFun R = VectorPartition.genFun R + PowerSeries.C (1 - T 1) * X := by
  let _ : TopologicalSpace R[T;T⁻¹] := ⊥
  have _ : DiscreteTopology R[T;T⁻¹] := ⟨rfl⟩
  exact hasSum_crankTerm.unique (hasSum_vectorCrankTerm.add (hasSum_ite_eq 0 _))

/-- **Away from degree one, the crank series is the vector crank series.** -/
theorem coeff_crankGenFun_of_ne_one {n : ℕ} (hn : n ≠ 1) :
    coeff n (crankGenFun R) = coeff n (VectorPartition.genFun R) := by
  rw [crankGenFun_eq_vectorPartition_genFun_add, map_add, coeff_C_mul, coeff_X, ite_eq_right hn,
    mul_zero, add_zero]

/-- **For `n ≠ 1`, the number of partitions of `n` with crank `-m` equals the number with crank
`m`.** The hypothesis is needed: the only partition of `1` has crank `-1`. -/
theorem card_filter_crank_eq_neg {n : ℕ} (hn : n ≠ 1) (m : ℤ) :
    #{p : n.Partition | p.crank = -m} = #{p : n.Partition | p.crank = m} := by
  have h : invert (coeff n (crankGenFun ℤ)) = coeff n (crankGenFun ℤ) := by
    rw [coeff_crankGenFun_of_ne_one hn, VectorPartition.invert_coeff_genFun]
  simpa only [invert_apply, coeff_coeff_crankGenFun, Nat.cast_inj] using
    congrArg (fun f : ℤ[T;T⁻¹] ↦ f.coeff m) h

/-- **The crank coefficients away from degree one are symmetric under `z ↦ z⁻¹`.** At `n = 1` the
coefficient is `z⁻¹`. -/
theorem invert_coeff_crankGenFun_of_ne_one {S : Type*} [CommSemiring S] {n : ℕ} (hn : n ≠ 1) :
    invert (coeff n (crankGenFun S)) = coeff n (crankGenFun S) := by
  ext m
  rw [invert_apply, coeff_coeff_crankGenFun, coeff_coeff_crankGenFun, card_filter_crank_eq_neg hn]

end Nat.Partition

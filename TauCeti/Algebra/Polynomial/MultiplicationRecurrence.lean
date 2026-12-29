/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Sequence

/-!
# Polynomial witnesses from a multiplication recurrence

Suppose `v 0 = 1` and `x * v j = ∑ k, a j k • v k`, where `a j k = 0` for `k > j + 1`
and `a j (j+1) ≠ 0` for `j < d`. Then `TauCeti.exists_aeval_of_mul_recurrence` expresses
each `v k` as a polynomial of degree `k` in `x`. This gives the polynomials for the adjacency
matrices of metric schemes and the columns of the dual eigenmatrix of cometric schemes.

For the converse, `LinearMap.apply_eq_zero_iff_natDegree_lt` detects the degree of a polynomial
using a functional that picks out one member of a family of successive degrees.
-/

public section

open Finset Polynomial

namespace TauCeti

variable {F A : Type*} [Field F] [Ring A] [Algebra F A] {d : ℕ}
    {x : A} {v : Fin (d + 1) → A} {a : Fin (d + 1) → Fin (d + 1) → F}

private theorem exists_aeval_le_of_mul_recurrence (hzero : v 0 = 1)
    (hstep : ∀ j k : Fin (d + 1), (k : ℕ) = j + 1 →
      x * v j = ∑ l ∈ univ.filter (fun l : Fin (d + 1) => (l : ℕ) ≤ j), a j l • v l +
        a j k • v k)
    (hne : ∀ j k : Fin (d + 1), (k : ℕ) = j + 1 → a j k ≠ 0) :
    ∀ n : ℕ, ∃ f : Fin (d + 1) → F[X], ∀ l : Fin (d + 1), (l : ℕ) ≤ n →
      (f l).natDegree = l ∧ f l ≠ 0 ∧ aeval x (f l) = v l
  | 0 => by
    refine ⟨fun _ => 1, fun l hl => ?_⟩
    obtain rfl : l = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    exact ⟨natDegree_one, one_ne_zero, (map_one _).trans hzero.symm⟩
  | n + 1 => by
    obtain ⟨f, hf⟩ := exists_aeval_le_of_mul_recurrence hzero hstep hne n
    by_cases hn : n + 1 ≤ d
    swap
    · exact ⟨f, fun l hl => hf l (by omega)⟩
    set J : Fin (d + 1) := ⟨n, by omega⟩
    set K : Fin (d + 1) := ⟨n + 1, by omega⟩
    set c := a J K
    have hc : c ≠ 0 := hne J K rfl
    set q : F[X] := X * f J - ∑ l ∈ univ.filter (fun l : Fin (d + 1) => (l : ℕ) ≤ J),
      a J l • f l
    have hfJ := (hf J le_rfl).2.1
    have hfJdeg : (f J).natDegree = n := (hf J le_rfl).1
    have hq : q.natDegree = n + 1 := by
      have hsum : (∑ l ∈ univ.filter (fun l : Fin (d + 1) => (l : ℕ) ≤ J),
          a J l • f l).natDegree ≤ n :=
        natDegree_sum_le_of_forall_le _ _ fun l hl =>
          (natDegree_smul_le _ _).trans ((hf l (mem_filter.1 hl).2).1.le.trans (mem_filter.1 hl).2)
      rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_mul hfJ, hfJdeg]
      rw [natDegree_X_mul hfJ, hfJdeg]
      omega
    have haeval : aeval x q = c • v K := by
      have hsum : aeval x (∑ l ∈ univ.filter (fun l : Fin (d + 1) => (l : ℕ) ≤ J),
          a J l • f l) =
          ∑ l ∈ univ.filter (fun l : Fin (d + 1) => (l : ℕ) ≤ J),
            a J l • v l := by
        rw [map_sum]
        exact sum_congr rfl fun l hl => by rw [map_smul, (hf l (mem_filter.1 hl).2).2.2]
      rw [map_sub, map_mul, aeval_X, (hf J le_rfl).2.2, hstep J K rfl, hsum,
        add_sub_cancel_left]
    refine ⟨fun l => if (l : ℕ) ≤ n then f l else c⁻¹ • q, fun l hl => ?_⟩
    rcases Nat.lt_or_ge n l with hl' | hl'
    · obtain rfl : l = K := Fin.ext (by simp only [K]; omega)
      simp only [K, show ¬n + 1 ≤ n by omega, ↓reduceIte]
      have hdeg := (natDegree_smul q (inv_ne_zero hc)).trans hq
      rw [map_smul, haeval, smul_smul, inv_mul_cancel₀ hc, one_smul]
      exact ⟨hdeg, fun h0 => by rw [h0, natDegree_zero] at hdeg; omega, rfl⟩
    · simp only [hl', ↓reduceIte]
      exact hf l hl'

/-- If `v 0 = 1` and multiplication by `x` sends each `v j` to a combination of terms
through `v (j+1)` with nonzero last coefficient, each `v k` is a degree-`k` polynomial in `x`. -/
theorem exists_aeval_of_mul_recurrence (hzero : v 0 = 1)
    (hmul : ∀ j, x * v j = ∑ k, a j k • v k)
    (hlt : ∀ j k : Fin (d + 1), (j : ℕ) + 1 < k → a j k = 0)
    (hne : ∀ j k : Fin (d + 1), (k : ℕ) = j + 1 → a j k ≠ 0) :
    ∃ f : Fin (d + 1) → F[X], ∀ k, (f k).natDegree = k ∧ aeval x (f k) = v k := by
  have hstep (j K : Fin (d + 1)) (hK : (K : ℕ) = j + 1) :
      x * v j = ∑ k ∈ univ.filter (fun k : Fin (d + 1) => (k : ℕ) ≤ j), a j k • v k +
        a j K • v K := by
    rw [hmul, ← sum_filter_add_sum_filter_not univ (fun k : Fin (d + 1) => (k : ℕ) ≤ j)]
    congr 1
    refine sum_eq_single_of_mem K (by simp; omega) fun k hk hkK => ?_
    simp only [mem_filter, mem_univ, true_and, not_le] at hk
    rw [hlt j k (by omega), zero_smul]
  obtain ⟨f, hf⟩ := exists_aeval_le_of_mul_recurrence hzero hstep hne d
  exact ⟨f, fun k => ⟨(hf k (by omega)).1, (hf k (by omega)).2.2⟩⟩

/-- If `L` picks out the `k`th polynomial of a family of nonzero polynomials of successive
degrees, then among nonzero polynomials of degree at most `k` it kills exactly those of
degree strictly less than `k`. -/
theorem _root_.LinearMap.apply_eq_zero_iff_natDegree_lt (L : F[X] →ₗ[F] F)
    {q : Fin (d + 1) → F[X]} {k : Fin (d + 1)} {c : F}
    (hq : ∀ i, (q i).natDegree = i) (hne : ∀ i, q i ≠ 0)
    (hL : ∀ i, L (q i) = if k = i then c else 0) (hc : c ≠ 0)
    {p : F[X]} (hp : p ≠ 0) (hle : p.natDegree ≤ k) :
    L p = 0 ↔ p.natDegree < k := by
  let S : Polynomial.Sequence F :=
    ⟨fun i => if hi : i < d + 1 then q ⟨i, hi⟩ else X ^ i, by
      intro i
      split
      · rename_i hi
        rw [degree_eq_natDegree (hne ⟨i, hi⟩), hq]
      · exact degree_X_pow i⟩
  let a := c / (q k).leadingCoeff
  have hk := leadingCoeff_ne_zero.mpr (hne k)
  have heq : L p = (a • lcoeff F k) p := by
    refine LinearMap.eqOn_span (s := S '' Set.Iic k.val) ?_ ?_
    · rintro _ ⟨i, hi, rfl⟩
      rw [Set.mem_Iic] at hi
      have hid := hi.trans_lt k.isLt
      rw [show S i = q ⟨i, hid⟩ from dite_eq_left hid, hL, LinearMap.smul_apply,
        smul_eq_mul, lcoeff_apply]
      rcases hi.eq_or_lt with rfl | hlt
      · simp only [Fin.eta, ↓reduceIte]
        rw [show (q k).coeff k = (q k).leadingCoeff by rw [← coeff_natDegree, hq],
          div_mul_cancel₀ _ hk]
      · rw [ite_eq_right (Ne.symm (Fin.ne_of_lt hlt)), coeff_eq_zero_of_natDegree_lt
          (by rw [hq]; exact hlt), mul_zero]
    · rw [S.span_degreeLE (fun i _ => (leadingCoeff_ne_zero.mpr (S.ne_zero i)).isUnit)]
      exact mem_degreeLE.mpr (degree_le_of_natDegree_le hle)
  rw [heq, LinearMap.smul_apply, smul_eq_mul, lcoeff_apply, mul_eq_zero,
    or_iff_right (div_ne_zero hc hk)]
  refine ⟨fun h => hle.lt_of_ne fun e => ?_, coeff_eq_zero_of_natDegree_lt⟩
  rw [← e, coeff_natDegree] at h
  exact leadingCoeff_ne_zero.mpr hp h

end TauCeti

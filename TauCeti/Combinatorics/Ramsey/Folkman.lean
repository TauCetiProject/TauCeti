/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Ramsey.Deuber
public import TauCeti.Combinatorics.VanDerWaerden

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.NormNum

/-!
# Folkman's theorem and finite products

Every finite colouring of the positive integers has `m` distinct positive integers all of whose
nonempty subset sums have one colour (Folkman, Rado and Sanders). We derive it from Deuber's
theorem for `(m, 1, 1)`-sets: the subset sum `∑ i ∈ I, x i` of the generators lies in the row of
`min I`, and positivity of the set makes the generators superincreasing, hence distinct.

## Main definitions

* `TauCeti.IsFolkmanBound m κ n`: every colouring `χ : ℕ → κ` has distinct positive `x : Fin m → ℕ`
  with `∑ i, x i ≤ n` all of whose nonempty subset sums have one colour.
* `TauCeti.folkmanNumber m κ`: the least such `n`.

## Main results

* `TauCeti.sum_mem_mpcRow_min'`: a nonempty subset sum lies in the row of its least index.
* `TauCeti.exists_superincreasing_finsetSum_mono`: the strong form, with superincreasing generators
  and total at most `mpcNumber m 1 1 κ`.
* `TauCeti.exists_finsetSum_color_eq_of_min_eq`: the min-colour form, with total at most
  `mpcRowMonoNumber m 1 1 κ`.
* `TauCeti.isFolkmanBound_iff_folkmanNumber_le`, `TauCeti.folkmanNumber_le_mpcNumber`.
* `TauCeti.exists_injective_finsetProd_mono`: the product form, with powers of `2`.
* Checks: `TauCeti.folkmanNumber_one`, `TauCeti.folkmanNumber_two_fin_one`,
  `TauCeti.mpcRowMonoNumber_two_one_one_fin_two_le`, `TauCeti.eq_two_of_one_lt_of_prod_le`.

## References

* D. Chua, *Part III — Ramsey Theory*, notes of lectures by B. P. Narayanan, University of
  Cambridge, Lent 2017, §3, Corollary (Finite sum theorem), p. 35.
-/

public section

open Finset Combinatorics

namespace TauCeti

variable {m n : ℕ} {κ : Type*}

/-- A length `n` is a Folkman bound for `m` and colours `κ` if every colouring has `m` distinct
positive integers with sum at most `n` all of whose nonempty subset sums have one colour. -/
def IsFolkmanBound (m : ℕ) (κ : Type*) (n : ℕ) : Prop :=
  ∀ χ : ℕ → κ, ∃ x : Fin m → ℕ, Function.Injective x ∧ (∀ i, 0 < x i) ∧ ∑ i, x i ≤ n ∧
    ∀ I J : Finset (Fin m), I.Nonempty → J.Nonempty → χ (∑ i ∈ I, x i) = χ (∑ i ∈ J, x i)

/-- The defining condition for a Folkman bound. -/
theorem isFolkmanBound_iff : IsFolkmanBound m κ n ↔ ∀ χ : ℕ → κ, ∃ x : Fin m → ℕ,
    Function.Injective x ∧ (∀ i, 0 < x i) ∧ ∑ i, x i ≤ n ∧
      ∀ I J : Finset (Fin m), I.Nonempty → J.Nonempty → χ (∑ i ∈ I, x i) = χ (∑ i ∈ J, x i) :=
  Iff.rfl

/-- The Folkman number: the least Folkman bound, or `0` if there is none. -/
noncomputable def folkmanNumber (m : ℕ) (κ : Type*) : ℕ := sInf {n | IsFolkmanBound m κ n}

/-- The Folkman number is the infimum of the bounds. -/
theorem folkmanNumber_eq_sInf (m : ℕ) (κ : Type*) :
    folkmanNumber m κ = sInf {n | IsFolkmanBound m κ n} := by
  rfl

/-- Any Folkman bound is at least the Folkman number. -/
theorem IsFolkmanBound.folkmanNumber_le (h : IsFolkmanBound m κ n) : folkmanNumber m κ ≤ n :=
  (folkmanNumber_eq_sInf m κ).trans_le (Nat.sInf_le h)

/-- Lengthening the interval preserves a Folkman bound. -/
theorem IsFolkmanBound.mono {M : ℕ} (h : IsFolkmanBound m κ n) (hnM : n ≤ M) :
    IsFolkmanBound m κ M := fun χ ↦ by
  obtain ⟨x, hx, hpos, hsum, hχ⟩ := h χ
  exact ⟨x, hx, hpos, hsum.trans hnM, hχ⟩

/-- **Subset sums lie in rows**: the sum of the generators over a nonempty `I` lies in the row of
`min I` of the `(m, 1, 1)`-set. -/
theorem sum_mem_mpcRow_min' (x : Fin m → ℤ) (I : Finset (Fin m)) (hI : I.Nonempty) :
    ∑ i ∈ I, x i ∈ mpcRow 1 1 x (I.min' hI) := by
  classical
  refine mem_mpcRow.2 ⟨fun i ↦ if i ∈ I then 1 else 0, fun i hi ↦ ?_, by simp [I.min'_mem hI],
    fun i _ ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
  · exact ite_eq_right_iff.2 fun h ↦ absurd (I.min'_le i h) (not_le.2 hi)
  · simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]

/-- Superincreasing families of naturals are strictly decreasing. -/
theorem strictAnti_of_sum_Ioi_lt {x : Fin m → ℕ} (hx : ∀ i, ∑ j ∈ Ioi i, x j < x i) :
    StrictAnti x := fun i _ hij ↦
  (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_Ioi.2 hij)).trans_lt (hx i)

/-- The generators of an `(m, 1, 1)`-set inside `[1, n]` are superincreasing positive integers whose
nonempty subset sums lie in `[1, n]`. -/
theorem exists_natCast_eq_of_forall_mem_mpcSet {x : Fin m → ℤ}
    (hx : ∀ z ∈ mpcSet 1 1 x, 1 ≤ z ∧ z ≤ n) :
    ∃ y : Fin m → ℕ, (∀ i, (y i : ℤ) = x i) ∧ (∀ i, 0 < y i) ∧
      (∀ i, ∑ j ∈ Ioi i, y j < y i) ∧ ∑ i, y i ≤ n := by
  have hpos := lt_of_mpcSet_pos fun z hz ↦ (hx z hz).1
  have hy (i : Fin m) : ((x i).toNat : ℤ) = x i := Int.toNat_of_nonneg (hpos i).1.le
  have hsum (I : Finset (Fin m)) : ((∑ i ∈ I, (x i).toNat : ℕ) : ℤ) = ∑ i ∈ I, x i := by
    rw [Nat.cast_sum]
    exact sum_congr rfl fun i _ ↦ hy i
  refine ⟨fun i ↦ (x i).toNat, hy, fun i ↦ Int.lt_toNat.2 (hpos i).1, fun i ↦ ?_, ?_⟩
  · have h := (hpos i).2
    simp only [Nat.cast_one, one_mul] at h
    have h' := (hsum (Ioi i)).trans_lt h
    rw [← hy i] at h'
    exact_mod_cast h'
  · rcases (univ : Finset (Fin m)).eq_empty_or_nonempty with he | he
    · simp [he]
    · exact_mod_cast (hsum univ).trans_le
        (hx _ (mpcRow_subset_mpcSet x _ (sum_mem_mpcRow_min' x univ he))).2

/-- From an `(m, 1, 1)` bound: superincreasing generators with total at most `n` and all nonempty
subset sums of one colour. -/
theorem IsMPCBound.exists_superincreasing (h : IsMPCBound m 1 1 κ n) (χ : ℕ → κ) :
    ∃ x : Fin m → ℕ, (∀ i, 0 < x i) ∧ (∀ i, ∑ j ∈ Ioi i, x j < x i) ∧ ∑ i, x i ≤ n ∧
      ∀ I J : Finset (Fin m), I.Nonempty → J.Nonempty → χ (∑ i ∈ I, x i) = χ (∑ i ∈ J, x i) := by
  obtain ⟨x, hx, hχ⟩ := isMPCBound_iff.1 h χ
  obtain ⟨y, hy, hpos, hsup, hsum⟩ := exists_natCast_eq_of_forall_mem_mpcSet hx
  refine ⟨y, hpos, hsup, hsum, fun I J hI hJ ↦ ?_⟩
  have hcast (K : Finset (Fin m)) : ∑ i ∈ K, x i = ((∑ i ∈ K, y i : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    exact sum_congr rfl fun i _ ↦ (hy i).symm
  have := hχ _ (mpcRow_subset_mpcSet x _ (sum_mem_mpcRow_min' x I hI))
    _ (mpcRow_subset_mpcSet x _ (sum_mem_mpcRow_min' x J hJ))
  rwa [hcast I, hcast J, Int.toNat_natCast, Int.toNat_natCast] at this

/-- From a row-monochromatic `(m, 1, 1)` bound: superincreasing generators with total at most `n`
such that the colour of a nonempty subset sum depends only on its least index. -/
theorem IsMPCRowMonoBound.exists_superincreasing (h : IsMPCRowMonoBound m 1 1 κ n) (χ : ℕ → κ) :
    ∃ x : Fin m → ℕ, (∀ i, 0 < x i) ∧ (∀ i, ∑ j ∈ Ioi i, x j < x i) ∧ ∑ i, x i ≤ n ∧
      ∀ (I J : Finset (Fin m)) (hI : I.Nonempty) (hJ : J.Nonempty), I.min' hI = J.min' hJ →
        χ (∑ i ∈ I, x i) = χ (∑ i ∈ J, x i) := by
  obtain ⟨x, hx, hχ⟩ := isMPCRowMonoBound_iff.1 h χ
  obtain ⟨y, hy, hpos, hsup, hsum⟩ := exists_natCast_eq_of_forall_mem_mpcSet hx
  refine ⟨y, hpos, hsup, hsum, fun I J hI hJ hIJ ↦ ?_⟩
  have hcast (K : Finset (Fin m)) : ∑ i ∈ K, x i = ((∑ i ∈ K, y i : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    exact sum_congr rfl fun i _ ↦ (hy i).symm
  have := hχ _ _ (sum_mem_mpcRow_min' x I hI) _ (hIJ ▸ sum_mem_mpcRow_min' x J hJ)
  rwa [hcast I, hcast J, Int.toNat_natCast, Int.toNat_natCast] at this

/-- An `(m, 1, 1)` bound is a Folkman bound. -/
theorem IsMPCBound.isFolkmanBound (h : IsMPCBound m 1 1 κ n) : IsFolkmanBound m κ n := fun χ ↦ by
  obtain ⟨x, hpos, hsup, hsum, hχ⟩ := h.exists_superincreasing χ
  exact ⟨x, (strictAnti_of_sum_Ioi_lt hsup).injective, hpos, hsum, hχ⟩

/-- **Folkman's theorem, strong form**: every finite colouring has superincreasing positive
`x : Fin m → ℕ` with `∑ i, x i ≤ mpcNumber m 1 1 κ` all of whose nonempty subset sums have one
colour. -/
theorem exists_superincreasing_finsetSum_mono [Finite κ] (m : ℕ) (χ : ℕ → κ) :
    ∃ x : Fin m → ℕ, (∀ i, 0 < x i) ∧ (∀ i, ∑ j ∈ Ioi i, x j < x i) ∧
      ∑ i, x i ≤ mpcNumber m 1 1 κ ∧
      ∀ I J : Finset (Fin m), I.Nonempty → J.Nonempty → χ (∑ i ∈ I, x i) = χ (∑ i ∈ J, x i) :=
  ((isMPCBound_iff_mpcNumber_le le_rfl).2 le_rfl).exists_superincreasing χ

/-- **Folkman's theorem, min-colour form**: every finite colouring has superincreasing positive
`x : Fin m → ℕ` with `∑ i, x i ≤ mpcRowMonoNumber m 1 1 κ` such that the colour of a nonempty
subset sum depends only on its least index. -/
theorem exists_finsetSum_color_eq_of_min_eq [Finite κ] (m : ℕ) (χ : ℕ → κ) :
    ∃ x : Fin m → ℕ, (∀ i, 0 < x i) ∧ (∀ i, ∑ j ∈ Ioi i, x j < x i) ∧
      ∑ i, x i ≤ mpcRowMonoNumber m 1 1 κ ∧
      ∀ (I J : Finset (Fin m)) (hI : I.Nonempty) (hJ : J.Nonempty), I.min' hI = J.min' hJ →
        χ (∑ i ∈ I, x i) = χ (∑ i ∈ J, x i) :=
  ((isMPCRowMonoBound_iff_mpcRowMonoNumber_le le_rfl).2 le_rfl).exists_superincreasing χ

/-- The Folkman number is at most the `(m, 1, 1)` number. -/
theorem folkmanNumber_le_mpcNumber [Finite κ] (m : ℕ) : folkmanNumber m κ ≤ mpcNumber m 1 1 κ :=
  ((isMPCBound_iff_mpcNumber_le le_rfl).2 le_rfl).isFolkmanBound.folkmanNumber_le

/-- **Folkman's theorem in finite form**: for finitely many colours, the Folkman bounds are
exactly the lengths at least the Folkman number. -/
theorem isFolkmanBound_iff_folkmanNumber_le [Finite κ] (m n : ℕ) :
    IsFolkmanBound m κ n ↔ folkmanNumber m κ ≤ n := by
  refine ⟨IsFolkmanBound.folkmanNumber_le, fun h ↦ ?_⟩
  have hne : {n | IsFolkmanBound m κ n}.Nonempty :=
    ⟨_, ((isMPCBound_iff_mpcNumber_le le_rfl).2 le_rfl).isFolkmanBound⟩
  exact (Nat.sInf_mem hne).mono h

/-- **Finite products**: every finite colouring has distinct powers of `2`, each greater than `1`,
with product at most `2 ^ folkmanNumber m κ`, all of whose nonempty subset products have one
colour. Apply Folkman's theorem to `t ↦ χ (2 ^ t)`. -/
theorem exists_injective_finsetProd_mono [Finite κ] (m : ℕ) (χ : ℕ → κ) :
    ∃ x : Fin m → ℕ, Function.Injective x ∧ (∀ i, 1 < x i ∧ ∃ e, x i = 2 ^ e) ∧
      ∏ i, x i ≤ 2 ^ folkmanNumber m κ ∧
      ∀ I J : Finset (Fin m), I.Nonempty → J.Nonempty → χ (∏ i ∈ I, x i) = χ (∏ i ∈ J, x i) := by
  obtain ⟨y, hy, hpos, hsum, hχ⟩ :=
    (isFolkmanBound_iff_folkmanNumber_le m _).2 le_rfl fun t ↦ χ (2 ^ t)
  refine ⟨fun i ↦ 2 ^ y i, (Nat.pow_right_injective le_rfl).comp hy,
    fun i ↦ ⟨Nat.one_lt_two_pow (hpos i).ne', y i, rfl⟩, ?_, fun I J hI hJ ↦ ?_⟩
  · rw [prod_pow_eq_pow_sum]
    exact Nat.pow_le_pow_right two_pos hsum
  · simp only [prod_pow_eq_pow_sum]
    exact hχ I J hI hJ

/-- No Folkman bound for `m ≥ 1` is below `1`: the generators are positive. -/
theorem IsFolkmanBound.one_le [Nonempty κ] (h : IsFolkmanBound (m + 1) κ n) : 1 ≤ n := by
  obtain ⟨x, -, hpos, hsum, -⟩ := h fun _ ↦ Classical.arbitrary κ
  exact (hpos 0).trans_le ((single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ 0)).trans hsum)

/-- Check: for nonempty `κ`, the Folkman number for `m = 1` is `1`. -/
theorem folkmanNumber_one [Nonempty κ] : folkmanNumber 1 κ = 1 := by
  have hb : IsFolkmanBound 1 κ 1 := fun χ ↦ ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _,
    fun _ ↦ one_pos, by simp, fun I J hI hJ ↦ by rw [hI.eq_univ, hJ.eq_univ]⟩
  have hmem := Nat.sInf_mem (⟨1, hb⟩ : {n | IsFolkmanBound 1 κ n}.Nonempty)
  rw [← folkmanNumber_eq_sInf] at hmem
  exact le_antisymm hb.folkmanNumber_le (IsFolkmanBound.one_le (m := 0) hmem)

/-- Check: with one colour and `m = 2`, the Folkman number is `3`, attained by `1, 2, 3`; two
distinct positive integers have sum at least `3`. -/
theorem folkmanNumber_two_fin_one : folkmanNumber 2 (Fin 1) = 3 := by
  have hb : IsFolkmanBound 2 (Fin 1) 3 := fun χ ↦
    ⟨![2, 1], by decide, by decide, by simp [Fin.sum_univ_two], fun _ _ _ _ ↦ Subsingleton.elim _ _⟩
  refine le_antisymm hb.folkmanNumber_le ?_
  have hne : {n | IsFolkmanBound 2 (Fin 1) n}.Nonempty := ⟨3, hb⟩
  have hmem := Nat.sInf_mem hne
  rw [← folkmanNumber_eq_sInf] at hmem
  obtain ⟨x, hinj, hpos, hsum, -⟩ := hmem fun _ ↦ 0
  have h01 : x 0 ≠ x 1 := fun h ↦ absurd (hinj h) (by decide)
  rw [Fin.sum_univ_two] at hsum
  have := hpos 0
  have := hpos 1
  omega

/-- Check: with two colours, the row-monochromatic `(2, 1, 1)` number is at most `vdWNumber 3`. -/
theorem mpcRowMonoNumber_two_one_one_fin_two_le :
    mpcRowMonoNumber 2 1 1 (Fin 2) ≤ vdWNumber 3 (Fin 2) := by
  simpa [mpcRowMonoNumber_one] using mpcRowMonoNumber_succ_le (κ := Fin 2) 1 1 1

/-- Check: for `m = 1` the single product is `2`, since `2 ^ folkmanNumber 1 κ = 2`. -/
theorem eq_two_of_one_lt_of_prod_le [Nonempty κ] {x : Fin 1 → ℕ} (h1 : 1 < x 0)
    (h2 : ∏ i, x i ≤ 2 ^ folkmanNumber 1 κ) : x 0 = 2 := by
  rw [folkmanNumber_one, Fin.prod_univ_one] at h2
  omega

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Ramsey.Deuber

import TauCeti.Algebra.Order.BigOperators.Superincreasing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Folkman's theorem and finite products

Every finite colouring of the positive integers has `m` distinct positive integers all of whose
nonempty subset sums have one colour (Folkman, Rado and Sanders). We derive it from Deuber's
theorem for `(m, 1, 1)`-sets: the subset sum `∑ i ∈ I, x i` of the generators lies in the row of
`min I` (`finsetSum_mem_mpcRow`), and positivity of the set makes the generators superincreasing,
hence distinct.

## Main definitions

* `TauCeti.IsFolkmanBound m κ n`: every colouring `χ : ℕ → κ` has distinct positive `x : Fin m → ℕ`
  with `∑ i, x i ≤ n` all of whose nonempty subset sums have one colour.
* `TauCeti.folkmanNumber m κ`: the least such `n`.

## Main results

* `TauCeti.exists_superincreasing_finsetSum_mono`: the strong form, with superincreasing generators
  and total at most `mpcNumber m 1 1 κ`.
* `TauCeti.exists_finsetSum_color_eq_of_min_eq`: the min-colour form, with total at most
  `mpcRowMonoNumber m 1 1 κ`.
* `TauCeti.isFolkmanBound_iff_folkmanNumber_le`, `TauCeti.folkmanNumber_le_mpcNumber`.
* `TauCeti.isFolkmanBound_two_iff`: for `m = 2`, a Folkman bound asks for positive `y < x` with
  `x`, `y` and `x + y` of one colour.
* `TauCeti.exists_injective_finsetProd_mono`: the product form, with powers of `2`.
* Checks: `TauCeti.folkmanNumber_one`, `TauCeti.folkmanNumber_two_fin_one`,
  `TauCeti.eq_two_of_one_lt_of_prod_le_two_pow_folkmanNumber_one`.

## References

* D. Chua, *Part III — Ramsey Theory*, notes of lectures by B. P. Narayanan, University of
  Cambridge, Lent 2017, §3, Corollary (Finite sum theorem), p. 35.
-/

public section

open Finset Combinatorics

namespace TauCeti

variable {m n : ℕ} {κ : Type*}

/-- A natural `n` is a Folkman bound for `m` and colours `κ` if every colouring has `m` distinct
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

/-- Raising the bound on the total preserves a Folkman bound. -/
theorem IsFolkmanBound.mono {M : ℕ} (h : IsFolkmanBound m κ n) (hnM : n ≤ M) :
    IsFolkmanBound m κ M := fun χ ↦ by
  obtain ⟨x, hx, hpos, hsum, hχ⟩ := h χ
  exact ⟨x, hx, hpos, hsum.trans hnM, hχ⟩

/-- If some Folkman bound exists, the Folkman number is itself a Folkman bound. -/
theorem IsFolkmanBound.isFolkmanBound_folkmanNumber (h : IsFolkmanBound m κ n) :
    IsFolkmanBound m κ (folkmanNumber m κ) := by
  rw [folkmanNumber_eq_sInf]
  exact Nat.sInf_mem (s := {n | IsFolkmanBound m κ n}) ⟨n, h⟩

/-- With no generators there is nothing to colour, so every natural is a Folkman bound. -/
theorem isFolkmanBound_zero (κ : Type*) (n : ℕ) : IsFolkmanBound 0 κ n := fun _ ↦
  ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp, fun I _ hI _ ↦
    (hI.ne_empty (Subsingleton.elim I ∅)).elim⟩

/-- With no generators the Folkman number is `0`. -/
@[simp]
theorem folkmanNumber_zero (κ : Type*) : folkmanNumber 0 κ = 0 :=
  Nat.le_zero.1 (isFolkmanBound_zero κ 0).folkmanNumber_le

/-- The generators of an `(m, 1, 1)`-set inside `[1, n]` are the casts of superincreasing positive
integers with total at most `n`. -/
private theorem exists_natCast_eq_of_forall_mem_mpcSet {x : Fin m → ℤ}
    (hx : ∀ z ∈ mpcSet 1 1 x, 1 ≤ z ∧ z ≤ n) :
    ∃ y : Fin m → ℕ, (∀ K : Finset (Fin m), ((∑ i ∈ K, y i : ℕ) : ℤ) = ∑ i ∈ K, x i) ∧
      (∀ i, 0 < y i) ∧ (∀ i, ∑ j ∈ Ioi i, y j < y i) ∧ ∑ i, y i ≤ n := by
  have hpos := lt_of_mpcSet_pos fun z hz ↦ (hx z hz).1
  have hy (i : Fin m) : ((x i).toNat : ℤ) = x i := Int.toNat_of_nonneg (hpos i).1.le
  have hsum (I : Finset (Fin m)) : ((∑ i ∈ I, (x i).toNat : ℕ) : ℤ) = ∑ i ∈ I, x i := by
    rw [Nat.cast_sum]
    exact sum_congr rfl fun i _ ↦ hy i
  refine ⟨fun i ↦ (x i).toNat, hsum, fun i ↦ Int.lt_toNat.2 (hpos i).1, fun i ↦ ?_, ?_⟩
  · have h := (hpos i).2
    simp only [Nat.cast_one, one_mul] at h
    have h' := (hsum (Ioi i)).trans_lt h
    rw [← hy i] at h'
    exact_mod_cast h'
  · rcases (univ : Finset (Fin m)).eq_empty_or_nonempty with he | he
    · simp [he]
    · exact_mod_cast (hsum univ).trans_le
        (hx _ (mpcRow_subset_mpcSet x _ (finsetSum_mem_mpcRow le_rfl x univ he))).2

/-- From an `(m, 1, 1)` bound: superincreasing generators with total at most `n` and all nonempty
subset sums of one colour. -/
theorem IsMPCBound.exists_superincreasing (h : IsMPCBound m 1 1 κ n) (χ : ℕ → κ) :
    ∃ x : Fin m → ℕ, (∀ i, 0 < x i) ∧ (∀ i, ∑ j ∈ Ioi i, x j < x i) ∧ ∑ i, x i ≤ n ∧
      ∀ I J : Finset (Fin m), I.Nonempty → J.Nonempty → χ (∑ i ∈ I, x i) = χ (∑ i ∈ J, x i) := by
  obtain ⟨x, hx, hχ⟩ := isMPCBound_iff.1 h χ
  obtain ⟨y, hy, hpos, hsup, hsum⟩ := exists_natCast_eq_of_forall_mem_mpcSet hx
  refine ⟨y, hpos, hsup, hsum, fun I J hI hJ ↦ ?_⟩
  have := hχ _ (mpcRow_subset_mpcSet x _ (finsetSum_mem_mpcRow le_rfl x I hI))
    _ (mpcRow_subset_mpcSet x _ (finsetSum_mem_mpcRow le_rfl x J hJ))
  rwa [← hy I, ← hy J, Int.toNat_natCast, Int.toNat_natCast] at this

/-- From a row-monochromatic `(m, 1, 1)` bound: superincreasing generators with total at most `n`
such that the colour of a nonempty subset sum depends only on its least index. -/
theorem IsMPCRowMonoBound.exists_superincreasing (h : IsMPCRowMonoBound m 1 1 κ n) (χ : ℕ → κ) :
    ∃ x : Fin m → ℕ, (∀ i, 0 < x i) ∧ (∀ i, ∑ j ∈ Ioi i, x j < x i) ∧ ∑ i, x i ≤ n ∧
      ∀ (I J : Finset (Fin m)) (hI : I.Nonempty) (hJ : J.Nonempty), I.min' hI = J.min' hJ →
        χ (∑ i ∈ I, x i) = χ (∑ i ∈ J, x i) := by
  obtain ⟨x, hx, hχ⟩ := isMPCRowMonoBound_iff.1 h χ
  obtain ⟨y, hy, hpos, hsup, hsum⟩ := exists_natCast_eq_of_forall_mem_mpcSet hx
  refine ⟨y, hpos, hsup, hsum, fun I J hI hJ hIJ ↦ ?_⟩
  have := hχ _ _ (finsetSum_mem_mpcRow le_rfl x I hI) _ (hIJ ▸ finsetSum_mem_mpcRow le_rfl x J hJ)
  rwa [← hy I, ← hy J, Int.toNat_natCast, Int.toNat_natCast] at this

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

/-- **Folkman's theorem in finite form**: for finitely many colours, the Folkman bounds are
exactly the naturals at least the Folkman number. -/
theorem isFolkmanBound_iff_folkmanNumber_le [Finite κ] (m n : ℕ) :
    IsFolkmanBound m κ n ↔ folkmanNumber m κ ≤ n := by
  refine ⟨IsFolkmanBound.folkmanNumber_le, fun h ↦ ?_⟩
  exact ((isMPCBound_iff_mpcNumber_le le_rfl).2
    le_rfl).isFolkmanBound.isFolkmanBound_folkmanNumber.mono h

/-- **Finite products**: every finite colouring has distinct powers of `2`, each greater than `1`,
with product at most `2 ^ folkmanNumber m κ`, all of whose nonempty subset products have one
colour. -/
theorem exists_injective_finsetProd_mono [Finite κ] (m : ℕ) (χ : ℕ → κ) :
    ∃ x : Fin m → ℕ, Function.Injective x ∧ (∀ i, 1 < x i ∧ ∃ e, x i = 2 ^ e) ∧
      ∏ i, x i ≤ 2 ^ folkmanNumber m κ ∧
      ∀ I J : Finset (Fin m), I.Nonempty → J.Nonempty → χ (∏ i ∈ I, x i) = χ (∏ i ∈ J, x i) := by
  -- Apply Folkman's theorem to the colouring `t ↦ χ (2 ^ t)`.
  obtain ⟨y, hy, hpos, hsum, hχ⟩ :=
    (isFolkmanBound_iff_folkmanNumber_le m _).2 le_rfl fun t ↦ χ (2 ^ t)
  refine ⟨fun i ↦ 2 ^ y i, (Nat.pow_right_injective le_rfl).comp hy,
    fun i ↦ ⟨Nat.one_lt_two_pow (hpos i).ne', y i, rfl⟩, ?_, fun I J hI hJ ↦ ?_⟩
  · rw [prod_pow_eq_pow_sum]
    exact Nat.pow_le_pow_right two_pos hsum
  · simp only [prod_pow_eq_pow_sum]
    exact hχ I J hI hJ

/-- For nonempty `κ`, no Folkman bound for `m ≥ 1` is below `1`: the generators are positive. -/
theorem IsFolkmanBound.one_le [Nonempty κ] (h : IsFolkmanBound (m + 1) κ n) : 1 ≤ n := by
  obtain ⟨x, -, hpos, hsum, -⟩ := h fun _ ↦ Classical.arbitrary κ
  exact (hpos 0).trans_le ((single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ 0)).trans hsum)

/-- For `m = 1`, the single generator `1` shows that `1` is a Folkman bound for every `κ`. -/
theorem isFolkmanBound_one : IsFolkmanBound 1 κ 1 := fun _ ↦
  ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ one_pos, by simp,
    fun I J hI hJ ↦ by rw [hI.eq_univ, hJ.eq_univ]⟩

/-- For `m = 1` the Folkman number is at most `1`, for every `κ`. -/
theorem folkmanNumber_one_le : folkmanNumber 1 κ ≤ 1 :=
  isFolkmanBound_one.folkmanNumber_le

/-- Check: for nonempty `κ`, the Folkman number for `m = 1` is `1`. -/
@[simp]
theorem folkmanNumber_one [Nonempty κ] : folkmanNumber 1 κ = 1 :=
  le_antisymm folkmanNumber_one_le
    (IsFolkmanBound.one_le (m := 0) isFolkmanBound_one.isFolkmanBound_folkmanNumber)

/-- With infinitely many colours there is no Folkman bound for `m ≥ 2`: give distinct integers
distinct colours. -/
theorem not_isFolkmanBound_add_two [Infinite κ] (m n : ℕ) : ¬ IsFolkmanBound (m + 2) κ n := by
  intro h
  obtain ⟨x, hx, -, -, hχ⟩ := h (Infinite.natEmbedding κ)
  have h01 := hχ {0} {1} (singleton_nonempty _) (singleton_nonempty _)
  rw [sum_singleton, sum_singleton] at h01
  exact absurd (hx ((Infinite.natEmbedding κ).injective h01)) (by simp)

/-- The Folkman number is at most the `(m, 1, 1)` number, for every `κ`. -/
theorem folkmanNumber_le_mpcNumber (m : ℕ) : folkmanNumber m κ ≤ mpcNumber m 1 1 κ := by
  rcases finite_or_infinite κ with hκ | hκ
  · exact ((isMPCBound_iff_mpcNumber_le le_rfl).2 le_rfl).isFolkmanBound.folkmanNumber_le
  -- For infinitely many colours the Folkman number is `0`, `1`, or `0` for `m ≥ 2`.
  match m with
  | 0 => simp
  | 1 => simp
  | m + 2 =>
    have h : {n | IsFolkmanBound (m + 2) κ n} = ∅ :=
      Set.eq_empty_of_forall_notMem (not_isFolkmanBound_add_two m)
    rw [folkmanNumber_eq_sInf, h, Nat.sInf_empty]
    exact Nat.zero_le _

/-- The Folkman bounds for `m = 2`: a natural `n` is one exactly when every colouring has positive
integers `y < x` with `x + y ≤ n` such that `x`, `y` and `x + y` have one colour. These are the
three nonempty subset sums of the generators `x, y`. -/
theorem isFolkmanBound_two_iff : IsFolkmanBound 2 κ n ↔ ∀ χ : ℕ → κ, ∃ x y : ℕ,
    0 < y ∧ y < x ∧ x + y ≤ n ∧ χ y = χ x ∧ χ (x + y) = χ x := by
  refine forall_congr' fun χ ↦
    ⟨fun ⟨x, hx, hpos, hsum, hχ⟩ ↦ ?_, fun ⟨x, y, hy, hyx, hxy, h₁, h₂⟩ ↦ ?_⟩
  · -- The singletons and `univ` give the three subset sums `x 0`, `x 1`, `x 0 + x 1`.
    have h₀ := hχ {1} {0} (singleton_nonempty _) (singleton_nonempty _)
    have hu₀ := hχ univ {0} univ_nonempty (singleton_nonempty _)
    have hu₁ := hχ univ {1} univ_nonempty (singleton_nonempty _)
    simp only [sum_singleton, Fin.sum_univ_two] at h₀ hu₀ hu₁ hsum
    have h01 : x 0 ≠ x 1 := fun h ↦ absurd (hx h) (by decide)
    have := hpos 0
    have := hpos 1
    rcases Nat.lt_or_gt_of_ne h01 with h | h
    · exact ⟨x 1, x 0, by omega, h, by omega, h₀.symm, by rwa [add_comm]⟩
    · exact ⟨x 0, x 1, by omega, h, by omega, h₀, hu₀⟩
  · -- Every nonempty subset sum of `![x, y]` is `x`, `y` or `x + y`, all of the colour of `x`.
    have hsum (I : Finset (Fin 2)) (hI : I.Nonempty) : χ (∑ i ∈ I, ![x, y] i) = χ x := by
      have : ∀ I : Finset (Fin 2), I.Nonempty → I = {0} ∨ I = {1} ∨ I = univ := by decide
      rcases this I hI with rfl | rfl | rfl <;> simp [Fin.sum_univ_two, h₁, h₂]
    refine ⟨![x, y], ?_, ?_, by simpa [Fin.sum_univ_two] using hxy, fun I J hI hJ ↦
      (hsum I hI).trans (hsum J hJ).symm⟩
    · simp [Function.Injective, Fin.forall_fin_two, hyx.ne, hyx.ne']
    · simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      omega

/-- Check: with one colour and `m = 2`, the Folkman number is `3`, attained by the generators
`2, 1`. -/
theorem folkmanNumber_two_fin_one : folkmanNumber 2 (Fin 1) = 3 := by
  have hb : IsFolkmanBound 2 (Fin 1) 3 := fun χ ↦
    ⟨![2, 1], by decide, by decide, by simp [Fin.sum_univ_two], fun _ _ _ _ ↦ Subsingleton.elim _ _⟩
  refine le_antisymm hb.folkmanNumber_le ?_
  -- Two distinct positive integers have sum at least `3`.
  obtain ⟨x, hinj, hpos, hsum, -⟩ := hb.isFolkmanBound_folkmanNumber fun _ ↦ 0
  have h01 : x 0 ≠ x 1 := fun h ↦ absurd (hinj h) (by decide)
  rw [Fin.sum_univ_two] at hsum
  have := hpos 0
  have := hpos 1
  omega

/-- Check: for `m = 1` the single product is `2`, since `2 ^ folkmanNumber 1 κ ≤ 2`. -/
theorem eq_two_of_one_lt_of_prod_le_two_pow_folkmanNumber_one {x : Fin 1 → ℕ}
    (h1 : 1 < x 0) (h2 : ∏ i, x i ≤ 2 ^ folkmanNumber 1 κ) : x 0 = 2 := by
  rw [Fin.prod_univ_one] at h2
  have := h2.trans (Nat.pow_le_pow_right two_pos (folkmanNumber_one_le (κ := κ)))
  omega

end TauCeti

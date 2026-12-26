/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.HalesJewett

import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.IntervalCases

/-!
# Van der Waerden numbers

A length `n` is a van der Waerden bound for progressions of length `k` in colours `κ`
(`Combinatorics.IsVdWBound k κ n`) if every colouring `χ : ℕ → κ` has a monochromatic
`k`-term arithmetic progression with positive common difference inside `{1, …, n}`; the van der
Waerden number `Combinatorics.vdWNumber k κ` is the infimum of these lengths.

A Hales–Jewett bound gives a van der Waerden bound: colour a word `v : Fin n → Fin (k + 1)` by
`χ (1 + ∑ i, v i)`. Along a combinatorial line that varies exactly on a nonempty set `I` of
coordinates, this sum moves in steps of `#I ≥ 1` (`Combinatorics.Line.sum_val_apply`, in
`TauCeti.Combinatorics.HalesJewett`), so a monochromatic line gives a monochromatic progression in
`{1, …, k n + 1}`. With the Hales–Jewett numbers of `TauCeti.Combinatorics.HalesJewett`, this is
van der Waerden's theorem in finite form: for finitely many colours the van der Waerden bounds
are exactly the lengths at least `vdWNumber k κ`.

## Main results

* `Combinatorics.isVdWBound_of_isHJBound`: `IsHJBound (k + 1) κ n → IsVdWBound (k + 1) κ (k n + 1)`.
* `Combinatorics.isVdWBound_iff_vdWNumber_le`: for finitely many colours, `IsVdWBound k κ n` holds
  exactly when `vdWNumber k κ ≤ n`.
* `Combinatorics.vdWNumber_succ_le`: `vdWNumber (k + 1) κ ≤ k · hjNumber (k + 1) κ + 1`.
* `Combinatorics.vdWNumber_mono_left`, `Combinatorics.vdWNumber_le_of_injective`: monotonicity in
  the length of the progression and in the colours; `Combinatorics.vdWNumber_congr`: for finitely
  many colours the number depends only on how many there are.
* `Combinatorics.vdWNumber_zero`: `vdWNumber 0 κ = 0`.
* `Combinatorics.vdWNumber_one`: `vdWNumber 1 κ = 1` for nonempty `κ`.
* `Combinatorics.vdWNumber_two`: `vdWNumber 2 κ = Nat.card κ + 1` for finite nonempty `κ`
  (pigeonhole).
* `Combinatorics.vdWNumber_three_fin_two`: `vdWNumber 3 (Fin 2) = 9`.

The infinite form for commutative monoids is Mathlib's `Combinatorics.exists_mono_homothetic_copy`,
whose proof uses the same colouring.

## References

* D. Chua, *Part III — Ramsey Theory*, notes of lectures by B. P. Narayanan, University of
  Cambridge, Lent 2017, §2, p. 18.
-/

public section

open Finset

namespace Combinatorics

/-- A length `n` is a van der Waerden bound for progressions of length `k` in colours `κ` if every
colouring of the positive integers has a monochromatic `k`-term arithmetic progression with
positive common difference inside `{1, …, n}`. -/
def IsVdWBound (k : ℕ) (κ : Type*) (n : ℕ) : Prop :=
  ∀ χ : ℕ → κ, ∃ a d : ℕ, 0 < d ∧ (∀ j < k, a + j * d ∈ Icc 1 n) ∧
    ∀ j < k, ∀ j' < k, χ (a + j * d) = χ (a + j' * d)

/-- The defining condition for a van der Waerden bound. -/
theorem isVdWBound_iff {k n : ℕ} {κ : Type*} :
    IsVdWBound k κ n ↔ ∀ χ : ℕ → κ, ∃ a d : ℕ, 0 < d ∧ (∀ j < k, a + j * d ∈ Icc 1 n) ∧
      ∀ j < k, ∀ j' < k, χ (a + j * d) = χ (a + j' * d) :=
  Iff.rfl

/-- The van der Waerden number: the infimum of the van der Waerden bounds. It is the least bound
when a bound exists (in particular, for finitely many colours), and `0` otherwise. -/
noncomputable def vdWNumber (k : ℕ) (κ : Type*) : ℕ := sInf {n | IsVdWBound k κ n}

/-- The van der Waerden number is the infimum of the lengths satisfying the bound predicate. -/
theorem vdWNumber_eq_sInf (k : ℕ) (κ : Type*) : vdWNumber k κ = sInf {n | IsVdWBound k κ n} := by
  rfl

variable {k n m : ℕ} {κ : Type*}

/-- Any van der Waerden bound is at least the van der Waerden number. -/
theorem IsVdWBound.vdWNumber_le (h : IsVdWBound k κ n) : vdWNumber k κ ≤ n :=
  (vdWNumber_eq_sInf k κ).trans_le (Nat.sInf_le h)

/-- Lengthening the interval preserves a van der Waerden bound. -/
theorem IsVdWBound.mono (h : IsVdWBound k κ n) (hnm : n ≤ m) : IsVdWBound k κ m := by
  refine isVdWBound_iff.2 fun χ ↦ ?_
  obtain ⟨a, d, hd, hmem, hχ⟩ := isVdWBound_iff.1 h χ
  exact ⟨a, d, hd, fun j hj ↦ Icc_subset_Icc_right hnm (hmem j hj), hχ⟩

/-- **A Hales–Jewett bound gives a van der Waerden bound.** If every colouring of the words
`Fin n → Fin (k + 1)` in colours `κ` has a monochromatic combinatorial line, then every colouring
of the positive integers in colours `κ` has a monochromatic `(k + 1)`-term arithmetic progression
with positive common difference inside `{1, …, k n + 1}`. -/
theorem isVdWBound_of_isHJBound (h : IsHJBound (k + 1) κ n) :
    IsVdWBound (k + 1) κ (k * n + 1) := by
  -- Colour a word `v` by `χ (1 + ∑ i, v i)`. Along a line this sum grows by the number of
  -- coordinates where the line varies, which is positive (`Line.sum_val_apply`).
  refine isVdWBound_iff.2 fun χ ↦ ?_
  obtain ⟨l, c, hc⟩ := isHJBound_iff.mp h fun v ↦ χ (1 + ∑ i, (v i : ℕ))
  have hpt (j : ℕ) (hj : j < k + 1) :
      1 + ∑ i, (l 0 i : ℕ) + j * #{i | l.idxFun i = none} = 1 + ∑ i, (l ⟨j, hj⟩ i : ℕ) := by
    rw [l.sum_val_apply ⟨j, hj⟩, Fin.val_mk, add_assoc]
  refine ⟨1 + ∑ i, (l 0 i : ℕ), #{i | l.idxFun i = none},
    card_pos.2 ⟨_, mem_filter.2 ⟨mem_univ _, l.proper.choose_spec⟩⟩, fun j hj ↦ ?_,
    fun j hj j' hj' ↦ by rw [hpt j hj, hpt j' hj']; exact (hc _).trans (hc _).symm⟩
  have hle : ∑ i, (l ⟨j, hj⟩ i : ℕ) ≤ #(univ : Finset (Fin n)) • k :=
    sum_le_card_nsmul _ _ _ fun i _ ↦ Nat.lt_succ_iff.1 (l ⟨j, hj⟩ i).isLt
  rw [card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, Nat.mul_comm] at hle
  rw [hpt j hj, mem_Icc]
  omega

/-- For finitely many colours there is a van der Waerden bound. -/
theorem exists_isVdWBound (k : ℕ) (κ : Type*) [Finite κ] : ∃ n, IsVdWBound k κ n := by
  cases k with
  | zero => exact ⟨0, isVdWBound_iff.2 fun _ ↦ ⟨0, 1, one_pos, by simp, by simp⟩⟩
  | succ k =>
    obtain ⟨n, hn⟩ := exists_isHJBound (k + 1) κ
    exact ⟨k * n + 1, isVdWBound_of_isHJBound hn⟩

/-- **Van der Waerden's theorem** in finite form: with finitely many colours, the van der Waerden
bounds are exactly the lengths at least `vdWNumber k κ`. -/
theorem isVdWBound_iff_vdWNumber_le [Finite κ] : IsVdWBound k κ n ↔ vdWNumber k κ ≤ n := by
  rw [vdWNumber_eq_sInf]
  have h : {m | IsVdWBound k κ m} = Set.Ici (sInf {m | IsVdWBound k κ m}) :=
    Nat.eq_Ici_of_nonempty_of_upward_closed (exists_isVdWBound k κ)
      fun _ _ hnm hb ↦ hb.mono hnm
  simpa only [Set.mem_ofPred_eq, Set.mem_Ici] using Set.ext_iff.mp h n

/-- A van der Waerden bound for progressions of length `k` is one for every shorter length. -/
theorem IsVdWBound.of_le (h : IsVdWBound k κ n) (hm : m ≤ k) : IsVdWBound m κ n := by
  refine isVdWBound_iff.2 fun χ ↦ ?_
  obtain ⟨a, d, hd, hmem, hχ⟩ := isVdWBound_iff.1 h χ
  exact ⟨a, d, hd, fun j hj ↦ hmem j (hj.trans_le hm),
    fun j hj j' hj' ↦ hχ j (hj.trans_le hm) j' (hj'.trans_le hm)⟩

/-- A van der Waerden bound for the colours `κ'` is one for any colours that inject into `κ'`. -/
theorem IsVdWBound.of_injective {κ' : Type*} (h : IsVdWBound k κ' n) {f : κ → κ'}
    (hf : Function.Injective f) : IsVdWBound k κ n := by
  refine isVdWBound_iff.2 fun χ ↦ ?_
  obtain ⟨a, d, hd, hmem, hχ⟩ := isVdWBound_iff.1 h (f ∘ χ)
  exact ⟨a, d, hd, hmem, fun j hj j' hj' ↦ hf (hχ j hj j' hj')⟩

/-- For finitely many colours the van der Waerden number is monotone in the length of the
progression. -/
theorem vdWNumber_mono_left [Finite κ] (hm : m ≤ k) : vdWNumber m κ ≤ vdWNumber k κ :=
  ((isVdWBound_iff_vdWNumber_le.2 le_rfl).of_le hm).vdWNumber_le

/-- The van der Waerden number is monotone in the colours. -/
theorem vdWNumber_le_of_injective {κ' : Type*} [Finite κ'] {f : κ → κ'}
    (hf : Function.Injective f) : vdWNumber k κ ≤ vdWNumber k κ' :=
  ((isVdWBound_iff_vdWNumber_le.2 le_rfl).of_injective hf).vdWNumber_le

/-- For finitely many colours the van der Waerden number depends only on the number of colours. -/
theorem vdWNumber_congr {κ' : Type*} [Finite κ] [Finite κ'] (h : Nat.card κ = Nat.card κ') :
    vdWNumber k κ = vdWNumber k κ' :=
  let ⟨e⟩ := Finite.card_eq.1 h
  le_antisymm (vdWNumber_le_of_injective e.injective) (vdWNumber_le_of_injective e.symm.injective)

/-- The empty progression lies in the empty interval. -/
theorem isVdWBound_zero (κ : Type*) (n : ℕ) : IsVdWBound 0 κ n :=
  isVdWBound_iff.2 fun _ ↦ ⟨0, 1, one_pos, by simp, by simp⟩

/-- The van der Waerden number for progressions without terms is `0`. -/
@[simp]
theorem vdWNumber_zero (κ : Type*) : vdWNumber 0 κ = 0 :=
  Nat.le_zero.1 (isVdWBound_zero κ 0).vdWNumber_le

/-- Every colouring has a one-term progression inside `{1}`. -/
theorem isVdWBound_one (κ : Type*) : IsVdWBound 1 κ 1 := by
  refine isVdWBound_iff.2 fun _ ↦ ⟨1, 1, one_pos, fun j hj ↦ ?_, fun j hj j' hj' ↦ ?_⟩
  · obtain rfl : j = 0 := by omega
    simp
  · obtain rfl : j = 0 := by omega
    obtain rfl : j' = 0 := by omega
    rfl

/-- For nonempty `κ`, the van der Waerden number for one-term progressions is `1`. -/
@[simp]
theorem vdWNumber_one [Nonempty κ] : vdWNumber 1 κ = 1 := by
  refine le_antisymm (isVdWBound_one κ).vdWNumber_le (Nat.one_le_iff_ne_zero.2 fun h ↦ ?_)
  -- The number is a bound, so `0` would be a bound; but the interval `[1, 0]` is empty.
  have h0 := Nat.sInf_mem (⟨1, isVdWBound_one κ⟩ : {n | IsVdWBound 1 κ n}.Nonempty)
  rw [← vdWNumber_eq_sInf, h, Set.mem_ofPred_eq] at h0
  obtain ⟨a, d, -, hmem, -⟩ := isVdWBound_iff.1 h0 fun _ ↦ Classical.arbitrary κ
  have := mem_Icc.1 (hmem 0 one_pos)
  omega

/-- The van der Waerden number for progressions of length `k + 1` is at most
`k · hjNumber (k + 1) κ + 1`. -/
theorem vdWNumber_succ_le : vdWNumber (k + 1) κ ≤ k * hjNumber (k + 1) κ + 1 := by
  rcases finite_or_infinite κ with hκ | hκ
  · exact (isVdWBound_of_isHJBound ((isHJBound_iff_hjNumber_le (by omega)).2 le_rfl)).vdWNumber_le
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · -- For infinitely many colours and `k ≥ 1`, an injective colouring has no monochromatic
    -- two-term progression, so there is no bound and the number is `sInf ∅ = 0`.
    have hnone : {m | IsVdWBound (k + 1) κ m} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun m hm ↦ ?_
      obtain ⟨a, d, hd, -, hχ⟩ := isVdWBound_iff.1 hm (Infinite.natEmbedding κ)
      have := (Infinite.natEmbedding κ).injective (hχ 0 (by omega) 1 (by omega))
      omega
    rw [vdWNumber_eq_sInf, hnone, Nat.sInf_empty]
    exact Nat.zero_le _

/-- For finite nonempty `κ`, two-term progressions are the pigeonhole principle:
`vdWNumber 2 κ = Nat.card κ + 1`. -/
theorem vdWNumber_two [Finite κ] [Nonempty κ] : vdWNumber 2 κ = Nat.card κ + 1 := by
  refine le_antisymm (isVdWBound_iff.2 fun χ ↦ ?_).vdWNumber_le
    (Nat.succ_le_of_lt (lt_of_not_ge ?_))
  · -- Two of the `Nat.card κ + 1` numbers `1, …, Nat.card κ + 1` have the same colour.
    have hf : ¬Function.Injective fun i : Fin (Nat.card κ + 1) ↦ χ (i + 1) := fun hf ↦ by
      simpa using Nat.card_le_card_of_injective _ hf
    obtain ⟨i, j, hχ, hij⟩ := Function.not_injective_iff.1 hf
    wlog hlt : i < j generalizing i j
    · exact this j i hχ.symm hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
    have hpt (t : ℕ) (ht : t < 2) : χ (i + 1 + t * (j - i)) = χ (i + 1) := by
      obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
      · simp
      · have hji : (i : ℕ) + 1 + (j - i) = j + 1 := by omega
        rw [one_mul, hji]
        exact hχ.symm
    refine ⟨i + 1, j - i, by omega, fun t ht ↦ ?_,
      fun t ht t' ht' ↦ (hpt t ht).trans (hpt t' ht').symm⟩
    obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
    all_goals simp only [mem_Icc]; omega
  · -- A colouring injective on `1, …, Nat.card κ` has no monochromatic two-term progression.
    intro h
    let e := Finite.equivFin κ
    obtain ⟨a, d, hd, hmem, hχ⟩ := isVdWBound_iff.1 (isVdWBound_iff_vdWNumber_le.2 h)
      fun m ↦ if hm : m - 1 < Nat.card κ then e.symm ⟨m - 1, hm⟩ else Classical.arbitrary κ
    have h0 := mem_Icc.1 (hmem 0 (by omega))
    have h1 := mem_Icc.1 (hmem 1 (by omega))
    have h01 := hχ 0 (by omega) 1 (by omega)
    simp only [zero_mul, add_zero, one_mul] at h0 h1 h01
    rw [dite_eq_left (by omega), dite_eq_left (by omega)] at h01
    have := Fin.mk.inj_iff.1 (e.symm.injective h01)
    omega

/-- Every colouring of `{1, …, 9}` with two colours has a monochromatic three-term progression. -/
theorem isVdWBound_three_fin_two : IsVdWBound 3 (Fin 2) 9 := by
  -- Check the `2 ^ 9` lists of colours of `1, …, 9`; the entry `0` is not used.
  have key : ∀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ : Fin 2, ∃ a < 8, ∃ d < 5, 0 < a ∧ 0 < d ∧
      a + 2 * d ≤ 9 ∧
      [0, x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉][a]? =
        [0, x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉][a + d]? ∧
      [0, x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉][a]? =
        [0, x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉][a + 2 * d]? := by
    decide +kernel
  refine isVdWBound_iff.2 fun χ ↦ ?_
  obtain ⟨a, -, d, -, ha, hd, had, h₁, h₂⟩ :=
    key (χ 1) (χ 2) (χ 3) (χ 4) (χ 5) (χ 6) (χ 7) (χ 8) (χ 9)
  have hχ (t : ℕ) (h1 : 1 ≤ t) (h9 : t ≤ 9) :
      [0, χ 1, χ 2, χ 3, χ 4, χ 5, χ 6, χ 7, χ 8, χ 9][t]? = some (χ t) := by
    interval_cases t <;> rfl
  rw [hχ a ha (by omega), hχ _ (by omega) (by omega), Option.some_inj] at h₁ h₂
  have h (j : ℕ) (hj : j < 3) : χ (a + j * d) = χ a := by
    interval_cases j
    · simp
    · simpa using h₁.symm
    · exact h₂.symm
  refine ⟨a, d, hd, fun j hj ↦ mem_Icc.2 ⟨by omega, ?_⟩, fun j hj j' hj' ↦
    (h j hj).trans (h j' hj').symm⟩
  have := Nat.mul_le_mul_right d (Nat.lt_succ_iff.1 hj)
  omega

/-- The colouring `1, 2, 5, 6 ↦ 0`, `3, 4, 7, 8 ↦ 1` of `{1, …, 8}` has no monochromatic
three-term progression. -/
theorem not_isVdWBound_three_fin_two : ¬ IsVdWBound 3 (Fin 2) 8 := fun h ↦ by
  obtain ⟨a, d, hd, hmem, hχ⟩ :=
    isVdWBound_iff.1 h fun n ↦ if n ∈ ({3, 4, 7, 8} : Finset ℕ) then 1 else 0
  have h0 := mem_Icc.1 (hmem 0 (by omega))
  have h2 := mem_Icc.1 (hmem 2 (by omega))
  have h01 := hχ 0 (by omega) 1 (by omega)
  have h02 := hχ 0 (by omega) 2 (by omega)
  have key : ∀ a ∈ Icc 1 6, ∀ d ∈ Icc 1 3, a + 2 * d ≤ 8 →
      ¬ ((a + 0 * d ∈ ({3, 4, 7, 8} : Finset ℕ) ↔ a + 1 * d ∈ ({3, 4, 7, 8} : Finset ℕ)) ∧
        (a + 0 * d ∈ ({3, 4, 7, 8} : Finset ℕ) ↔ a + 2 * d ∈ ({3, 4, 7, 8} : Finset ℕ))) := by
    decide
  have hiff {p q : Prop} [Decidable p] [Decidable q]
      (hpq : (if p then 1 else 0 : Fin 2) = if q then 1 else 0) : p ↔ q := by
    by_cases hp : p <;> by_cases hq : q <;> simp_all
  exact key a (mem_Icc.2 (by omega)) d (mem_Icc.2 (by omega)) h2.2 ⟨hiff h01, hiff h02⟩

/-- With two colours the van der Waerden number for three-term progressions is `9`. -/
theorem vdWNumber_three_fin_two : vdWNumber 3 (Fin 2) = 9 :=
  le_antisymm isVdWBound_three_fin_two.vdWNumber_le
    (not_lt.1 fun h ↦ not_isVdWBound_three_fin_two
      (isVdWBound_iff_vdWNumber_le.2 (Nat.lt_succ_iff.1 h)))

end Combinatorics

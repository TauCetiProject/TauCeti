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
import Mathlib.SetTheory.Cardinal.NatCard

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
* `Combinatorics.not_isVdWBound_of_infinite`: for infinitely many colours there is no bound for
  progressions of length at least `2`, so `Combinatorics.vdWNumber_eq_zero_of_infinite`: the number
  is `0`.
* `Combinatorics.vdWNumber_succ_le`: `vdWNumber (k + 1) κ ≤ k · hjNumber (k + 1) κ + 1`.
* `Combinatorics.vdWNumber_mono_left`, `Combinatorics.vdWNumber_le_of_injective`: monotonicity in
  the length of the progression, for finitely many colours, and under injections into a finite type
  of colours; `Combinatorics.vdWNumber_congr`: for finitely many colours the number depends only on
  how many there are.
* `Combinatorics.vdWNumber_zero`: `vdWNumber 0 κ = 0`.
* `Combinatorics.vdWNumber_one`: `vdWNumber 1 κ = 1` for nonempty `κ`.
* `Combinatorics.vdWNumber_two`: `vdWNumber 2 κ = Nat.card κ + 1` for finite nonempty `κ`
  (pigeonhole).

The infinite form for commutative monoids is Mathlib's `Combinatorics.exists_mono_homothetic_copy`,
whose proof uses the same colouring. The value `vdWNumber 3 (Fin 2) = 9` is in
`TauCeti.Combinatorics.VanDerWaerden.SmallValues`.

The statements and proofs from `Combinatorics.IsVdWBound.of_le` to `Combinatorics.vdWNumber_congr`
follow the earlier formalization by arajasek in Tau Ceti pull request #60145.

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
    l.card_idxFun_none_pos, fun j hj ↦ ?_,
    fun j hj j' hj' ↦ by rw [hpt j hj, hpt j' hj']; exact (hc _).trans (hc _).symm⟩
  have hle := l.sum_val_le ⟨j, hj⟩
  rw [Nat.mul_comm] at hle
  rw [hpt j hj, mem_Icc]
  omega

/-- Every length `n` is a van der Waerden bound for progressions of length `0`. -/
@[simp]
theorem isVdWBound_zero (κ : Type*) (n : ℕ) : IsVdWBound 0 κ n :=
  isVdWBound_iff.2 fun _ ↦ ⟨0, 1, one_pos, by simp, by simp⟩

/-- For finitely many colours there is a van der Waerden bound. -/
theorem exists_isVdWBound (k : ℕ) (κ : Type*) [Finite κ] : ∃ n, IsVdWBound k κ n := by
  cases k with
  | zero => exact ⟨0, isVdWBound_zero κ 0⟩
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

/-- For finitely many colours the van der Waerden number is a van der Waerden bound. -/
theorem isVdWBound_vdWNumber (k : ℕ) (κ : Type*) [Finite κ] : IsVdWBound k κ (vdWNumber k κ) :=
  isVdWBound_iff_vdWNumber_le.2 le_rfl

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
  ((isVdWBound_vdWNumber k κ).of_le hm).vdWNumber_le

/-- The van der Waerden number is monotone under injections into a finite type of colours. -/
theorem vdWNumber_le_of_injective {κ' : Type*} [Finite κ'] {f : κ → κ'}
    (hf : Function.Injective f) : vdWNumber k κ ≤ vdWNumber k κ' :=
  ((isVdWBound_vdWNumber k κ').of_injective hf).vdWNumber_le

/-- For finitely many colours the van der Waerden number depends only on the number of colours. -/
theorem vdWNumber_congr {κ' : Type*} [Finite κ] [Finite κ'] (h : Nat.card κ = Nat.card κ') :
    vdWNumber k κ = vdWNumber k κ' :=
  let ⟨e⟩ := Finite.card_eq.1 h
  le_antisymm (vdWNumber_le_of_injective e.injective) (vdWNumber_le_of_injective e.symm.injective)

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

/-- For infinitely many colours there is no van der Waerden bound for progressions of length
`k ≥ 2`: an injective colouring has no monochromatic two-term progression. -/
theorem not_isVdWBound_of_infinite [Infinite κ] (hk : 2 ≤ k) : ¬IsVdWBound k κ n := fun h ↦ by
  obtain ⟨a, d, hd, -, hχ⟩ := isVdWBound_iff.1 h (Infinite.natEmbedding κ)
  have := (Infinite.natEmbedding κ).injective (hχ 0 (by omega) 1 (by omega))
  omega

/-- For infinitely many colours and progressions of length `k ≥ 2` there is no bound, so the van der
Waerden number is `0`. -/
theorem vdWNumber_eq_zero_of_infinite [Infinite κ] (hk : 2 ≤ k) : vdWNumber k κ = 0 := by
  have hnone : {m | IsVdWBound k κ m} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ↦ not_isVdWBound_of_infinite hk
  rw [vdWNumber_eq_sInf, hnone, Nat.sInf_empty]

/-- The van der Waerden number for progressions of length `k + 1` is at most
`k · hjNumber (k + 1) κ + 1`. -/
theorem vdWNumber_succ_le : vdWNumber (k + 1) κ ≤ k * hjNumber (k + 1) κ + 1 := by
  rcases finite_or_infinite κ with hκ | hκ
  · exact (isVdWBound_of_isHJBound (isHJBound_hjNumber (k + 1) κ)).vdWNumber_le
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact (vdWNumber_eq_zero_of_infinite (by omega)).trans_le (Nat.zero_le _)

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

end Combinatorics

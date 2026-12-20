/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.List.SignVariations.Max

/-!
# Sign blocks and alternating entries of a vector

A vector `x : Fin n → R` with `S⁻(x) = r` sign changes (zero entries deleted) splits into `r + 1`
consecutive blocks on which its nonzero entries keep one sign, the sign alternating from one block
to the next, and every block contains a nonzero entry. Dually, a nonzero vector `y` with
`S⁺(y) ≥ m` (zero entries signed so as to give the most changes) has `m + 1` increasing indices at
which its entries alternate weakly in sign, at least one of them nonzero.

These are the two descriptions of a vector by its sign pattern used in the variation diminishing
property of totally positive matrices: the blocks of `x` split `A x` into `r + 1` column
combinations, and the alternating entries of `A x` select the rows of a vanishing determinant.

## Main results

* `TauCeti.exists_signBlocks`: the sign blocks of a nonzero vector `x`, numbered by a monotone map
  `Fin n → Fin (S⁻(x) + 1)`.
* `TauCeti.exists_strictMono_alternating_of_le_maxSignVariations`: `m + 1` weakly alternating
  entries, not all zero, of a nonzero vector `y` with `m ≤ S⁺(y)`.

## References

* A. Pinkus, *Totally Positive Matrices*, Cambridge Tracts in Mathematics 181, Cambridge
  University Press, 2010, Chapter 3.
-/

public section

namespace TauCeti

open List

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- A product `ε * (-1) ^ k` with `ε = ±1` is again `±1`. -/
private theorem eq_one_or_eq_neg_one_mul_neg_one_pow {ε : R} (hε : ε = 1 ∨ ε = -1) (k : ℕ) :
    ε * (-1) ^ k = 1 ∨ ε * (-1) ^ k = -1 := by
  rcases neg_one_pow_eq_or R k with h | h <;> rcases hε with rfl | rfl <;> simp [h]

/-- If `u = ±1` has the sign of `a`, then `0 ≤ u * a`. -/
private theorem nonneg_mul_of_sign_eq {u a : R} (hu : u = 1 ∨ u = -1)
    (h : SignType.sign a = SignType.sign u) : 0 ≤ u * a := by
  rcases hu with rfl | rfl
  · rw [sign_one, sign_eq_one_iff] at h
    simpa using h.le
  · rw [show SignType.sign (-1 : R) = -1 by simp, sign_eq_neg_one_iff] at h
    simpa using h.le

omit [IsStrictOrderedRing R] in
/-- The sign variations of `x : Fin (n + 1) → R` are those of its first `n` entries, plus one if
the last entry changes sign from the last nonzero one before it. -/
private theorem signVariations_ofFn_succ {n : ℕ} (x : Fin (n + 1) → R) :
    (List.ofFn x).signVariations = (List.ofFn fun i ↦ x i.castSucc).signVariations +
      if (List.ofFn fun i ↦ x i.castSucc).lastSign * SignType.sign (x (Fin.last n)) = -1 then 1
      else 0 := by
  rw [List.ofFn_succ', List.concat_eq_append, signVariations_append]
  simp

omit [IsStrictOrderedRing R] in
/-- The last nonzero sign of `x : Fin (n + 1) → R` is that of its last entry, unless that entry
vanishes. -/
private theorem lastSign_ofFn_succ {n : ℕ} (x : Fin (n + 1) → R) :
    (List.ofFn x).lastSign = if x (Fin.last n) = 0 then (List.ofFn fun i ↦ x i.castSucc).lastSign
      else SignType.sign (x (Fin.last n)) := by
  rw [List.ofFn_succ', List.concat_eq_append, lastSign_append]
  by_cases h : x (Fin.last n) = 0 <;> simp [h]

/-- The sign blocks of `x`, numbered by `β` and signed by `ε`, with the bookkeeping needed to
extend them one entry at a time: the last nonzero entry of `x` has the sign of the last block. -/
private structure SignBlocks {n : ℕ} (x : Fin n → R) (β : Fin n → ℕ) (ε : R) : Prop where
  monotone : Monotone β
  eps : ε = 1 ∨ ε = -1
  le : ∀ c, β c ≤ (List.ofFn x).signVariations
  nonneg : ∀ c, 0 ≤ ε * (-1) ^ β c * x c
  surj : ∀ j ≤ (List.ofFn x).signVariations, ∃ c, x c ≠ 0 ∧ β c = j
  lastSign_eq : (List.ofFn x).lastSign = SignType.sign (ε * (-1) ^ (List.ofFn x).signVariations)

/-- A vector whose only nonzero entry is the last one is a single sign block. -/
private theorem signBlocks_of_castSucc_eq_zero {n : ℕ} {x : Fin (n + 1) → R}
    (h' : ∀ i : Fin n, x i.castSucc = 0) (ha : x (Fin.last n) ≠ 0) :
    SignBlocks x (fun _ ↦ 0) (if 0 < x (Fin.last n) then 1 else -1) := by
  have hz : ∀ y ∈ List.ofFn fun i ↦ x i.castSucc, y = 0 := by simp [h']
  have hS : (List.ofFn x).signVariations = 0 := by
    rw [signVariations_ofFn_succ, lastSign_eq_zero_iff.2 hz,
      signVariations_eq_zero_of_forall_eq_zero hz]
    simp
  refine ⟨monotone_const, by split_ifs <;> simp, fun _ ↦ Nat.zero_le _, fun c ↦ ?_,
    fun j hj ↦ ⟨Fin.last n, ha, show 0 = j by omega⟩, ?_⟩
  · induction c using Fin.lastCases with
    | last => rcases ha.lt_or_gt with h | h <;> simp [h, h.le, not_lt.2 h.le]
    | cast i => simp [h' i]
  · rw [hS, lastSign_ofFn_succ]
    rcases ha.lt_or_gt with h | h <;> simp [ha, h, not_lt.2 h.le]

/-- Sign blocks of the first `n` entries of `x`, not all zero, extend to `x`: the last entry joins
the last block, or opens a new one if it changes sign. -/
private theorem SignBlocks.snoc {n : ℕ} {x : Fin (n + 1) → R} {β : Fin n → ℕ} {ε : R}
    (hb : SignBlocks (fun i ↦ x i.castSucc) β ε) :
    SignBlocks x (Fin.lastCases (List.ofFn x).signVariations β) ε := by
  set a := x (Fin.last n) with ha
  set r' := (List.ofFn fun i ↦ x i.castSucc).signVariations
  have hS := signVariations_ofFn_succ x
  have hL0 : (List.ofFn fun i ↦ x i.castSucc).lastSign ≠ 0 := by
    rw [hb.lastSign_eq, sign_ne_zero]
    rcases eq_one_or_eq_neg_one_mul_neg_one_pow hb.eps r' with h | h <;> rw [h] <;> simp
  -- A nonzero last entry has the sign of `ε * (-1) ^ S⁻(x)`.
  have hsa (h0 : a ≠ 0) :
      SignType.sign a = SignType.sign (ε * (-1) ^ (List.ofFn x).signVariations) := by
    rw [hS, pow_add, ← mul_assoc, sign_mul, ← hb.lastSign_eq]
    have hs : SignType.sign a ≠ 0 := sign_ne_zero.2 h0
    generalize SignType.sign a = s at hs ⊢
    generalize (List.ofFn fun i ↦ x i.castSucc).lastSign = t at hL0 ⊢
    cases s <;> cases t <;> simp_all
  have hr' : r' ≤ (List.ofFn x).signVariations := by rw [hS]; omega
  have hS1 : (List.ofFn x).signVariations ≤ r' + 1 := by rw [hS]; split_ifs <;> omega
  refine ⟨fun c d hcd ↦ ?_, hb.eps, fun c ↦ ?_, fun c ↦ ?_, fun j hj ↦ ?_, ?_⟩
  · induction d using Fin.lastCases with
    | last =>
      induction c using Fin.lastCases with
      | last => simp
      | cast c => simpa using (hb.le c).trans hr'
    | cast d =>
      induction c using Fin.lastCases with
      | last => exact absurd hcd (not_le.2 (Fin.castSucc_lt_last d))
      | cast c => simpa using hb.monotone (Fin.castSucc_le_castSucc_iff.1 hcd)
  · induction c using Fin.lastCases with
    | last => simp
    | cast c => simpa using (hb.le c).trans hr'
  · induction c using Fin.lastCases with
    | last =>
      rcases eq_or_ne a 0 with h0 | h0
      · simp [← ha, h0]
      · simpa [← ha] using
          nonneg_mul_of_sign_eq (eq_one_or_eq_neg_one_mul_neg_one_pow hb.eps _) (hsa h0)
    | cast c => simpa using hb.nonneg c
  · rcases le_or_gt j r' with hj' | hj'
    · obtain ⟨c, hc, rfl⟩ := hb.surj j hj'
      exact ⟨c.castSucc, hc, by simp⟩
    · refine ⟨Fin.last n, fun h0 ↦ ?_, by rw [Fin.lastCases_last]; omega⟩
      rw [hS, show x (Fin.last n) = 0 from h0] at hj
      simp at hj
      omega
  · rw [lastSign_ofFn_succ]
    rcases eq_or_ne a 0 with h0 | h0
    · simp only [← ha, h0, ↓reduceIte, hb.lastSign_eq]
      rw [hS, ← ha, h0]
      simp
    · simp only [← ha, h0, ↓reduceIte, hsa h0]

private theorem exists_signBlocks_aux {n : ℕ} (x : Fin n → R) (hx : x ≠ 0) :
    ∃ (β : Fin n → ℕ) (ε : R), SignBlocks x β ε := by
  induction n with
  | zero => exact absurd (Subsingleton.elim x 0) hx
  | succ n ih =>
    by_cases h' : (fun i : Fin n ↦ x i.castSucc) = 0
    · refine ⟨_, _, signBlocks_of_castSucc_eq_zero (congrFun h') fun h0 ↦ hx ?_⟩
      ext i
      induction i using Fin.lastCases with
      | last => exact h0
      | cast i => exact congrFun h' i
    · obtain ⟨β, ε, hb⟩ := ih _ h'
      exact ⟨_, _, hb.snoc⟩

/-- **Sign blocks of a vector.** A nonzero vector `x` with `r = S⁻(x)` sign changes splits into
`r + 1` consecutive blocks, numbered by a monotone `β : Fin n → Fin (r + 1)`, such that the
nonzero entries of `x` in block `j` have the sign of `ε * (-1) ^ j` for a fixed `ε = ±1`, and every
block contains a nonzero entry. -/
theorem exists_signBlocks {n : ℕ} {x : Fin n → R} (hx : x ≠ 0) :
    ∃ (β : Fin n → Fin ((List.ofFn x).signVariations + 1)) (ε : R), Monotone β ∧
      (ε = 1 ∨ ε = -1) ∧ (∀ c, 0 ≤ ε * (-1) ^ (β c : ℕ) * x c) ∧
      ∀ j, ∃ c, x c ≠ 0 ∧ β c = j := by
  obtain ⟨β, ε, hb⟩ := exists_signBlocks_aux x hx
  refine ⟨fun c ↦ ⟨β c, Nat.lt_succ_of_le (hb.le c)⟩, ε, fun c d hcd ↦ hb.monotone hcd, hb.eps,
    hb.nonneg, fun j ↦ ?_⟩
  obtain ⟨c, hc, hcj⟩ := hb.surj j (Nat.le_of_lt_succ j.isLt)
  exact ⟨c, hc, Fin.ext hcj⟩

/-- **Alternating entries from `S⁺`.** If `y ≠ 0` and `m ≤ S⁺(y)`, there are indices
`i 0 < i 1 < ⋯ < i m` and a sign `δ = ±1` such that each `δ * (-1) ^ t * y (i t)` is nonnegative and
at least one `y (i t)` is nonzero. -/
theorem exists_strictMono_alternating_of_le_maxSignVariations {n m : ℕ} {y : Fin n → R}
    (hy : y ≠ 0) (hm : m ≤ maxSignVariations y) :
    ∃ i : Fin (m + 1) → Fin n, StrictMono i ∧ ∃ δ : R, (δ = 1 ∨ δ = -1) ∧
      (∀ t : Fin (m + 1), 0 ≤ δ * (-1) ^ (t : ℕ) * y (i t)) ∧ ∃ t, y (i t) ≠ 0 := by
  obtain ⟨e, he⟩ := exists_signVariations_fillSigns_eq_maxSignVariations y
  obtain ⟨k, hk⟩ : ∃ k, y k ≠ 0 := by simpa [funext_iff] using hy
  have hz : fillSigns y e ≠ 0 := fun h ↦ fillSigns_ne_zero (congrFun h k)
  obtain ⟨β, ε, hmono, hε, hsign, hsurj⟩ := exists_signBlocks hz
  -- The `m + 1` consecutive blocks `a, …, a + m` contain the block of `k`.
  have : m ≤ (List.ofFn (fillSigns y e)).signVariations := he ▸ hm
  set a := min (β k : ℕ) ((List.ofFn (fillSigns y e)).signVariations - m)
  choose c hc using fun t : Fin (m + 1) ↦ hsurj ⟨a + t, by omega⟩
  let i : Fin (m + 1) → Fin n := fun t ↦ if a + t = β k then k else c t
  have hβi (t : Fin (m + 1)) : (β (i t) : ℕ) = a + t := by
    by_cases h : a + t = β k
    · simp [i, h]
    · simp [i, h, (hc t).2]
  refine ⟨i, fun t t' htt' ↦ hmono.reflect_lt ?_, ε * (-1) ^ a,
    eq_one_or_eq_neg_one_mul_neg_one_pow hε a, fun t ↦ ?_, ⟨⟨β k - a, by omega⟩, ?_⟩⟩
  · rw [Fin.lt_def, hβi, hβi]
    exact Nat.add_lt_add_left htt' a
  · rcases eq_or_ne (y (i t)) 0 with h | h
    · simp [h]
    · have := hsign (i t)
      rw [hβi, fillSigns_of_ne_zero h, pow_add, ← mul_assoc] at this
      exact this
  · have : a + (β k - a) = β k := by omega
    simpa [i, this] using hk

end TauCeti

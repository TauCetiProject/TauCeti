/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Uniform window lengths for local theta gains

At a prime `p`, the long-orbit calculation uses a depth threshold
`⌈4 logₚ (k * Y)⌉`. A single window of twice the largest such threshold works for the
whole family of primes. A power lower bound on those primes and a power upper bound on
`k * Y` make this window independent of the scale, even when the family of primes is infinite.

The thresholds are those of Levent Alpöge's theta-chain argument: the local length `L₁(p)`
is doubled to obtain the short windows in the good-orbit condition. See the
[formalization](https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005).
-/

public section

namespace TauCeti.ThetaLift

open Real Set

/-- Common even window length for the local depth thresholds `⌈4 logₚ z⌉` at the primes in
`P`. It defaults to `2` when `P` is empty. -/
noncomputable def gainWindowLength (P : Set ℕ) (z : ℝ) : ℕ :=
  2 * sSup (insert 1 ((fun p : ℕ ↦ ⌈4 * logb p z⌉₊) '' P))

/-- The common window is twice the supremum of the local depths, with `1` included. -/
theorem gainWindowLength_def (P : Set ℕ) (z : ℝ) :
    gainWindowLength P z = 2 * sSup (insert 1 ((fun p : ℕ ↦ ⌈4 * logb p z⌉₊) '' P)) := (rfl)

/-- With no primes, the common window has length two. -/
@[simp] theorem gainWindowLength_empty (z : ℝ) : gainWindowLength ∅ z = 2 := by
  simp [gainWindowLength_def]

private theorem bddAbove_gainDepths (P : Set ℕ) (z : ℝ) :
    BddAbove ((fun p : ℕ ↦ ⌈4 * logb p z⌉₊) '' P) := by
  refine ⟨⌈4 * max (log z) 0 / log 2⌉₊, ?_⟩
  rintro _ ⟨p, _, rfl⟩
  rcases lt_or_ge p 2 with hp | hp
  · have hp' : p = 0 ∨ p = 1 := by omega
    rcases hp' with rfl | rfl <;> simp
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog : 0 < log (2 : ℝ) := log_pos one_lt_two
  have hle : log 2 ≤ log p := log_le_log (by norm_num) hp'
  apply Nat.ceil_mono
  rw [logb, ← mul_div_assoc]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num))
    (hlog.le.trans hle)).trans (div_le_div_of_nonneg_left (by positivity) hlog hle)

/-- The window fits inside `2 n` exactly when `n` is positive and bounds every local depth. -/
theorem gainWindowLength_le_iff {P : Set ℕ} {z : ℝ} {n : ℕ} :
    gainWindowLength P z ≤ 2 * n ↔ 1 ≤ n ∧ ∀ p ∈ P, ⌈4 * logb p z⌉₊ ≤ n := by
  rw [gainWindowLength_def, Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
  let S := insert 1 ((fun p : ℕ ↦ ⌈4 * logb p z⌉₊) '' P)
  have hS : BddAbove S := (bddAbove_gainDepths P z).insert 1
  constructor
  · intro h
    exact ⟨(le_csSup hS (mem_insert _ _)).trans h, fun p hp ↦
      (le_csSup hS (mem_insert_of_mem _ (mem_image_of_mem _ hp))).trans h⟩
  · rintro ⟨h1, hp⟩
    apply csSup_le (insert_nonempty _ _)
    rintro _ (rfl | ⟨p, hpP, rfl⟩)
    · exact h1
    · exact hp p hpP

/-- Each local depth can be doubled without exceeding the common window. -/
theorem two_mul_ceil_le_gainWindowLength {P : Set ℕ} {z : ℝ} {p : ℕ} (hp : p ∈ P) :
    2 * ⌈4 * logb p z⌉₊ ≤ gainWindowLength P z := by
  rw [gainWindowLength_def]
  exact Nat.mul_le_mul_left _ (le_csSup ((bddAbove_gainDepths P z).insert 1)
    (mem_insert_of_mem _ (mem_image_of_mem _ hp)))

/-- Above scale one, if the set contains a base greater than one, some member attains the
maximum local depth, even if the set is infinite. -/
theorem exists_gainWindowLength_eq_two_mul_ceil {P : Set ℕ} (hP : ∃ p ∈ P, 1 < p)
    {z : ℝ} (hz : 1 < z) :
    ∃ p ∈ P, gainWindowLength P z = 2 * ⌈4 * logb p z⌉₊ := by
  let D := (fun p : ℕ ↦ ⌈4 * logb p z⌉₊) '' P
  have hD : BddAbove D := bddAbove_gainDepths P z
  obtain ⟨q, hqP, hq⟩ := hP
  have h1 : 1 ≤ sSup D := by
    have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
    have hpos := logb_pos hq' hz
    exact (Nat.ceil_pos.mpr (by positivity : 0 < 4 * logb q z)).trans_le
      (le_csSup hD (mem_image_of_mem _ hqP))
  obtain ⟨p, hpP, he⟩ := Nat.sSup_mem (Nonempty.image _ ⟨q, hqP⟩) hD
  have he' : ⌈4 * logb p z⌉₊ = sSup D := he
  refine ⟨p, hpP, ?_⟩
  rw [gainWindowLength_def, he']
  congr 1
  apply le_antisymm
  · apply csSup_le (insert_nonempty _ _)
    rintro _ (rfl | hm)
    · exact h1
    · exact le_csSup hD hm
  · exact le_csSup (hD.insert 1) (mem_insert_of_mem _ (he' ▸ mem_image_of_mem _ hpP))

/-- If all the primes in `P` are at least `x^c`, and the size `z` is at most `x^a`,
the whole family of depth thresholds fits in the window `2 ⌈4 a / c⌉`. -/
theorem gainWindowLength_le {P : Set ℕ} {x z a c : ℝ} (hx : 0 ≤ x)
    (hz : 0 ≤ z) (ha : 0 < a) (hc : 0 < c) (hP : ∀ p ∈ P, x ^ c ≤ (p : ℝ))
    (hsize : z ≤ x ^ a) : gainWindowLength P z ≤ 2 * ⌈4 * a / c⌉₊ := by
  refine gainWindowLength_le_iff.mpr ⟨Nat.one_le_iff_ne_zero.mpr ?_, fun p hp ↦ ?_⟩
  · exact Nat.ceil_pos.mpr (by positivity) |>.ne'
  rcases hz.eq_or_lt with rfl | hz
  · simp
  rcases lt_or_ge p 2 with hp₂ | hp₂
  · have hp' : p = 0 ∨ p = 1 := by omega
    rcases hp' with rfl | rfl <;> simp
  have hpNat : 1 < p := hp₂
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hpNat
  have hpow : x ^ a ≤ (p : ℝ) ^ (a / c) := calc
    _ = (x ^ c) ^ (a / c) := by
      rw [← rpow_mul hx]
      congr 1
      field_simp
    _ ≤ _ := rpow_le_rpow (by positivity) (hP p hp) (by positivity)
  rw [mul_div_assoc]
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_left
    ((logb_le_iff_le_rpow hp1 hz).mpr (hsize.trans hpow)) (by norm_num))

/-- The theta-chain window bound with `Y = x^A`, `k ≤ x^5`, and inert primes above
`x^(ε/(5J))`. Here `J` is the exponent of the auxiliary prime window. -/
theorem gainWindowLength_mul_rpow_le {P : Set ℕ} {x k A ε J : ℝ} (hx : 0 ≤ x) (hk : 0 ≤ k)
    (hk₅ : k ≤ x ^ (5 : ℝ)) (hA : -5 < A) (hε : 0 < ε) (hJ : 0 < J)
    (hP : ∀ p ∈ P, x ^ (ε / (5 * J)) ≤ (p : ℝ)) :
    gainWindowLength P (k * x ^ A) ≤ 2 * ⌈20 * J * (A + 5) / ε⌉₊ := by
  have he : 4 * (A + 5) / (ε / (5 * J)) = 20 * J * (A + 5) / ε := by
    field_simp; ring
  rw [← he]
  refine gainWindowLength_le hx (by positivity) (by linarith) (by positivity) hP ?_
    -- At zero the rank bound forces `k = 0`, so the product is zero for any `A`.
  rcases hx.eq_or_lt with rfl | hx
  · have hk0 : k ≤ 0 := by simpa [zero_rpow (by norm_num : (5 : ℝ) ≠ 0)] using hk₅
    rw [le_antisymm hk0 hk, zero_mul]
    positivity
  rw [add_comm A, rpow_add hx]
  gcongr

end TauCeti.ThetaLift

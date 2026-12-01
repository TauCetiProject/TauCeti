/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Logarithmic sums over two sign classes

The integers congruent to `±1` modulo `q`, other than `1`, have reciprocal
sum up to `X` bounded by a harmonic sum times `4 / q`. This gives a finite
cutoff estimate for the logarithmic weights used to charge discarded Frobenius orbits.
For the cubic-denominator analogue, see
`TauCeti.sum_log_div_cube_le_of_natCast_eq_one_or_eq_neg_one`.
-/

public section

open Finset Real

namespace TauCeti

/-- The sum of `log j / j` over integers up to `X` is at most `log X` times the
harmonic bound `1 + log X`. No lower cutoff is needed: the term at zero vanishes. -/
theorem sum_log_div_le_log_mul_one_add_log {s : Finset ℕ} {X : ℝ} (hX : 1 ≤ X)
    (hhi : ∀ j ∈ s, (j : ℝ) ≤ X) : ∑ j ∈ s, log j / j ≤ log X * (1 + log X) := by
  have hlog := log_nonneg hX
  calc
    _ = ∑ j ∈ s.filter (0 < ·), log j / j := by
      refine (sum_subset (filter_subset _ _) fun j hjs hj ↦ ?_).symm
      have hz : j = 0 := by simpa [hjs] using hj
      simp [hz]
    _ ≤ ∑ j ∈ Icc 1 ⌊X⌋₊, log X * (j : ℝ)⁻¹ := by
      have hsub : s.filter (0 < ·) ⊆ Icc 1 ⌊X⌋₊ := fun j hj ↦
        mem_Icc.mpr ⟨(mem_filter.mp hj).2, Nat.le_floor (hhi j (mem_filter.mp hj).1)⟩
      refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans'
        (sum_le_sum fun j hj ↦ ?_)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (log_le_log (by exact_mod_cast (mem_filter.mp hj).2)
        (hhi j (mem_filter.mp hj).1)) (by positivity)
    _ = log X * (harmonic ⌊X⌋₊ : ℝ) := by
      simp only [mul_sum, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_floor_le_one_add_log X hX) hlog

/-- The quotient and remainder of `p + 1` encode both sign classes; at modulus one use
`p` itself so the index stays below the cutoff. -/
private theorem exists_signProgression_index {s : Finset ℕ} {q N : ℕ}
    (hlo : ∀ p ∈ s, 2 ≤ p) (hhi : ∀ p ∈ s, p ≤ N)
    (hs : ∀ p ∈ s, (p : ZMod q) = 1 ∨ (p : ZMod q) = -1) :
    ∃ e : ℕ → ℕ × ℕ, Set.InjOn e s ∧ ∀ p ∈ s,
      e p ∈ Icc 1 N ×ˢ ({0, 2 % q} : Finset ℕ) ∧ q * (e p).1 ≤ 2 * p := by
  let e (p : ℕ) := if q ≤ 1 then (p, 0) else ((p + 1) / q, (p + 1) % q)
  refine ⟨e, ?_, ?_⟩
  · intro a _ b _ hab
    by_cases h₁ : q ≤ 1
    · simpa [e, h₁] using congrArg Prod.fst hab
    · have h := congrArg (fun z : ℕ × ℕ ↦ q * z.1 + z.2) hab
      simpa [e, h₁, Nat.div_add_mod] using h
  · intro p hp
    have hp₂ := hlo p hp
    by_cases h₁ : q ≤ 1
    · simp only [e, h₁, ite_true, mem_product, mem_Icc, mem_insert, mem_singleton, true_or,
        and_true]
      exact ⟨⟨by omega, hhi p hp⟩, Nat.mul_le_mul_right p (h₁.trans (by decide))⟩
    have hrem : (p + 1) % q = 0 ∨ (p + 1) % q = 2 % q := by
      rcases hs p hp with h | h
      · right
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        push_cast
        rw [h, one_add_one_eq_two]
      · left
        exact Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp
          (by simp [Nat.cast_succ, h]))
    have hrec := Nat.div_add_mod (p + 1) q
    have hj : 1 ≤ (p + 1) / q := by
      have := Nat.mod_le 2 q
      rcases Nat.eq_zero_or_pos ((p + 1) / q) with hz | hz
      · rw [hz, mul_zero, zero_add] at hrec
        omega
      · exact hz
    have hbound : q * ((p + 1) / q) ≤ p + 1 := by
      rw [mul_comm]
      exact Nat.div_mul_le_self ..
    have htwo := Nat.mul_le_mul_right ((p + 1) / q) (show 2 ≤ q by omega)
    have hjp : (p + 1) / q ≤ p := by omega
    simp only [e, h₁, ite_false, mem_product, mem_Icc, mem_insert, mem_singleton]
    exact ⟨⟨⟨hj, hjp.trans (hhi p hp)⟩, hrem⟩, hbound.trans (by omega)⟩

/-- The sum of `log p / p` over integers up to `X` congruent to `±1` modulo `q`
is at most `4 * log X * (1 + log X) / q`. Primality is not needed. -/
theorem sum_log_div_le_of_natCast_eq_one_or_eq_neg_one {s : Finset ℕ} {q : ℕ} {X : ℝ}
    (hX : 1 ≤ X) (hhi : ∀ p ∈ s, (p : ℝ) ≤ X)
    (hs : ∀ p ∈ s, (p : ZMod q) = 1 ∨ (p : ZMod q) = -1) :
    ∑ p ∈ s, log p / p ≤ 4 * log X * (1 + log X) / q := by
  have hlog := log_nonneg hX
  let S := s.filter (2 ≤ ·)
  have hS : ∑ p ∈ S, log p / p = ∑ p ∈ s, log p / p := by
    refine sum_subset (filter_subset _ _) fun p hp hnot ↦ ?_
    have hn : p < 2 := lt_of_not_ge (by simpa [S, hp] using hnot)
    interval_cases p <;> simp
  rw [← hS]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have he : S = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
      obtain ⟨hp', hp₂⟩ := mem_filter.mp hp
      rcases (show (p : ℤ) = 1 ∨ (p : ℤ) = -1 from hs p hp') with h | h <;> omega
    simp [he]
  let C := 2 * log X / q
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨e, hinj, he⟩ := exists_signProgression_index (fun _ hp ↦ (mem_filter.mp hp).2)
    (fun p hp ↦ Nat.le_floor (hhi p (mem_filter.mp hp).1))
    (fun p hp ↦ hs p (mem_filter.mp hp).1)
  have hcard : (#({0, 2 % q} : Finset ℕ) : ℝ) ≤ 2 := by
    exact_mod_cast (card_insert_le _ _).trans (by simp : #({2 % q} : Finset ℕ) + 1 ≤ 2)
  calc
    _ ≤ ∑ j ∈ Icc 1 ⌊X⌋₊ ×ˢ ({0, 2 % q} : Finset ℕ), C * (j.1 : ℝ)⁻¹ := by
      refine sum_le_sum_of_injOn e hinj ?_ (fun p hp ↦ ?_)
        (fun _ _ _ ↦ mul_nonneg hC (by positivity))
      · intro j hj
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
        exact (he p hp).1
      · have hj : (0 : ℝ) < (e p).1 := by
          exact_mod_cast (mem_Icc.mp (mem_product.mp (he p hp).1).1).1
        have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr (by have := (mem_filter.mp hp).2; omega)
        have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
        have hInv : 1 / (p : ℝ) ≤ (2 / q) * ((e p).1 : ℝ)⁻¹ := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ hp' hj, one_mul, div_mul_eq_mul_div,
            le_div_iff₀ hq', mul_comm _ (q : ℝ)]
          exact_mod_cast (he p hp).2
        calc
          log p / p ≤ log X * (1 / p) := by
            rw [mul_one_div]
            exact div_le_div_of_nonneg_right (log_le_log hp' (hhi p (mem_filter.mp hp).1)) hp'.le
          _ ≤ log X * ((2 / q) * ((e p).1 : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hInv hlog
          _ = C * ((e p).1 : ℝ)⁻¹ := by dsimp [C]; ring
    _ = (#({0, 2 % q} : Finset ℕ) : ℝ) * C * (harmonic ⌊X⌋₊ : ℝ) := by
      simp only [sum_product, sum_const, nsmul_eq_mul, ← mul_sum,
        harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      ring
    _ ≤ 2 * C * (1 + log X) := by
      refine mul_le_mul (by gcongr) (harmonic_floor_le_one_add_log X hX) ?_
        (mul_nonneg (by norm_num) hC)
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      exact sum_nonneg fun _ _ ↦ by positivity
    _ = _ := by dsimp [C]; ring

end TauCeti

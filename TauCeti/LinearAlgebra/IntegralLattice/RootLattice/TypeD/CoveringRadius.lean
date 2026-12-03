/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.Plus
import Mathlib.Algebra.Order.Round

/-!
# A covering bound for the spinor glue lattices `Dₙ⁺`

For `n` divisible by eight, every rational vector `y ∈ ℚⁿ` lies within squared distance
`n / 8` of the spinor glue lattice `Dₙ⁺ = Dₙ ∪ (s + Dₙ)`. At rank eight, where `D₈⁺` is the `E₈`
root lattice, this is the classical fact that the covering radius of `E₈` is at most `1`.

The proof is the decoding argument of Conway and Sloane. Write `tᵢ = |yᵢ - round yᵢ|`, so
`0 ≤ tᵢ ≤ 1/2`, and let `M` and `m` be the largest and smallest of the `tᵢ`.

* Rounding every coordinate gives an integer vector at squared distance `A = ∑ tᵢ²`. Pushing the
  coordinate with `tᵢ = M` to its other integer neighbour changes the parity of the coordinate sum
  and gives squared distance `A + 1 - 2M`. One of the two lies in `Dₙ`.
* Rounding every coordinate to the nearest half-integer instead gives squared distance
  `B = ∑ (1/2 - tᵢ)²`; pushing the coordinate with `tᵢ = m` to its other half-integer neighbour
  gives `B + 2m`. One of the two lies in `s + Dₙ`.

Since `tᵢ² ≤ M tᵢ` and `(1/2 - tᵢ)² ≤ (1/2 - m)(1/2 - tᵢ)`, with `S = ∑ tᵢ` one has
`A ≤ M S` and `B ≤ (1/2 - m)(n/2 - S)`. If `S ≤ n/4` the first bound gives
`A + 1 - 2M ≤ n/8`, and otherwise the second gives `B + 2m ≤ n/8`.

## Main results

* `TauCeti.IntegralLattice.exists_norm_sub_le_checkerboardPlusLattice`: every `y ∈ ℚⁿ` is within
  squared distance `n / 8` of a vector of `Dₙ⁺`.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 4, §8.1, and
  Chapter 20, §2 (decoding `Dₙ` and `E₈`).
-/

public section

namespace TauCeti.IntegralLattice

variable {n : ℕ}

open Finset

/-- Adding `a` at coordinate `j` changes a sum of squares by `2 a f j + a²`. -/
private theorem sum_add_single_sq (f : Fin n → ℚ) (j : Fin n) (a : ℚ) :
    ∑ i, (f i + (Pi.single j a : Fin n → ℚ) i) ^ 2 = ∑ i, f i ^ 2 + (2 * a * f j + a ^ 2) := by
  have h (i : Fin n) : (f i + (Pi.single j a : Fin n → ℚ) i) ^ 2 =
      f i ^ 2 + (Pi.single j (2 * a * f j + a ^ 2) : Fin n → ℚ) i := by
    by_cases hi : i = j
    · subst hi
      simp only [Pi.single_eq_same]
      ring
    · simp [Pi.single_eq_of_ne hi]
  simp only [h, sum_add_distrib, sum_pi_single', mem_univ, ite_true]

/-- An integer vector lies in the checkerboard lattice `Dₙ` after possibly moving one coordinate
by `±1`, since such a move flips the parity of the coordinate sum. -/
private theorem mem_checkerboardCarrier_or_add_single_mem (v : Fin n → ℚ)
    (hv : ∀ i, ∃ z : ℤ, v i = z) (j : Fin n) {s : ℚ} (hs : s = 1 ∨ s = -1) :
    v ∈ checkerboardCarrier n ∨ v + Pi.single j s ∈ checkerboardCarrier n := by
  choose z hz using hv
  have hsum : ∑ i, v i = ((∑ i, z i : ℤ) : ℚ) := by simp [hz]
  rcases Int.even_or_odd (∑ i, z i) with ⟨m, hm⟩ | ⟨m, hm⟩
  · left
    refine (mem_checkerboardCarrier_iff _).2 ⟨fun i ↦ ⟨z i, hz i⟩, m, ?_⟩
    rw [hsum, hm]
    push_cast
    ring
  · right
    have hint : ∀ i, ∃ z' : ℤ, (v + (Pi.single j s : Fin n → ℚ)) i = z' := by
      intro i
      by_cases hi : i = j
      · subst hi
        rcases hs with rfl | rfl
        · exact ⟨z i + 1, by simp [hz]⟩
        · exact ⟨z i - 1, by simp [hz, sub_eq_add_neg]⟩
      · exact ⟨z i, by simp [Pi.single_eq_of_ne hi, hz]⟩
    have hsum' : ∑ i, (v + (Pi.single j s : Fin n → ℚ)) i = ∑ i, v i + s := by
      simp [sum_add_distrib, sum_pi_single']
    rcases hs with rfl | rfl
    · refine (mem_checkerboardCarrier_iff _).2 ⟨hint, m + 1, ?_⟩
      rw [hsum', hsum, hm]
      push_cast
      ring
    · refine (mem_checkerboardCarrier_iff _).2 ⟨hint, m, ?_⟩
      rw [hsum', hsum, hm]
      push_cast
      ring

/-- The numerical heart of the decoding argument: for `0 ≤ tᵢ ≤ 1/2` with largest entry `t j`
and smallest entry `t k`, either `∑ tᵢ² + 1 - 2 t j ≤ n/8` or `∑ (tᵢ - 1/2)² + 2 t k ≤ n/8`. -/
private theorem sum_sq_add_le_or_sum_sq_add_le (hn : 8 ≤ n) (t : Fin n → ℚ)
    (h0 : ∀ i, 0 ≤ t i) (h1 : ∀ i, t i ≤ 1 / 2) {j k : Fin n} (hj : ∀ i, t i ≤ t j)
    (hk : ∀ i, t k ≤ t i) :
    ∑ i, t i ^ 2 + (1 - 2 * t j) ≤ n / 8 ∨ ∑ i, (t i - 1 / 2) ^ 2 + 2 * t k ≤ n / 8 := by
  have hn' : (8 : ℚ) ≤ n := by exact_mod_cast hn
  have hA : ∑ i, t i ^ 2 ≤ t j * ∑ i, t i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ ↦ by nlinarith [h0 i, hj i]
  have hB : ∑ i, (t i - 1 / 2) ^ 2 ≤ (1 / 2 - t k) * (n / 2 - ∑ i, t i) := by
    have hS : (n / 2 - ∑ i, t i : ℚ) = ∑ i, (1 / 2 - t i) := by
      simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hS, mul_sum]
    exact sum_le_sum fun i _ ↦ by nlinarith [h1 i, hk i]
  rcases le_or_gt (∑ i, t i) (n / 4) with hS | hS
  · left
    nlinarith [h0 j, h1 j]
  · right
    nlinarith [h0 k, h1 k]

/-- The side of the nearest integer on which `x` lies: `1` if `round x ≤ x` and `-1` otherwise. -/
private noncomputable def roundSide (x : ℚ) : ℚ := if 0 ≤ x - round x then 1 else -1

private theorem roundSide_eq_one_or_eq_neg_one (x : ℚ) : roundSide x = 1 ∨ roundSide x = -1 := by
  unfold roundSide
  split_ifs <;> simp

private theorem sub_round_eq_roundSide_mul (x : ℚ) : x - round x = roundSide x * |x - round x| := by
  unfold roundSide
  split_ifs with h
  · rw [abs_of_nonneg h, one_mul]
  · rw [abs_of_neg (not_le.mp h)]
    ring

/-- Moving each coordinate from its nearest integer by `c i` towards `y i`: the squared distance
from `y` is `∑ (tᵢ - cᵢ)²`, with `tᵢ = |yᵢ - round yᵢ|`. -/
private theorem sum_sq_sub_round_add_roundSide_mul (y c : Fin n → ℚ) :
    ∑ i, (y i - (round (y i) + roundSide (y i) * c i)) ^ 2 =
      ∑ i, (|y i - round (y i)| - c i) ^ 2 := by
  refine sum_congr rfl fun i _ ↦ ?_
  have h := sub_round_eq_roundSide_mul (y i)
  have hs : roundSide (y i) * roundSide (y i) = 1 := by
    rcases roundSide_eq_one_or_eq_neg_one (y i) with h' | h' <;> rw [h'] <;> norm_num
  linear_combination (y i - round (y i) - roundSide (y i) * c i +
    roundSide (y i) * (|y i - round (y i)| - c i)) * h + (|y i - round (y i)| - c i) ^ 2 * hs

/-- The integer step of the decoding: some vector of `Dₙ` is within squared distance
`∑ tᵢ² + 1 - 2 tⱼ` of `y`, for any coordinate `j`. -/
private theorem exists_mem_checkerboardCarrier_sum_sq_le (y : Fin n → ℚ) (j : Fin n) :
    ∃ z ∈ checkerboardCarrier n, ∑ i, (y i - z i) ^ 2 ≤
      ∑ i, |y i - round (y i)| ^ 2 + (1 - 2 * |y j - round (y j)|) := by
  set r : Fin n → ℚ := fun i ↦ (round (y i) : ℚ) with hr
  have h1 : r + Pi.single j (roundSide (y j)) =
      fun i ↦ r i + roundSide (y i) * (Pi.single j (1 : ℚ) : Fin n → ℚ) i := by
    ext i
    by_cases hi : i = j
    · subst hi
      simp
    · simp [Pi.single_eq_of_ne hi]
  have hneg (i : Fin n) : |y i - round (y i)| - (Pi.single j (1 : ℚ) : Fin n → ℚ) i =
      |y i - round (y i)| + (Pi.single j (-1 : ℚ) : Fin n → ℚ) i := by
    rw [Pi.single_neg, Pi.neg_apply, sub_eq_add_neg]
  rcases mem_checkerboardCarrier_or_add_single_mem r (fun i ↦ ⟨round (y i), rfl⟩) j
    (roundSide_eq_one_or_eq_neg_one (y j)) with hz | hz
  · refine ⟨r, hz, ?_⟩
    simp only [hr, sq_abs]
    linarith [abs_sub_round (y j)]
  · refine ⟨_, hz, ?_⟩
    rw [h1, sum_sq_sub_round_add_roundSide_mul]
    simp only [hneg, sum_add_single_sq]
    linarith

/-- The half-integer step of the decoding: some vector of the spinor coset `s + Dₙ` is within
squared distance `∑ (tᵢ - 1/2)² + 2 tₖ` of `y`, for any coordinate `k`. -/
private theorem exists_sub_mem_checkerboardCarrier_sum_sq_le (y : Fin n → ℚ) (k : Fin n) :
    ∃ z, z - checkerboardSpinor n ∈ checkerboardCarrier n ∧ ∑ i, (y i - z i) ^ 2 ≤
      ∑ i, (|y i - round (y i)| - 1 / 2) ^ 2 + 2 * |y k - round (y k)| := by
  set h₀ : Fin n → ℚ := fun i ↦ round (y i) + roundSide (y i) * (1 / 2) with hh₀
  have hint (i : Fin n) : ∃ z : ℤ, (h₀ - checkerboardSpinor n) i = z := by
    rcases roundSide_eq_one_or_eq_neg_one (y i) with h | h
    · exact ⟨round (y i), by simp [hh₀, h, checkerboardSpinor_apply]⟩
    · exact ⟨round (y i) - 1, by simp [hh₀, h, checkerboardSpinor_apply]; ring⟩
  have hneg : -roundSide (y k) = 1 ∨ -roundSide (y k) = -1 := by
    rcases roundSide_eq_one_or_eq_neg_one (y k) with h | h <;> rw [h] <;> norm_num
  have h1 : h₀ + Pi.single k (-roundSide (y k)) = fun i ↦ round (y i) +
      roundSide (y i) * (1 / 2 + (Pi.single k (-1 : ℚ) : Fin n → ℚ) i) := by
    ext i
    by_cases hi : i = k
    · subst hi
      simp [hh₀]
      ring
    · simp [hh₀, Pi.single_eq_of_ne hi]
  have hshift (i : Fin n) : |y i - round (y i)| - (1 / 2 + (Pi.single k (-1 : ℚ) : Fin n → ℚ) i) =
      (|y i - round (y i)| - 1 / 2) + (Pi.single k (1 : ℚ) : Fin n → ℚ) i := by
    rw [Pi.single_neg, Pi.neg_apply]
    ring
  rcases mem_checkerboardCarrier_or_add_single_mem _ hint k hneg with hz | hz
  · refine ⟨h₀, hz, ?_⟩
    rw [hh₀, sum_sq_sub_round_add_roundSide_mul y fun _ ↦ 1 / 2]
    linarith [abs_nonneg (y k - round (y k))]
  · refine ⟨h₀ + Pi.single k (-roundSide (y k)), by rwa [add_sub_right_comm], ?_⟩
    rw [h1, sum_sq_sub_round_add_roundSide_mul]
    simp only [hshift]
    rw [sum_add_single_sq (fun i ↦ |y i - round (y i)| - 1 / 2) k 1]
    linarith

/-- **A covering bound for `Dₙ⁺`.** For `n` divisible by eight, every rational vector `y ∈ ℚⁿ`
lies within squared distance `n / 8` of the spinor glue lattice `Dₙ⁺`. At rank eight this says
that every point of `ℚ⁸` is within distance `1` of `E₈ = D₈⁺`. -/
theorem exists_norm_sub_le_checkerboardPlusLattice (hn : 8 ∣ n) (y : Fin n → ℚ) :
    ∃ z ∈ (checkerboardPlusLattice n hn).carrier,
      (checkerboardPlusLattice n hn).norm (y - z) ≤ n / 8 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · refine ⟨y, by rw [Subsingleton.elim y 0]; exact Submodule.zero_mem _, ?_⟩
    rw [sub_self, map_zero, Nat.cast_zero, zero_div]
  have : NeZero n := ⟨hn0.ne'⟩
  have hnorm (z : Fin n → ℚ) :
      (checkerboardPlusLattice n hn).norm (y - z) = ∑ i, (y i - z i) ^ 2 := by
    rw [norm_apply, checkerboardPlusLattice_form, checkerboardLattice_form_apply]
    simp only [Pi.sub_apply, sq]
  have hmem (z : Fin n → ℚ) :
      z ∈ (checkerboardPlusLattice n hn).carrier ↔
        z ∈ checkerboardCarrier n ∨ z - checkerboardSpinor n ∈ checkerboardCarrier n := by
    rw [checkerboardPlusLattice_carrier,
      mem_checkerboardPlusCarrier_iff n (even_iff_two_dvd.mpr (dvd_trans (by norm_num) hn)),
      checkerboardLattice_carrier]
  set t : Fin n → ℚ := fun i ↦ |y i - round (y i)|
  obtain ⟨j, -, hj⟩ := exists_max_image univ t univ_nonempty
  obtain ⟨k, -, hk⟩ := exists_min_image univ t univ_nonempty
  rcases sum_sq_add_le_or_sum_sq_add_le (Nat.le_of_dvd hn0 hn) t
      (fun i ↦ abs_nonneg _) (fun i ↦ abs_sub_round (y i)) (fun i ↦ hj i (mem_univ i))
      (fun i ↦ hk i (mem_univ i)) with h | h
  · obtain ⟨z, hz, hle⟩ := exists_mem_checkerboardCarrier_sum_sq_le y j
    exact ⟨z, (hmem z).2 (Or.inl hz), (hnorm z).trans_le (hle.trans h)⟩
  · obtain ⟨z, hz, hle⟩ := exists_sub_mem_checkerboardCarrier_sum_sq_le y k
    exact ⟨z, (hmem z).2 (Or.inr hz), (hnorm z).trans_le (hle.trans h)⟩

end TauCeti.IntegralLattice

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import TauCeti.Combinatorics.Words.Mechanical.Complexity
import TauCeti.Analysis.Real.Sqrt.DecimalBounds
import TauCeti.NumberTheory.Real.GoldenRatio

/-!
# Worked examples: mechanical words and their complexity

* **The Fibonacci word.** The lower mechanical word of slope `2 - φ` and intercept `2 - φ` is
  `0100101001001010010100100101…`. The points `{-k (2 - φ)}`, `0 ≤ k ≤ 3`, and its four factors
  `001`, `010`, `100`, `101` of length `3` are computed.
* **Slope `√2 - 1`.** The lower and the upper word of intercept `0` differ only at position `0`,
  and those of intercept `3 - 5 α` exactly at the positions `4` and `5`. Every lower word of this
  slope has the factors `00`, `01`, `10` of length `2`, and not `11`.
* **Slope `3 / 2 + √2`.** The letters are `2` and `3`, and the factors of length `2` are `23`, `32`
  and `33`: the slope need not lie in `(0, 1)`.
* **Slope `1 / 2`.** The lower word `0101…` and the upper word `1010…` differ at every position,
  and the complexity at `2` is `2` and not `3`. So neither the comparison of the two words nor the
  complexity `n + 1` holds for rational slopes.

## References

* P. Alessandri and V. Berthé, *Three distance theorems and combinatorics on words*,
  Enseign. Math. 44 (1998), 103–132, §2.
-/

public section

open Real TauCeti TauCeti.Rotation
open scoped goldenRatio

namespace TauCeti.MechanicalWordExamples

/-- For irrational `α`, the factors of length `n` are the first `n` letters of the lower words with
intercepts `-k α`, `0 ≤ k ≤ n`. The integer parts in these letters are those of the multiples
`(j - k) α`, which can be read off a rational approximation `p / q` of `α`. -/
private theorem range_factor_eq {α : ℝ} (hα : Irrational α) (ρ : ℝ) {n : ℕ} (p q : ℤ)
    (S : Finset (List ℤ)) (hS : ((Finset.range (n + 1)).image fun k : ℕ ↦ (List.range n).map
      fun j : ℕ ↦ ((j + 1 : ℕ) - k : ℤ) * p / q - ((j : ℤ) - k) * p / q) = S)
    (h : ∀ j < n + 1, ∀ k < n + 1, ⌊(j : ℝ) * α + k * -α⌋ = ((j : ℤ) - k) * p / q) :
    (Set.range fun i : ℕ ↦ (List.range n).map fun k ↦ lowerMechanical α ρ (i + k)) =
      S := by
  have hw (k : ℕ) (hk : k < n + 1) : (List.range n).map (lowerMechanical α (k * -α)) =
      (List.range n).map fun j : ℕ ↦
        ((j + 1 : ℕ) - k : ℤ) * p / q - ((j : ℤ) - k) * p / q := by
    refine List.map_congr_left fun j hj ↦ ?_
    have hj := List.mem_range.1 hj
    rw [← h (j + 1) (by omega) k hk, ← h j (by omega) k hk, lowerMechanical_def, Nat.cast_succ]
  rw [← hS, hα.range_factor_lowerMechanical, ← Finset.coe_image, Finset.coe_inj]
  ext w
  simp only [Finset.mem_image, mem_orbitFract, exists_exists_and_eq_and, lowerMechanical_fract,
    Finset.mem_range]
  exact exists_congr fun k ↦ and_congr_right fun hk ↦ by rw [hw k hk]

/-! ### The Fibonacci word -/

private theorem irrational_two_sub_goldenRatio : Irrational (2 - φ) := by
  simpa using goldenRatio_irrational.ratCast_sub 2

/-- **Check.** The first `28` letters of the Fibonacci word. -/
example : (List.range 28).map (lowerMechanical (2 - φ) (2 - φ)) =
    [0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1] := by
  have h (n : ℕ) (hn : n < 29) :
      ⌊(n : ℝ) * (2 - φ) + (2 - φ)⌋ = ((n : ℤ) + 1) * 381966 / 1000000 := by
    have h₁ := goldenRatio_gt_d7
    have h₂ := goldenRatio_lt_d6
    rw [Int.floor_eq_iff]
    interval_cases n <;> constructor <;> norm_num <;> linarith
  have h' : ∀ n ∈ List.range 28, lowerMechanical (2 - φ) (2 - φ) n =
      ((n : ℤ) + 2) * 381966 / 1000000 - ((n : ℤ) + 1) * 381966 / 1000000 := by
    intro n hn
    have hn := List.mem_range.1 hn
    have h₁ := h (n + 1) (by omega)
    push_cast at h₁
    rw [lowerMechanical_def, h₁, h n (by omega)]
    ring_nf
  rw [List.map_congr_left h']
  decide

/-- **Check.** The points `{-k (2 - φ)}`, `0 ≤ k ≤ 3`, that cut the circle for the factors of
length `3` of the Fibonacci word. -/
theorem orbitFract_neg_two_sub_goldenRatio_four :
    orbitFract (-(2 - φ)) 4 = {0, √5 - 2, (√5 - 1) / 2, (3 * √5 - 5) / 2} := by
  have h₁ := sqrt_five_gt_d7
  have h₂ := sqrt_five_lt_d6
  have h (k : ℕ) (z : ℤ) (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) (h : k * -(2 - φ) = z + x) :
      Int.fract (k * -(2 - φ)) = x := by
    rw [h, Int.fract_intCast_add, Int.fract_eq_self.2 ⟨hx, hx'⟩]
  have p₁ := h 1 (-1) ((√5 - 1) / 2) (by linarith) (by linarith)
    (by rw [goldenRatio]; push_cast; ring)
  have p₂ := h 2 (-1) (√5 - 2) (by linarith) (by linarith) (by rw [goldenRatio]; push_cast; ring)
  have p₃ := h 3 (-2) ((3 * √5 - 5) / 2) (by linarith) (by linarith)
    (by rw [goldenRatio]; push_cast; ring)
  push_cast at p₁ p₂ p₃
  ext x
  simp only [mem_orbitFract, Nat.exists_lt_succ_right, Nat.cast_zero, Finset.mem_insert,
    Finset.mem_singleton, Nat.cast_one, Nat.cast_ofNat, p₁, p₂, p₃]
  simp
  tauto

/-- **Check.** The Fibonacci word has the four factors `001`, `010`, `100`, `101` of length `3`. -/
example : (Set.range fun i : ℕ ↦ (List.range 3).map fun k ↦
      lowerMechanical (2 - φ) (2 - φ) (i + k)) =
    {[0, 0, 1], [0, 1, 0], [1, 0, 0], [1, 0, 1]} := by
  have h₁ := goldenRatio_gt_d7
  have h₂ := goldenRatio_lt_d6
  refine (range_factor_eq irrational_two_sub_goldenRatio _ 38 100
    {[0, 0, 1], [0, 1, 0], [1, 0, 0], [1, 0, 1]} (by decide)
    fun j hj k hk ↦ ?_).trans (by simp)
  rw [Int.floor_eq_iff]
  interval_cases j <;> interval_cases k <;> constructor <;> norm_num <;> linarith

/-- **Check.** The Fibonacci word has complexity `n + 1`. -/
example (n : ℕ) : Function.complexity (lowerMechanical (2 - φ) (2 - φ)) n = n + 1 :=
  irrational_two_sub_goldenRatio.complexity_lowerMechanical _ n

/-! ### The slope `√2 - 1` -/

private theorem irrational_sqrt_two_sub_one : Irrational (√2 - 1) := by
  simpa using irrational_sqrt_two.sub_ratCast 1

/-- **Check.** The lower and the upper word of slope `√2 - 1` and intercept `0` begin with `0` and
`1`, and agree from position `1` on. -/
example : lowerMechanical (√2 - 1) 0 0 = 0 ∧ upperMechanical (√2 - 1) 0 0 = 1 ∧
    ∀ n ≠ 0, lowerMechanical (√2 - 1) 0 n = upperMechanical (√2 - 1) 0 n := by
  have h₁ := sqrt_two_gt_d6
  have h₂ := sqrt_two_lt_d6
  refine ⟨?_, ?_, fun n hn ↦ irrational_sqrt_two_sub_one.lowerMechanical_eq_upperMechanical
    (m := 0) ⟨0, by simp⟩ hn n.succ_ne_zero⟩
  · simp only [lowerMechanical_def, Nat.cast_zero, zero_add, one_mul, zero_mul, add_zero,
      Int.floor_zero, sub_zero, Int.floor_eq_zero_iff]
    constructor <;> linarith
  · rw [upperMechanical_eq_one_iff (by linarith)]
    simp
    linarith

/-- **Check.** The lower and the upper word of slope `α = √2 - 1` and intercept `3 - 5 α` differ
exactly at the positions `4` and `5`. -/
example (n : ℕ) : lowerMechanical (√2 - 1) (3 - 5 * (√2 - 1)) n ≠
    upperMechanical (√2 - 1) (3 - 5 * (√2 - 1)) n ↔ n = 4 ∨ n = 5 := by
  have hα := irrational_sqrt_two_sub_one
  have h₅ : ((5 : ℕ) : ℝ) * (√2 - 1) + (3 - 5 * (√2 - 1)) ∈ Set.range ((↑) : ℤ → ℝ) :=
    ⟨3, by push_cast; ring⟩
  refine ⟨fun h ↦ by_contra fun hn ↦ h ?_, ?_⟩
  · exact hα.lowerMechanical_eq_upperMechanical h₅ (by omega) (by omega)
  · -- At positions `4` and `6` the line passes through no integer.
    rintro (rfl | rfl) <;> rw [Ne, lowerMechanical_eq_upperMechanical_iff]
    · rintro h
      obtain ⟨z, hz⟩ := h.2 (by convert h₅ using 2; norm_num)
      exact hα.ne_int (3 - z) (by push_cast at hz ⊢; linarith)
    · rintro h
      obtain ⟨z, hz⟩ := h.1 h₅
      exact hα.ne_int (z - 3) (by push_cast at hz ⊢; linarith)

/-- **Check.** Every lower mechanical word of slope `√2 - 1` has the three factors `00`, `01`, `10`
of length `2`. The word `11` does not occur, since the slope is less than `1 / 2`. -/
example (ρ : ℝ) : (Set.range fun i : ℕ ↦ (List.range 2).map fun k ↦
      lowerMechanical (√2 - 1) ρ (i + k)) = {[0, 0], [0, 1], [1, 0]} := by
  have h₁ := sqrt_two_gt_d6
  have h₂ := sqrt_two_lt_d6
  refine (range_factor_eq irrational_sqrt_two_sub_one _ 41 100 {[0, 0], [0, 1], [1, 0]} (by decide)
    fun j hj k hk ↦ ?_).trans (by simp)
  rw [Int.floor_eq_iff]
  interval_cases j <;> interval_cases k <;> constructor <;> norm_num <;> linarith

/-! ### The slope `3 / 2 + √2` -/

/-- **Check.** The lower mechanical word of slope `3 / 2 + √2` and intercept `0` has the three
factors `23`, `32`, `33` of length `2`. -/
example : (Set.range fun i : ℕ ↦ (List.range 2).map fun k ↦
      lowerMechanical (3 / 2 + √2) 0 (i + k)) = {[2, 3], [3, 2], [3, 3]} := by
  have h₁ := sqrt_two_gt_d6
  have h₂ := sqrt_two_lt_d6
  have hα : Irrational (3 / 2 + √2) := by simpa using irrational_sqrt_two.ratCast_add (3 / 2)
  refine (range_factor_eq hα _ 291 100 {[2, 3], [3, 2], [3, 3]} (by decide)
    fun j hj k hk ↦ ?_).trans (by simp)
  rw [Int.floor_eq_iff]
  interval_cases j <;> interval_cases k <;> constructor <;> norm_num <;> linarith

/-! ### The slope `1 / 2` -/

/-- The lower mechanical word of slope `1 / 2` and intercept `0` is `0101…`. -/
theorem lowerMechanical_one_half (n : ℕ) : lowerMechanical (1 / 2) 0 n = n % 2 := by
  have h (m : ℕ) : ⌊(m : ℝ) * (1 / 2) + 0⌋ = m / 2 := by
    rw [Int.floor_eq_iff]
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [show ((2 * k : ℕ) : ℤ) / 2 = k by omega]
      push_cast; constructor <;> linarith
    · rw [show ((2 * k + 1 : ℕ) : ℤ) / 2 = k by omega]
      push_cast; constructor <;> linarith
  have h₁ := h (n + 1)
  push_cast at h₁
  rw [lowerMechanical_def, h₁, h]
  omega

/-- The upper mechanical word of slope `1 / 2` and intercept `0` is `1010…`. -/
theorem upperMechanical_one_half (n : ℕ) : upperMechanical (1 / 2) 0 n = (n + 1) % 2 := by
  have h (m : ℕ) : ⌈(m : ℝ) * (1 / 2) + 0⌉ = (m + 1) / 2 := by
    rw [Int.ceil_eq_iff]
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [show (((2 * k : ℕ) : ℤ) + 1) / 2 = k by omega]
      push_cast; constructor <;> linarith
    · rw [show (((2 * k + 1 : ℕ) : ℤ) + 1) / 2 = k + 1 by omega]
      push_cast; constructor <;> linarith
  have h₁ := h (n + 1)
  push_cast at h₁
  rw [upperMechanical_def, h₁, h]
  omega

/-- **Check.** The lower and the upper word of slope `1 / 2` and intercept `0` differ everywhere. -/
example (n : ℕ) : lowerMechanical (1 / 2) 0 n ≠ upperMechanical (1 / 2) 0 n := by
  rw [lowerMechanical_one_half, upperMechanical_one_half]
  omega

/-- **Check.** The lower word `0101…` of slope `1 / 2` has only the two factors `01` and `10` of
length `2`: the complexity `n + 1` needs an irrational slope. -/
example : Function.complexity (lowerMechanical (1 / 2) 0) 2 = 2 := by
  have h : (Set.range fun i : ℕ ↦ (List.range 2).map fun k ↦ lowerMechanical (1 / 2) 0 (i + k)) =
      {[0, 1], [1, 0]} := by
    refine subset_antisymm ?_ (Set.insert_subset ⟨0, ?_⟩ (Set.singleton_subset_iff.2 ⟨1, ?_⟩))
    · rintro _ ⟨i, rfl⟩
      rcases Int.emod_two_eq_zero_or_one i with hi | hi
      · have hi' : ((i : ℤ) + 1) % 2 = 1 := by omega
        simp [List.range_succ, lowerMechanical_one_half, hi, hi', -one_div]
      · have hi' : ((i : ℤ) + 1) % 2 = 0 := by omega
        simp [List.range_succ, lowerMechanical_one_half, hi, hi', -one_div]
    all_goals simp [List.range_succ, lowerMechanical_one_half, -one_div]
  rw [Function.complexity_def, h, Set.ncard_pair (by simp)]

/-- **Check.** The lower mechanical word of slope `3 / 2` and intercept `0` is `1212…`. -/
example (n : ℕ) : lowerMechanical (3 / 2) 0 n = 1 + n % 2 := by
  have h (x : ℝ) : x * (3 / 2) + 0 = x * (1 / 2) + 0 + x := by ring
  have h₁ := lowerMechanical_one_half n
  rw [lowerMechanical_def] at h₁ ⊢
  rw [h, h, Int.floor_add_natCast, ← Nat.cast_succ, Int.floor_add_natCast, Nat.cast_succ]
  push_cast
  omega

end TauCeti.MechanicalWordExamples

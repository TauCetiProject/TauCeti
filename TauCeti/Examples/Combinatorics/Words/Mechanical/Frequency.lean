/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import TauCeti.Combinatorics.Words.Mechanical.Frequency
public import TauCeti.Examples.Combinatorics.Words.Mechanical
import TauCeti.Analysis.Real.Sqrt.DecimalBounds
import TauCeti.Dynamics.Rotation.ThreeGap.Golden

/-!
# Worked examples: frequencies of factors of mechanical words

* For a slope `0 < α < 1`, the letter `1` of a lower or upper mechanical word has frequency `α`.
* For the slope `1/2` the points `{-k α}`, `k ≤ 2`, are only the two points `0` and `1/2`, and the
  word `10` has frequency `1/2`, in the lower and in the upper word and for every intercept. So the
  description of the factors covers rational slopes, where points coincide.
* The word `01` occurs in the lower word `0101…` of slope `1/2` and intercept `0` at `⌊N/2⌋ + 1`
  of the positions `0, …, N`, and its frequency is `1/2`.
* For the slope `1/3` the points `{-k α}`, `k ≤ 3`, are only the three points `0`, `1/3` and
  `2/3`. The lower and upper words of this slope have only the three factors `001`, `010` and
  `100` of length `3`, so complexity `3` and not `4`, and each of them has frequency `1/3`.
* For the slope `2 - φ`, the slope of the Fibonacci word, the factors of length `2` have the two
  frequencies `φ⁻¹ ^ 2` and `φ⁻¹ ^ 3`, and those of length `3` have the three frequencies
  `φ⁻¹ ^ 2`, `φ⁻¹ ^ 3` and `φ⁻¹ ^ 4`, of which the first is the sum of the other two. So the bound
  of three frequencies is attained. For every length, two factors have frequencies within a factor
  of `φ ^ 2` of each other.
* Factor by factor, `001`, `010`, `100` and `101` have the frequencies `√5 - 2`, `(3 - √5)/2`,
  `√5 - 2` and `(7 - 3 √5)/2` in the mechanical words of slope `2 - φ`. The frequencies of `010`
  and `101` differ by the factor `φ ^ 2` exactly, so the bound `φ ^ 2` is attained.

## References

* P. Alessandri and V. Berthé, *Three distance theorems and combinatorics on words*,
  Enseign. Math. 44 (1998), 103–132, §2.
-/

public section

open Function Real
open scoped goldenRatio

namespace TauCeti.MechanicalFrequencyExamples

open MechanicalWord Rotation

variable {α ρ : ℝ} {u : ℕ → ℤ}

/-- **Check.** For `0 < α < 1`, the letter `1` has frequency `α` in the lower and in the upper
mechanical word of slope `α`. -/
example (h₀ : 0 < α) (h₁ : α < 1)
    (hu : (∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * α + ρ⌋ - ⌊(n : ℝ) * α + ρ⌋) ∨
      ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * α + ρ⌉ - ⌈(n : ℝ) * α + ρ⌉) :
    frequency u [1] = α := by
  have hfract : Int.fract (-α) = 1 - α := by
    rw [Int.fract_eq_iff]
    exact ⟨by linarith, by linarith, -1, by push_cast; ring⟩
  have hO : orbitFract (-α) 2 = {0, 1 - α} := by
    ext x
    simp [mem_orbitFract, Nat.le_one_iff_eq_zero_or_eq_one, or_and_right,
      exists_or, hfract, eq_comm]
  have h := frequency_eq_of_tendsto <| tendsto_occurrenceCount_div (n := 1) hu (t := 1 - α)
    (by simp [hO]) (Or.inr ⟨by simp [hO, IsGreatest, h₁.le], rfl⟩)
  have h1 : ⌊1 - α⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by linarith, by linarith⟩
  simpa [h1] using h

/-- **Check.** The word `10` has frequency `1/2` in the lower and in the upper mechanical word of
slope `1/2`, for every intercept. The upper word `1010…` and the lower word `0101…` of intercept `0`
differ at every position. -/
example (hu : (∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * (1 / 2) + ρ⌋ - ⌊(n : ℝ) * (1 / 2) + ρ⌋) ∨
      ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * (1 / 2) + ρ⌉ - ⌈(n : ℝ) * (1 / 2) + ρ⌉) :
    frequency u [1, 0] = 1 / 2 := by
  have hle : ∀ x ∈ orbitFract (-(1 / 2)) 3, x ≤ 1 / 2 := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_orbitFract.1 hx
    interval_cases k <;> norm_num [Int.fract_eq_iff, Int.fract]
  have hmem : (1 / 2 : ℝ) ∈ orbitFract (-(1 / 2)) 3 :=
    mem_orbitFract.2 ⟨1, by norm_num, by norm_num [Int.fract_eq_iff]⟩
  have h := frequency_eq_of_tendsto <| tendsto_occurrenceCount_div (n := 2) hu hmem
    (Or.inr ⟨⟨hmem, hle⟩, rfl⟩)
  norm_num [List.range_succ] at h ⊢
  exact h

/-- **Check.** The factors of length `2` of a mechanical word of slope `2 - φ`, such as the
Fibonacci word, have two different frequencies, `φ⁻¹ ^ 3` and `φ⁻¹ ^ 2`. -/
example (hu : (∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * (2 - φ) + ρ⌋ - ⌊(n : ℝ) * (2 - φ) + ρ⌋) ∨
      ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * (2 - φ) + ρ⌉ - ⌈(n : ℝ) * (2 - φ) + ρ⌉) :
    frequency u '' (Set.range fun i : ℕ ↦ (List.range 2).map fun k ↦ u (i + k)) =
      {φ⁻¹ ^ 3, φ⁻¹ ^ 2} := by
  -- The points `{-k (2 - φ)}` are the points `{k φ}` of the golden rotation, with the same gaps.
  have hφ : -(2 - φ) = φ + (-2 : ℤ) := by push_cast; ring
  rw [image_frequency_range_factor hu, hφ, gaps_add_intCast,
    gaps_goldenRatio_toFinset (k := 1) (by decide) (by decide)]
  simp [Nat.fib_add_two]

/-- **Check.** The factors of length `3` of a mechanical word of slope `2 - φ` have three different
frequencies, `φ⁻¹ ^ 4`, `φ⁻¹ ^ 3` and their sum `φ⁻¹ ^ 2`. -/
example (hu : (∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * (2 - φ) + ρ⌋ - ⌊(n : ℝ) * (2 - φ) + ρ⌋) ∨
      ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * (2 - φ) + ρ⌉ - ⌈(n : ℝ) * (2 - φ) + ρ⌉) :
    frequency u '' (Set.range fun i : ℕ ↦ (List.range 3).map fun k ↦ u (i + k)) =
      {φ⁻¹ ^ 4, φ⁻¹ ^ 3, φ⁻¹ ^ 2} := by
  have hφ : -(2 - φ) = φ + (-2 : ℤ) := by push_cast; ring
  rw [image_frequency_range_factor hu, hφ, gaps_add_intCast,
    gaps_goldenRatio_toFinset (k := 2) (by decide) (by decide)]
  simp [Nat.fib_add_two]

/-- **Check.** Two factors of the same length of a mechanical word of slope `2 - φ` have frequencies
within a factor of `φ ^ 2` of each other. -/
example (hu : (∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * (2 - φ) + ρ⌋ - ⌊(n : ℝ) * (2 - φ) + ρ⌋) ∨
      ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * (2 - φ) + ρ⌉ - ⌈(n : ℝ) * (2 - φ) + ρ⌉) (n i j : ℕ) :
    frequency u ((List.range n).map fun k ↦ u (i + k)) ≤
      φ ^ 2 * frequency u ((List.range n).map fun k ↦ u (j + k)) := by
  have hφ : -(2 - φ) = φ + (-2 : ℤ) := by push_cast; ring
  have key (i : ℕ) : frequency u ((List.range n).map fun k ↦ u (i + k)) ∈ gaps φ (n + 1) := by
    rw [← gaps_add_intCast φ (-2), ← hφ, ← Multiset.mem_toFinset, ← Finset.mem_coe,
      ← image_frequency_range_factor hu]
    exact Set.mem_image_of_mem _ ⟨i, rfl⟩
  exact gaps_goldenRatio_le_sq_mul _ _ (key i) _ (key j)

/-! ### Frequencies of single factors -/

/-- The frequency of the factor attached to a point `t` of an explicitly known set `S` of the points
`{-k α}`, `0 ≤ k ≤ n`: it is the distance from `t` to the next point of `S`, or to `1` if `t` is the
largest point of `S`. -/
private theorem frequency_eq_of_orbitFract_eq
    (hu : (∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * α + ρ⌋ - ⌊(n : ℝ) * α + ρ⌋) ∨
      ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * α + ρ⌉ - ⌈(n : ℝ) * α + ρ⌉)
    {n : ℕ} {S : Finset ℝ} (hS : orbitFract (-α) (n + 1) = S) {t : ℝ} (ht : t ∈ S)
    {w : List ℤ}
    (hw : (List.range n).map (fun k : ℕ ↦ ⌊((k : ℝ) + 1) * α + t⌋ - ⌊(k : ℝ) * α + t⌋) = w)
    {g : ℝ}
    (hg : (∃ z ∈ S, t < z ∧ (∀ x ∈ S, t < x → z ≤ x) ∧ g = z - t) ∨
      ((∀ x ∈ S, x ≤ t) ∧ g = 1 - t)) :
    frequency u w = g := by
  subst hS hw
  refine frequency_eq_of_tendsto (tendsto_occurrenceCount_div hu ht ?_)
  rcases hg with ⟨z, hz, htz, hmin, rfl⟩ | ⟨hmax, rfl⟩
  · exact Or.inl ⟨z, ⟨⟨hz, htz⟩, fun x hx ↦ hmin x hx.1 hx.2⟩, rfl⟩
  · exact Or.inr ⟨⟨ht, hmax⟩, rfl⟩

/-- The first three letters of the lower mechanical word of slope `α` and intercept `t`, read off
four integer parts. -/
private theorem map_range_three_floor_sub_floor {t : ℝ} {a b c d : ℤ} (h₀ : ⌊t⌋ = a)
    (h₁ : ⌊α + t⌋ = b) (h₂ : ⌊2 * α + t⌋ = c) (h₃ : ⌊3 * α + t⌋ = d) :
    (List.range 3).map (fun k : ℕ ↦ ⌊((k : ℝ) + 1) * α + t⌋ - ⌊(k : ℝ) * α + t⌋) =
      [b - a, c - b, d - c] := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil]
  norm_num [h₀, h₁, h₂, h₃]

/-! ### The word `0101…` -/

/-- **Check.** The word `01` occurs in the lower mechanical word `0101…` of slope `1 / 2` and
intercept `0` at `⌊N / 2⌋ + 1` of the positions `0, …, N`. -/
theorem occurrenceCount_lowerMechanical_one_half (N : ℕ) :
    occurrenceCount (lowerMechanical (1 / 2) 0) [0, 1] N = N / 2 + 1 := by
  induction N with
  | zero =>
    simp [occurrenceCount_zero, List.range_succ, MechanicalWordExamples.lowerMechanical_one_half,
      -one_div]
  | succ N ih =>
    rw [occurrenceCount_succ, ih]
    simp [List.range_succ, MechanicalWordExamples.lowerMechanical_one_half, -one_div]
    split_ifs with h <;> omega

/-- **Check.** The word `01` has frequency `1 / 2` in the word `0101…`. -/
example : frequency (lowerMechanical (1 / 2) 0) [0, 1] = 1 / 2 := by
  have hS : orbitFract (-(1 / 2)) 3 = {0, 1 / 2} := by
    ext x
    simp only [mem_orbitFract, Nat.exists_lt_succ_right, Nat.lt_one_iff, exists_eq_left,
      Finset.mem_insert, Finset.mem_singleton]
    norm_num [Int.fract_eq_iff]
    grind
  refine frequency_eq_of_orbitFract_eq (Or.inl fun n ↦ lowerMechanical_def _ _ n) hS
    (t := 0) (by simp) ?_ (Or.inl ⟨1 / 2, by simp, by norm_num, by simp, by ring⟩)
  norm_num [List.range_succ]

/-! ### The slope `1 / 3` -/

/-- **Check.** The lower mechanical word of slope `1 / 3` and intercept `0` is `001001…`. -/
example (n : ℕ) :
    lowerMechanical (1 / 3) 0 n = if n % 3 = 2 then 1 else 0 := by
  have h (m : ℕ) : ⌊(m : ℝ) * (1 / 3) + 0⌋ = m / 3 := by
    rw [show (m : ℝ) * (1 / 3) + 0 = (m : ℝ) / ((3 : ℕ) : ℝ) by push_cast; ring,
      Int.floor_div_natCast, Int.floor_natCast]
    rfl
  have h₁ := h (n + 1)
  push_cast at h₁
  rw [lowerMechanical_def, h₁, h]
  split_ifs <;> omega

/-- For the slope `1 / 3` the points `{-k α}`, `0 ≤ k ≤ 3`, are only the three points `0`, `1 / 3`,
`2 / 3`. -/
theorem orbitFract_neg_one_third_four : orbitFract (-(1 / 3)) 4 = {0, 1 / 3, 2 / 3} := by
  ext x
  simp only [mem_orbitFract, Nat.exists_lt_succ_right, Nat.lt_one_iff, exists_eq_left,
    Finset.mem_insert, Finset.mem_singleton]
  norm_num [Int.fract_eq_iff]
  grind

/-- The words attached to the three points `0`, `1 / 3`, `2 / 3` for the slope `1 / 3`. -/
private theorem map_range_three_one_third :
    (List.range 3).map (fun k : ℕ ↦ ⌊((k : ℝ) + 1) * (1 / 3) + 0⌋ - ⌊(k : ℝ) * (1 / 3) + 0⌋) =
        [0, 0, 1] ∧
      (List.range 3).map (fun k : ℕ ↦
        ⌊((k : ℝ) + 1) * (1 / 3) + 1 / 3⌋ - ⌊(k : ℝ) * (1 / 3) + 1 / 3⌋) = [0, 1, 0] ∧
      (List.range 3).map (fun k : ℕ ↦
        ⌊((k : ℝ) + 1) * (1 / 3) + 2 / 3⌋ - ⌊(k : ℝ) * (1 / 3) + 2 / 3⌋) = [1, 0, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [List.range_succ]

/-- **Check.** The lower and the upper mechanical words of slope `1 / 3` have only the three factors
`001`, `010`, `100` of length `3`, one for each of the three points `0`, `1 / 3`, `2 / 3`. So the
complexity at `3` is `3` and not `4`: points `{-k α}` coincide for a rational slope. -/
example (hu : (∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * (1 / 3) + ρ⌋ - ⌊(n : ℝ) * (1 / 3) + ρ⌋) ∨
      ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * (1 / 3) + ρ⌉ - ⌈(n : ℝ) * (1 / 3) + ρ⌉) :
    (Set.range fun i : ℕ ↦ (List.range 3).map fun k ↦ u (i + k)) =
        {[0, 0, 1], [0, 1, 0], [1, 0, 0]} ∧
      complexity u 3 = 3 := by
  obtain ⟨h₀, h₁, h₂⟩ := map_range_three_one_third
  have h : (Set.range fun i : ℕ ↦ (List.range 3).map fun k ↦ u (i + k)) =
      {[0, 0, 1], [0, 1, 0], [1, 0, 0]} := by
    rw [range_factor_eq_image_orbitFract hu, orbitFract_neg_one_third_four]
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
      h₀, h₁, h₂]
  refine ⟨h, ?_⟩
  rw [complexity_def, h, Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by simp)]

/-- **Check.** In the lower and the upper mechanical words of slope `1 / 3`, each of the three
factors `001`, `010`, `100` of length `3` has frequency `1 / 3`, the length of each of the three
gaps between the points `0`, `1 / 3`, `2 / 3`. -/
example (hu : (∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * (1 / 3) + ρ⌋ - ⌊(n : ℝ) * (1 / 3) + ρ⌋) ∨
      ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * (1 / 3) + ρ⌉ - ⌈(n : ℝ) * (1 / 3) + ρ⌉) :
    frequency u [0, 0, 1] = 1 / 3 ∧ frequency u [0, 1, 0] = 1 / 3 ∧
      frequency u [1, 0, 0] = 1 / 3 := by
  obtain ⟨h₀, h₁, h₂⟩ := map_range_three_one_third
  have hS := orbitFract_neg_one_third_four
  refine ⟨frequency_eq_of_orbitFract_eq hu hS (by simp) h₀
      (Or.inl ⟨1 / 3, by simp, by norm_num, by norm_num, by ring⟩),
    frequency_eq_of_orbitFract_eq hu hS (by simp) h₁
      (Or.inl ⟨2 / 3, by simp, by norm_num, by norm_num, by ring⟩),
    frequency_eq_of_orbitFract_eq hu hS (by simp) h₂ (Or.inr ⟨by norm_num, by ring⟩)⟩

/-! ### The factors of length `3` of the Fibonacci word -/

/-- **Check.** In a lower or upper mechanical word of slope `2 - φ`, such as the Fibonacci word, the
factors `001`, `010`, `100`, `101` of length `3` have the frequencies `√5 - 2`, `(3 - √5) / 2`,
`√5 - 2` and `(7 - 3 √5) / 2`: the gaps that follow the points `0`, `√5 - 2`, `(√5 - 1) / 2` and
`(3 √5 - 5) / 2` attached to them. -/
theorem frequency_two_sub_goldenRatio
    (hu : (∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * (2 - φ) + ρ⌋ - ⌊(n : ℝ) * (2 - φ) + ρ⌋) ∨
      ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * (2 - φ) + ρ⌉ - ⌈(n : ℝ) * (2 - φ) + ρ⌉) :
    frequency u [0, 0, 1] = √5 - 2 ∧ frequency u [0, 1, 0] = (3 - √5) / 2 ∧
      frequency u [1, 0, 0] = √5 - 2 ∧ frequency u [1, 0, 1] = (7 - 3 * √5) / 2 := by
  have h₁ := sqrt_five_gt_d7
  have h₂ := sqrt_five_lt_d6
  have hφ : φ = (1 + √5) / 2 := rfl
  have hS := MechanicalWordExamples.orbitFract_neg_two_sub_goldenRatio_four
  have hfloor (x : ℝ) (z : ℤ) (h : (z : ℝ) ≤ x) (h' : x < z + 1) : ⌊x⌋ = z :=
    Int.floor_eq_iff.2 ⟨h, h'⟩
  refine ⟨frequency_eq_of_orbitFract_eq hu hS (t := 0) (by simp)
      (map_range_three_floor_sub_floor (a := 0) (b := 0) (c := 0) (d := 1) ?_ ?_ ?_ ?_)
      (Or.inl ⟨√5 - 2, by simp, by linarith, ?_, by ring⟩),
    frequency_eq_of_orbitFract_eq hu hS (t := √5 - 2) (by simp)
      (map_range_three_floor_sub_floor (a := 0) (b := 0) (c := 1) (d := 1) ?_ ?_ ?_ ?_)
      (Or.inl ⟨(√5 - 1) / 2, by simp, by linarith, ?_, by ring⟩),
    frequency_eq_of_orbitFract_eq hu hS (t := (√5 - 1) / 2) (by simp)
      (map_range_three_floor_sub_floor (a := 0) (b := 1) (c := 1) (d := 1) ?_ ?_ ?_ ?_)
      (Or.inl ⟨(3 * √5 - 5) / 2, by simp, by linarith, ?_, by ring⟩),
    frequency_eq_of_orbitFract_eq hu hS (t := (3 * √5 - 5) / 2) (by simp)
      (map_range_three_floor_sub_floor (a := 0) (b := 1) (c := 1) (d := 2) ?_ ?_ ?_ ?_)
      (Or.inr ⟨?_, by ring⟩)⟩
  -- The remaining goals are the integer parts of `t + k (2 - φ)` and the comparisons between the
  -- points; the decimal bounds on `√5` decide all of them.
  all_goals first
    | exact hfloor _ _ (by push_cast; linarith) (by push_cast; linarith)
    | (simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
       refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> linarith)

/-- **Check.** In a mechanical word of slope `2 - φ`, the frequency of the factor `010` is exactly
`φ ^ 2` times the frequency of the factor `101`: the bound of
`TauCeti.Rotation.gaps_goldenRatio_le_sq_mul` is attained. -/
example (hu : (∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * (2 - φ) + ρ⌋ - ⌊(n : ℝ) * (2 - φ) + ρ⌋) ∨
      ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * (2 - φ) + ρ⌉ - ⌈(n : ℝ) * (2 - φ) + ρ⌉) :
    frequency u [0, 1, 0] = φ ^ 2 * frequency u [1, 0, 1] := by
  obtain ⟨-, h₁, -, h₃⟩ := frequency_two_sub_goldenRatio hu
  rw [h₁, h₃, goldenRatio]
  linear_combination (3 * √5 - 1) / 8 * Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)

end TauCeti.MechanicalFrequencyExamples

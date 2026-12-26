/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.GaltonWatson.ConditionedOffspring
public import TauCeti.Examples.Probability.GaltonWatson.LocalLimit.Basic
public import TauCeti.Probability.GaltonWatson.RatioLimit
import TauCeti.Topology.UnitInterval.Half

/-!
# Examples: the ratio limit for the number of vertices of a critical BGW tree

Worked cases of `MeasureTheory.Measure.tendsto_bgwLaw_vertexCount_ratio`: for a critical offspring
law of span `d`, other than the point mass at `1`, `P(|T| = n + d) / P(|T| = n) → 1` as `n → ∞`
along `n ≡ 1 (mod d)`.

* Geometric offspring of parameter `½`: the ratio is `catalan n / (4 catalan (n - 1))`.
* Offspring law `½ δ₀ + ½ δ₂`, of span `2`: the ratio tends to `1` for steps of `2`, while for steps
  of `1` it only takes the values `0` and `∞`.
* Offspring law `⅗ δ₀ + ⅕ δ₂ + ⅕ δ₃`: the span is `1`, but the tree has `2` vertices with
  probability `0`, so grafting a tree of positive probability on a leaf never raises the number of
  vertices by exactly `1`.
  The theorem still applies, since `1 = 3 - 2`.
* A critical law of infinite variance, for which the asymptotics `P(|T| = n) ∼ c n^(-3/2)` fail.
* Offspring law `½ δ₀ + ½ δ₁`, of mean `½`: the ratio is `½`, so the hypothesis that
  the mean is `1` cannot be dropped.
* Offspring law `δ₁`: the tree is infinite, and the ratio is `0 / 0 = 0`.

## References

* R. Abraham, J.-F. Delmas, *An introduction to Bienaymé–Galton–Watson trees and their local
  limits*, arXiv:1506.05571v3, Lemma 3.20, p. 23.
-/

public section

open MeasureTheory Measure ProbabilityTheory Filter TauCeti
open TauCeti.Examples.ConditionedOffspring (heavyLaw offspringMean_heavyLaw offspringSpan_heavyLaw)
open TauCeti.Examples.GaltonWatsonConditionedTree
  (binary offspringMean_binary offspringSpan_binary)
open TauCeti.Examples.GaltonWatsonLocalLimit
open unitInterval (half)
open scoped ENNReal Topology

namespace TauCeti.Examples.GaltonWatsonRatioLimit

/-! ### Geometric offspring -/

/-- For geometric offspring of parameter `½`, `P(|T| = n) = catalan (n - 1) / 2^(2n - 1)`, and the
ratio limit says that the quotients of consecutive Catalan numbers tend to `4`. -/
example : Tendsto (fun j : ℕ ↦ (catalan (j + 1) : ℝ) / (4 * catalan j)) atTop (𝓝 1) := by
  have h := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp
    (tendsto_bgwLaw_vertexCount_ratio _ offspringMean_geometricMeasure_half
      (by
        rw [Probability.geometricMeasure_half_singleton]
        exact (pow_lt_one₀ zero_le ENNReal.one_half_lt_one two_ne_zero).ne) 1)
  refine h.congr fun j ↦ ?_
  simp only [Function.comp_apply, offspringSpan_geometricMeasure_half, one_mul, ENNReal.toReal_div,
    ← measureReal_def, measureReal_bgwLaw_geometricMeasure_half]
  field_simp
  ring

/-! ### Binary offspring -/

/-- For the offspring law `½ δ₀ + ½ δ₂`, consecutive odd sizes are asymptotically equally likely. -/
example : Tendsto (fun j : ℕ ↦
    bgwLaw binary {T : LocallyFiniteTree | T.vertexCount = (2 * (j + 1) + 1 : ℕ)} /
      bgwLaw binary {T : LocallyFiniteTree | T.vertexCount = (2 * j + 1 : ℕ)}) atTop (𝓝 1) := by
  simpa only [offspringSpan_binary] using
    tendsto_bgwLaw_vertexCount_ratio binary offspringMean_binary (by simp) 1

/-- For the offspring law `½ δ₀ + ½ δ₂`, the tree has `n` vertices with positive probability exactly
when `n` is odd. -/
theorem bgwLaw_binary_vertexCount_ne_zero_iff (n : ℕ) :
    bgwLaw binary {T : LocallyFiniteTree | T.vertexCount = n} ≠ 0 ↔ Odd n := by
  constructor
  · intro h
    have := modEq_offspringSpan_of_bgwLaw_vertexCount_ne_zero h
    rw [offspringSpan_binary] at this
    exact Nat.odd_iff.2 this
  · rintro ⟨j, rfl⟩
    -- The word with `j` letters `2` followed by `j + 1` letters `0`.
    refine (bgwLaw_vertexCount_ne_zero_iff _).2 ⟨fun i ↦ if (i : ℕ) < j then 2 else 0, ?_, ?_⟩
    · simp [Finset.sum_ite, Fin.card_filter_val_lt]
      omega
    · intro i
      dsimp only
      split_ifs <;> simp

/-- For steps of `1` instead of `2`, the ratio is `0` or `∞` at every `n`. -/
theorem bgwLaw_binary_vertexCount_succ_div (n : ℕ) :
    bgwLaw binary {T : LocallyFiniteTree | T.vertexCount = (n + 1 : ℕ)} /
      bgwLaw binary {T : LocallyFiniteTree | T.vertexCount = n} = if Odd n then 0 else ∞ := by
  have h (k : ℕ) := (bgwLaw_binary_vertexCount_ne_zero_iff k).not_right
  split_ifs with hn
  · rw [(h _).2 (Nat.not_odd_iff_even.2 hn.add_one), ENNReal.zero_div]
  · rw [(h _).2 hn, ENNReal.div_zero ((bgwLaw_binary_vertexCount_ne_zero_iff _).2
      (Nat.not_odd_iff_even.1 hn).add_one)]

/-- So the ratio for steps of `1` does not tend to `1`. -/
example : ¬Tendsto (fun n : ℕ ↦
    bgwLaw binary {T : LocallyFiniteTree | T.vertexCount = (n + 1 : ℕ)} /
      bgwLaw binary {T : LocallyFiniteTree | T.vertexCount = n}) atTop (𝓝 1) := by
  intro h
  obtain ⟨n, hn0, hn⟩ := ((h.eventually_ne one_ne_zero).and
    (h.eventually_ne ENNReal.one_ne_top)).exists
  rw [bgwLaw_binary_vertexCount_succ_div] at hn0 hn
  split_ifs at hn0 hn <;> simp_all

/-! ### A law of span `1` without a tree of two vertices -/

/-- The offspring law `⅗ δ₀ + ⅕ δ₂ + ⅕ δ₃`. -/
noncomputable abbrev twoThree : Measure ℕ :=
  (3 / 5 : ℝ≥0∞) • dirac 0 + (1 / 5 : ℝ≥0∞) • dirac 2 + (1 / 5 : ℝ≥0∞) • dirac 3

instance : IsProbabilityMeasure twoThree := ⟨by
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.add_div, ← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 + 1 = 5 by norm_num]
  exact ENNReal.div_self (by simp) (by simp)⟩

theorem offspringMean_twoThree : twoThree.offspringMean = 1 := by
  simp only [offspringMean_add, offspringMean_smul, offspringMean_dirac, smul_eq_mul, Nat.cast_zero,
    mul_zero, zero_add]
  rw [← mul_add, ← ENNReal.mul_div_right_comm, one_mul, Nat.cast_ofNat, Nat.cast_ofNat,
    show (2 : ℝ≥0∞) + 3 = 5 by norm_num]
  exact ENNReal.div_self (by simp) (by simp)

theorem offspringSpan_twoThree : twoThree.offspringSpan = 1 :=
  Nat.dvd_one.1 ((Nat.dvd_add_right (offspringSpan_dvd (k := 2) (by simp))).1
    (offspringSpan_dvd (k := 3) (by simp)))

/-- The tree has two vertices with probability `0`: its root would have one child. -/
example : bgwLaw twoThree {T : LocallyFiniteTree | T.vertexCount = (2 : ℕ)} = 0 := by
  by_contra h
  obtain ⟨x, hx, hν⟩ := (bgwLaw_vertexCount_ne_zero_iff _).1 h
  have h1 : twoThree {1} = 0 := by simp
  have hne (i : Fin 2) : x i ≠ 1 := fun hi ↦ hν i (hi ▸ h1)
  rw [Fin.sum_univ_two] at hx
  have := hne 0
  have := hne 1
  omega

/-- The ratio limit holds for steps of `1`. -/
example : Tendsto (fun j : ℕ ↦
    bgwLaw twoThree {T : LocallyFiniteTree | T.vertexCount = (j + 1 + 1 : ℕ)} /
      bgwLaw twoThree {T : LocallyFiniteTree | T.vertexCount = (j + 1 : ℕ)}) atTop (𝓝 1) := by
  simpa only [offspringSpan_twoThree, one_mul] using
    tendsto_bgwLaw_vertexCount_ratio twoThree offspringMean_twoThree (by simp) 1

/-! ### Infinite variance -/

/-- The ratio limit for `heavyLaw`, whose masses are proportional to `k^(-5/2)` for `k ≥ 2`. Its
second moment is infinite (`TauCeti.Examples.ConditionedOffspring.lintegral_sq_heavyLaw`). -/
example : Tendsto (fun j : ℕ ↦
    bgwLaw heavyLaw {T : LocallyFiniteTree | T.vertexCount = (j + 1 + 1 : ℕ)} /
      bgwLaw heavyLaw {T : LocallyFiniteTree | T.vertexCount = (j + 1 : ℕ)}) atTop (𝓝 1) := by
  simpa only [offspringSpan_heavyLaw, one_mul] using
    tendsto_bgwLaw_vertexCount_ratio heavyLaw offspringMean_heavyLaw (by simp) 1

/-! ### The hypotheses on the law -/

/-- For the offspring law `½ δ₀ + ½ δ₁`, of mean `½`, the tree is a path, with `n ≥ 1` vertices with
probability `2^(-n)`, and the ratio is `½`. So the hypothesis that the mean is `1` cannot be
dropped. -/
example (j : ℕ) :
    bgwLaw (bernoulliMeasure 0 1 half) {T : LocallyFiniteTree | T.vertexCount = (j + 1 + 1 : ℕ)} /
      bgwLaw (bernoulliMeasure 0 1 half) {T : LocallyFiniteTree | T.vertexCount = (j + 1 : ℕ)} =
        2⁻¹ := by
  have h (n : ℕ) : bgwLaw (bernoulliMeasure 0 1 half)
      {T : LocallyFiniteTree | T.vertexCount = (n + 1 : ℕ)} = 2⁻¹ ^ (n + 1) := by
    rw [bgwLaw_vertexCount_of_forall_two_le _ (fun k hk ↦ ?_) (Nat.le_add_left 1 n)]
    · simp [pow_succ']
    · simp [show 0 ≠ k by omega, show 1 ≠ k by omega]
  rw [h, h, pow_succ' _ (j + 1), ENNReal.mul_div_cancel_right (by simp) (by simp)]

/-- For the point mass at `1` the tree is infinite, and every ratio is `0 / 0 = 0`. -/
example (j m : ℕ) :
    bgwLaw (dirac 1) {T : LocallyFiniteTree | T.vertexCount = (j + m + 1 : ℕ)} /
      bgwLaw (dirac 1) {T : LocallyFiniteTree | T.vertexCount = (j + 1 : ℕ)} = 0 := by
  rw [bgwLaw_vertexCount_of_forall_two_le _ (fun k hk ↦ ?_) (Nat.le_add_left 1 _)]
  · simp
  · simp [show 1 ≠ k by omega]

end TauCeti.Examples.GaltonWatsonRatioLimit

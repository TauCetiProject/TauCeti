/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.GaltonWatson.ConditionedTree
public import TauCeti.Probability.GaltonWatson.LocalLimit.Basic
public import TauCeti.Probability.GaltonWatson.VertexCount
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Topology.UnitInterval.Half

/-!
# Examples: the probability that a critical BGW tree has `n` vertices

Worked cases of `MeasureTheory.Measure.tendsto_bgwLaw_vertexCount`, which gives the limit
`d / √(2πσ²)` of `n^(3/2) P(|T| = n)` along `n ≡ 1 (mod d)`.

* Geometric offspring of parameter `½`: the variance is `2`, the span is `1`, and the limit is
  `1 / √(4π)`. The second moment, which is `3`, would give `1 / √(6π)`. Since
  `P(|T| = n) = catalan (n - 1) / 2^(2n - 1)`, this is the asymptotics of the Catalan numbers.
* Offspring law `½ δ₀ + ½ δ₂`: the variance is `1`, the span is `2`, and the limit is `2 / √(2π)`.
  Without the factor `d` it would be half of that.
* Offspring law `19/24 δ₀ + 1/8 δ₄ + 1/12 δ₆`: the span is `2`, but `P(|T| = 3) = 0`, so that the
  asymptotics hold only for large `n`.
* Offspring law `δ₁`: the tree is infinite and the limit is `0`.
* Infinite variance: the limit is `0`.

## References

* S. Janson, *Asymptotic normality of fringe subtrees and additive functionals in conditioned
  Galton–Watson trees*, arXiv:1312.1211v1, (4.13), p. 15.
-/

public section

open MeasureTheory Measure ProbabilityTheory Filter TauCeti TauCeti.Probability
open unitInterval (half half_ne_zero)
open scoped ENNReal Topology

namespace TauCeti.Examples.GaltonWatsonLocalLimit

/-! ### Geometric offspring -/

theorem offspringMean_geometricMeasure_half : (geometricMeasure half).offspringMean = 1 := by
  rw [offspringMean_def, lintegral_cast_geometricMeasure]
  norm_num

theorem offspringSpan_geometricMeasure_half : (geometricMeasure half).offspringSpan = 1 :=
  Nat.dvd_one.1 <| offspringSpan_dvd <| by
    rw [geometricMeasure_singleton half_ne_zero]
    norm_num

theorem variance_geometricMeasure_half : Var[fun k : ℕ ↦ (k : ℝ); geometricMeasure half] = 2 := by
  have h := variance_id_map_cast_geometricMeasure (p := half)
  rw [variance_map aemeasurable_id .of_discrete] at h
  exact h.trans (by norm_num)

/-- For geometric offspring of parameter `½`, `n^(3/2) P(|T| = n) → 1 / √(4π)`. -/
theorem tendsto_bgwLaw_geometricMeasure_half :
    Tendsto (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) *
      (bgwLaw (geometricMeasure half)).real {T : LocallyFiniteTree | T.vertexCount = (j + 1 : ℕ)})
      atTop (𝓝 (1 / √(4 * Real.pi))) := by
  have h := tendsto_bgwLaw_vertexCount _ offspringMean_geometricMeasure_half
  simp only [offspringSpan_geometricMeasure_half, variance_geometricMeasure_half, one_mul,
    Nat.cast_one] at h
  convert h using 4
  ring

/-- For geometric offspring of parameter `½`, `P(|T| = n) = catalan (n - 1) / 2^(2n - 1)`, here with
`n = j + 1`. -/
theorem measureReal_bgwLaw_geometricMeasure_half (j : ℕ) :
    (bgwLaw (geometricMeasure half)).real {T : LocallyFiniteTree | T.vertexCount = (j + 1 : ℕ)} =
      catalan j / 2 ^ (2 * j + 1) := by
  rw [measureReal_def, bgwLaw_geometricMeasure_vertexCount half_ne_zero (Nat.le_add_left 1 j)]
  have hp : (ENNReal.ofReal half).toReal = 1 / 2 := ENNReal.toReal_ofReal half.property.1
  have hq : (ENNReal.ofReal (1 - half)).toReal = 1 / 2 := by
    rw [ENNReal.toReal_ofReal (sub_nonneg.2 half.property.2)]
    norm_num
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, hp, hq,
    Nat.add_sub_cancel, one_div, inv_pow]
  field_simp
  ring

/-- The two together give the asymptotics of the Catalan numbers. -/
example : Tendsto (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * (catalan j / 2 ^ (2 * j + 1)))
    atTop (𝓝 (1 / √(4 * Real.pi))) := by
  simpa only [measureReal_bgwLaw_geometricMeasure_half] using tendsto_bgwLaw_geometricMeasure_half

/-! ### Binary offspring -/

open GaltonWatsonConditionedTree (binary offspringMean_binary offspringSpan_binary)

theorem variance_binary : Var[fun k : ℕ ↦ (k : ℝ); binary] = 1 := by
  rw [variance_eq_integral .of_discrete, integral_bernoulliMeasure, integral_bernoulliMeasure]
  norm_num

/-- For the offspring law `½ δ₀ + ½ δ₂`, `n^(3/2) P(|T| = n) → 2 / √(2π)` along the odd `n`. -/
example :
    Tendsto (fun j : ℕ ↦ ((2 * j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) *
      (bgwLaw binary).real {T : LocallyFiniteTree | T.vertexCount = (2 * j + 1 : ℕ)})
      atTop (𝓝 (2 / √(2 * Real.pi))) := by
  have h := tendsto_bgwLaw_vertexCount binary offspringMean_binary
  simpa only [offspringSpan_binary, variance_binary, mul_one, Nat.cast_ofNat] using h

/-! ### Small sizes -/

/-- The law `19/24 δ₀ + 1/8 δ₄ + 1/12 δ₆`. -/
noncomputable def zeroFourSix : Measure ℕ :=
  (19 / 24 : ℝ≥0∞) • dirac 0 + (1 / 8 : ℝ≥0∞) • dirac 4 + (1 / 12 : ℝ≥0∞) • dirac 6

theorem zeroFourSix_apply (s : Set ℕ) : zeroFourSix s =
    19 / 24 * s.indicator 1 0 + 1 / 8 * s.indicator 1 4 + 1 / 12 * s.indicator 1 6 := by
  simp [zeroFourSix]

instance : IsProbabilityMeasure zeroFourSix where
  measure_univ := by
    rw [zeroFourSix_apply, ← ENNReal.toReal_eq_one_iff]
    simp [ENNReal.toReal_add]
    norm_num

theorem zeroFourSix_singleton_ne_zero_iff {k : ℕ} :
    zeroFourSix {k} ≠ 0 ↔ k = 0 ∨ k = 4 ∨ k = 6 := by
  by_cases h0 : k = 0 <;> by_cases h4 : k = 4 <;> by_cases h6 : k = 6 <;>
    simp_all [zeroFourSix_apply, eq_comm (b := k)]

theorem offspringMean_zeroFourSix : zeroFourSix.offspringMean = 1 := by
  rw [offspringMean_def, zeroFourSix, ← ENNReal.toReal_eq_one_iff]
  simp [ENNReal.toReal_add, ENNReal.mul_eq_top]
  norm_num

theorem offspringSpan_zeroFourSix : zeroFourSix.offspringSpan = 2 := by
  refine Nat.dvd_antisymm ?_ (dvd_offspringSpan_iff.2 fun k hk ↦ ?_)
  · have h4 := offspringSpan_dvd (zeroFourSix_singleton_ne_zero_iff.2 (.inr (.inl rfl)))
    have h6 := offspringSpan_dvd (zeroFourSix_singleton_ne_zero_iff.2 (.inr (.inr rfl)))
    simpa using Nat.dvd_sub h6 h4
  · rcases zeroFourSix_singleton_ne_zero_iff.1 hk with rfl | rfl | rfl <;> decide

/-- The congruence `n ≡ 1 (mod d)` is not sufficient for small sizes: the critical law
`19/24 δ₀ + 1/8 δ₄ + 1/12 δ₆` has span `2`, yet `P(|T| = 3) = 0`, since three elements of
`{0, 4, 6}` never add up to `2`. -/
example : bgwLaw zeroFourSix {T : LocallyFiniteTree | T.vertexCount = (3 : ℕ)} = 0 := by
  by_contra h
  obtain ⟨x, hx, hpos⟩ := (bgwLaw_vertexCount_ne_zero_iff _).1 h
  simp only [zeroFourSix_singleton_ne_zero_iff] at hpos
  rw [Fin.sum_univ_three] at hx
  have := hpos 0
  have := hpos 1
  have := hpos 2
  omega

/-! ### Laws of zero real variance -/

/-- For `ν = δ₁` the constant is `1 / √0 = 0`: the tree is infinite. -/
example :
    Tendsto (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) *
      (bgwLaw (dirac 1)).real {T : LocallyFiniteTree | T.vertexCount = (j + 1 : ℕ)})
      atTop (𝓝 0) := by
  simpa [variance_dirac] using tendsto_bgwLaw_vertexCount (dirac 1) (by simp)

/-- For a critical law of infinite variance, such as `ν {k} = c k^(-5/2)` for `k ≥ 2` with `ν {0}`
and `ν {1}` chosen to make the mean `1`, `P(|T| = n) = o(n^(-3/2))`. -/
example (ν : Measure ℕ) [IsProbabilityMeasure ν] (hcrit : ν.offspringMean = 1)
    (hν : ¬MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) :
    Tendsto (fun j : ℕ ↦ ((ν.offspringSpan * j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) *
      (bgwLaw ν).real {T : LocallyFiniteTree | T.vertexCount = (ν.offspringSpan * j + 1 : ℕ)})
      atTop (𝓝 0) := by
  simpa [variance_of_not_memLp .of_discrete hν] using tendsto_bgwLaw_vertexCount ν hcrit

end TauCeti.Examples.GaltonWatsonLocalLimit

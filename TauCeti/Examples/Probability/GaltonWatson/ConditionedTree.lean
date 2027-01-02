/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.GaltonWatson.ConditionedTree
import TauCeti.Topology.UnitInterval.Half

/-!
# Examples: the size of a Bienaymé–Galton–Watson tree

Worked values for the number of vertices `|T|` of the Bienaymé–Galton–Watson (BGW) tree and for the
tree conditioned on its size.

* `ν = ½ δ₀ + ½ δ₂`: the mean is `1`, the span is `2`, `P(|T| = 2) = 0`, the law conditioned on an
  even number of vertices is zero, `P(|T| = 3) = ⅛`, and the tree conditioned on three vertices is
  the cherry.
* `ν = δ₁`: the span is `1` but no finite size has positive probability, so the hypothesis
  `ν {0} ≠ 0` of `MeasureTheory.Measure.eventually_bgwLaw_vertexCount_ne_zero` is needed.
* `ν = ½ δ₀ + ½ δ₁`: the span is `1` and `P(|T| = n) = 2⁻ⁿ` for `n ≥ 1`. This is a case of
  `MeasureTheory.Measure.bgwLaw_vertexCount_of_forall_two_le`.
* `ν = δ₀`: the span is the junk value `0` and `P(|T| = 1) = 1`.
* `ν = ¼ δ₀ + ¼ δ₁ + ½ δ₂`: `P(|T| = 3) = 3/64`, in accordance with Kemperman's formula.
* At `n = 0` Kemperman's formula fails: the left side is `0` and the right side is `1`.
* Poisson offspring of mean `c`: `P(|T| = 1) = e⁻ᶜ`. For `c = 1`, `P(|T| = 3) = 3/2 e⁻³`, and the
  tree conditioned on three vertices is the path with probability `2/3` and the cherry with
  probability `1/3`, so it is not uniform. At `n = 0` Borel's law fails: the left side is `0` and
  the right side is `1`.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), p. 6, Example 9.2, pp. 26–27, and Corollary 14.6, p. 64.
* I. Kortchemski, *random-trees-lean* v1.1.3, github.com/igor-kortchemski/random-trees-lean: the
  module `BGWTest.SizeLocalLimitNarrow` (private theorem `twoChildStar_sizeThree`) computes the
  probability `1/3` of the cherry for Poisson offspring of mean `1`.
-/

public section

open MeasureTheory Measure ProbabilityTheory TauCeti TauCeti.PlaneTree
open scoped ENNReal NNReal Nat

namespace TauCeti.Examples.GaltonWatsonConditionedTree

/-- There are two trees with three vertices, the cherry and the path, so
`P(|T| = 3) = ν {0} ^ 2 * ν {2} + ν {0} * ν {1} ^ 2`. -/
theorem bgwLaw_vertexCount_three (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    bgwLaw ν {T : LocallyFiniteTree | T.vertexCount = (3 : ℕ)} =
      ν {0} ^ 2 * ν {2} + ν {0} * ν {1} ^ 2 := by
  have hwords : (Finset.finAntidiagonal 3 2 : Finset (Fin 3 → ℕ)) =
      {![2, 0, 0], ![0, 2, 0], ![0, 0, 2], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]} := by
    ext x
    simp only [Finset.mem_finAntidiagonal, Fin.sum_univ_three, Finset.mem_insert,
      Finset.mem_singleton, funext_iff, Fin.forall_fin_succ]
    simp
    omega
  have h := natCast_mul_bgwLaw_vertexCount_eq_sum ν (n := 3) (by norm_num)
  rw [show 3 - 1 = 2 from rfl, hwords, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at h
  simp only [Fin.prod_univ_three, Matrix.cons_val] at h
  refine (ENNReal.mul_right_inj (a := ((3 : ℕ) : ℝ≥0∞)) (by simp) (by simp)).1 (h.trans ?_)
  push_cast
  ring

/-! ### Full binary trees -/

section Binary

/-- The critical binary offspring law `½ δ₀ + ½ δ₂`, a Bernoulli law on `{0, 2}`. -/
noncomputable abbrev binary : Measure ℕ := bernoulliMeasure 0 2 unitInterval.half

/-- The offspring law `½ δ₀ + ½ δ₂` is critical. -/
theorem offspringMean_binary : binary.offspringMean = 1 := by
  simp [bernoulliMeasure_def, ENNReal.smul_def, ENNReal.inv_mul_cancel]

theorem offspringSpan_binary : binary.offspringSpan = 2 := by
  refine Nat.dvd_antisymm (offspringSpan_dvd (by simp)) (dvd_offspringSpan_iff.2 fun k hk ↦ ?_)
  by_contra h
  have h0 : k ≠ 0 := by rintro rfl; simp at h
  have h2 : k ≠ 2 := by rintro rfl; simp at h
  simp [h0.symm, h2.symm] at hk

/-- No full binary tree has two vertices, since `2 ≢ 1 (mod 2)`. -/
theorem bgwLaw_binary_vertexCount_two :
    bgwLaw binary {T : LocallyFiniteTree | T.vertexCount = (2 : ℕ)} = 0 := by
  by_contra h
  have := modEq_offspringSpan_of_bgwLaw_vertexCount_ne_zero h
  rw [offspringSpan_binary] at this
  exact absurd this (by decide)

/-- For even `n`, the law conditioned on `n` vertices is the zero measure. -/
theorem sizeConditionedLaw_binary_eq_zero {n : ℕ} (hn : Even n) :
    binary.sizeConditionedLaw n = 0 := by
  refine sizeConditionedLaw_eq_zero_of_not_modEq fun h ↦ ?_
  rw [offspringSpan_binary] at h
  simpa using (h.dvd_iff dvd_rfl).1 hn.two_dvd

theorem bgwLaw_binary_vertexCount_three :
    bgwLaw binary {T : LocallyFiniteTree | T.vertexCount = (3 : ℕ)} = 2⁻¹ * 2⁻¹ * 2⁻¹ := by
  rw [bgwLaw_vertexCount_three]
  simp [pow_two]

/-- The tree conditioned on three vertices is the cherry. -/
example : binary.sizeConditionedLaw 3 {node () [node () [], node () []]} = 1 := by
  have hsize : (node () [node () [], node () []]).size = 3 := by simp
  have hweight : (node () [node () [], node () []]).weight (fun k ↦ binary {k}) =
      2⁻¹ * 2⁻¹ * 2⁻¹ := by simp [mul_assoc]
  rw [sizeConditionedLaw_singleton, ite_eq_left hsize, hweight, ← bgwLaw_vertexCount,
    bgwLaw_binary_vertexCount_three]
  exact ENNReal.div_self (by simp) (by finiteness)

end Binary

/-! ### Offspring numbers `0` and `1` -/

/-- With offspring law `½ δ₀ + ½ δ₁`, every size `n ≥ 1` has probability `2⁻ⁿ`, although the law
charges no `k ≥ 2`. -/
example {n : ℕ} (hn : 1 ≤ n) :
    bgwLaw ((2 : ℝ≥0∞)⁻¹ • dirac 0 + (2 : ℝ≥0∞)⁻¹ • dirac 1)
      {T : LocallyFiniteTree | T.vertexCount = n} = 2⁻¹ ^ n := by
  have : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • dirac 0 + (2 : ℝ≥0∞)⁻¹ • dirac 1 : Measure ℕ) :=
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  rw [bgwLaw_vertexCount_of_forall_two_le _ (fun k hk ↦ ?_) hn]
  · simpa using mul_pow_sub_one (by omega : n ≠ 0) (2⁻¹ : ℝ≥0∞)
  · have h0 : 0 ≠ k := by omega
    have h1 : 1 ≠ k := by omega
    simp [h0, h1]

/-- The span of `½ δ₀ + ½ δ₁` is `1`. -/
example : ((2 : ℝ≥0∞)⁻¹ • dirac 0 + (2 : ℝ≥0∞)⁻¹ • dirac 1 : Measure ℕ).offspringSpan = 1 :=
  Nat.dvd_one.1 (offspringSpan_dvd (by simp))

/-- The point mass at `1` has span `1`, but its BGW tree is infinite: no size `n` has positive
probability, and the hypothesis `ν {0} ≠ 0` of the span condition is needed. -/
example (n : ℕ) : (dirac 1).offspringSpan = 1 ∧
    bgwLaw (dirac 1) {T : LocallyFiniteTree | T.vertexCount = n} = 0 := by
  refine ⟨offspringSpan_dirac 1, ?_⟩
  by_contra h
  obtain ⟨x, hx, hν⟩ := (bgwLaw_vertexCount_ne_zero_iff _).1 h
  have hx' (i : Fin n) : x i = 1 := by
    by_contra hi
    exact hν i (by simp [Ne.symm hi])
  simp [hx'] at hx

/-- The point mass at `0` has the junk span `0`, and its BGW tree has one vertex. -/
example : (dirac 0).offspringSpan = 0 ∧
    bgwLaw (dirac 0) {T : LocallyFiniteTree | T.vertexCount = (1 : ℕ)} = 1 := by
  refine ⟨offspringSpan_dirac 0, ?_⟩
  rw [bgwLaw_vertexCount_of_forall_two_le _ (fun k hk ↦ ?_) le_rfl]
  · simp
  · simp
    omega

/-! ### Kemperman's formula -/

/-- With offspring law `¼ δ₀ + ¼ δ₁ + ½ δ₂`, the tree has three vertices with probability `3/64`,
and three independent offspring numbers add up to `2` with probability `9/64`. -/
example (ν : Measure ℕ) [IsProbabilityMeasure ν] (h0 : ν {0} = 4⁻¹) (h1 : ν {1} = 4⁻¹)
    (h2 : ν {2} = 2⁻¹) :
    bgwLaw ν {T : LocallyFiniteTree | T.vertexCount = (3 : ℕ)} = 3 / 64 ∧
      ν.convolutionPower 3 {2} = 9 / 64 := by
  have h : bgwLaw ν {T : LocallyFiniteTree | T.vertexCount = (3 : ℕ)} = 3 / 64 := by
    rw [bgwLaw_vertexCount_three, h0, h1, h2, ← ENNReal.toReal_eq_toReal_iff' (by finiteness)
      (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp
    norm_num
  refine ⟨h, ?_⟩
  have hK := natCast_mul_bgwLaw_vertexCount ν (n := 3) (by norm_num)
  rw [h] at hK
  rw [← hK, ← mul_div_assoc]
  norm_num

/-- At `n = 0`, no tree has `n` vertices, while the empty sum is `0 = 0 - 1` with probability one:
Kemperman's formula needs `1 ≤ n`. -/
example (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    bgwLaw ν {T : LocallyFiniteTree | T.vertexCount = (0 : ℕ)} = 0 ∧
      ν.convolutionPower 0 {0 - 1} = 1 := by
  refine ⟨by rw [bgwLaw_vertexCount, partitionFunction_zero], by simp⟩

/-! ### Poisson offspring -/

/-- With Poisson offspring of mean `c`, the tree has one vertex with probability `e⁻ᶜ`. -/
example (c : ℝ≥0) :
    bgwLaw (poissonMeasure c) {T : LocallyFiniteTree | T.vertexCount = (1 : ℕ)} =
      ENNReal.ofReal (Real.exp (-c)) := by
  simpa using bgwLaw_poissonMeasure_vertexCount c le_rfl

/-- With Poisson offspring of mean `1`, the tree has three vertices with probability
`3/2 e⁻³`. -/
example :
    bgwLaw (poissonMeasure 1) {T : LocallyFiniteTree | T.vertexCount = (3 : ℕ)} =
      ENNReal.ofReal (3 / 2 * Real.exp (-3)) := by
  rw [bgwLaw_poissonMeasure_vertexCount 1 (by norm_num)]
  congr 1
  norm_num [Nat.factorial]
  ring

/-- With Poisson offspring of mean `1`, the tree conditioned on three vertices is the path with
probability `2/3` and the cherry with probability `1/3`: it is not uniform. -/
example :
    (poissonMeasure 1).sizeConditionedLaw 3 {node () [node () [node () []]]} = 2 / 3 ∧
      (poissonMeasure 1).sizeConditionedLaw 3 {node () [node () [], node () []]} = 1 / 3 := by
  -- with `a = e⁻¹`, the path has weight `a³` and the cherry has weight `a³ / 2`
  set a := ENNReal.ofReal (Real.exp (-1)) with ha
  have ha0 : a ≠ 0 := by simp [ha, Real.exp_pos]
  have ha1 : a ≠ ∞ := ENNReal.ofReal_ne_top
  have h0 : poissonMeasure 1 {0} = a := by simp [poissonMeasure_singleton, ha]
  have h1 : poissonMeasure 1 {1} = a := by simp [poissonMeasure_singleton, ha]
  have h2 : poissonMeasure 1 {2} = a / 2 := by
    simp [poissonMeasure_singleton, ha, ENNReal.ofReal_div_of_pos]
  have hZ : partitionFunction (fun k ↦ poissonMeasure 1 {k}) 3 = a ^ 2 * (a / 2) + a * a ^ 2 := by
    rw [← bgwLaw_vertexCount, bgwLaw_vertexCount_three, h0, h1, h2]
  have hpath : (node () [node () [node () []]]).weight (fun k ↦ poissonMeasure 1 {k}) =
      a * (a * a) := by simp [h0, h1]
  have hcherry : (node () [node () [], node () []]).weight (fun k ↦ poissonMeasure 1 {k}) =
      a / 2 * (a * a) := by simp [h0, h2]
  have ha' : a.toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨ha0, ha1⟩
  have hZ0 : a ^ 2 * (a / 2) + a * a ^ 2 ≠ 0 := by simp [ha0]
  rw [sizeConditionedLaw_singleton, sizeConditionedLaw_singleton, ite_eq_left (by simp),
    ite_eq_left (by simp), hZ, hpath, hcherry]
  constructor <;>
  · rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness), ENNReal.toReal_div,
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp
    field_simp
    norm_num

/-- At `n = 0`, no tree has `n` vertices, while the right side of Borel's law is `1`: Borel's law
needs `1 ≤ n`. -/
example (c : ℝ≥0) :
    bgwLaw (poissonMeasure c) {T : LocallyFiniteTree | T.vertexCount = (0 : ℕ)} = 0 ∧
      ENNReal.ofReal
        (Real.exp (-((0 : ℕ) * c)) * ((0 : ℕ) * c) ^ (0 - 1) / (0 ! : ℕ)) = 1 := by
  refine ⟨by rw [bgwLaw_vertexCount, partitionFunction_zero], by simp⟩

end TauCeti.Examples.GaltonWatsonConditionedTree

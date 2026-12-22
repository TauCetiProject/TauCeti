/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.ConditionedTree

/-!
# Examples: the size of a Bienaymé–Galton–Watson tree

Worked values for the number of vertices `|T|` of the Bienaymé–Galton–Watson (BGW) tree and for the
tree conditioned on its size.

* `ν = ½ δ₀ + ½ δ₂`: the span is `2`, `P(|T| = 2) = 0` and the law conditioned on two vertices is
  zero, `P(|T| = 3) = ⅛`, and the tree conditioned on three vertices is the cherry.
* `ν = δ₁`: the span is `1` but no finite size has positive probability, so the hypothesis
  `ν {0} ≠ 0` of `MeasureTheory.Measure.eventually_bgwLaw_vertexCount_ne_zero` is needed.
* `ν = ½ δ₀ + ½ δ₁`: the span is `1` and `P(|T| = n) = 2⁻ⁿ` for `n ≥ 1`. More generally, if
  `ν {k} = 0` for `k ≥ 2`, then `P(|T| = n) = ν {0} ν {1}ⁿ⁻¹`.
* `ν = δ₀`: the span is the junk value `0` and `P(|T| = 1) = 1`.
* `ν = ¼ δ₀ + ¼ δ₁ + ½ δ₂`: `P(|T| = 3) = 3/64`, in accordance with Kemperman's formula.
* At `n = 0` Kemperman's formula fails: the left side is `0` and the right side is `1`.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), p. 6 and Corollary 14.6, p. 64.
-/

public section

open MeasureTheory Measure ProbabilityTheory TauCeti TauCeti.PlaneTree
open scoped ENNReal

namespace TauCeti.Examples.GaltonWatsonConditionedTree

/-- `n P(|T| = n)` as a finite sum over the words of `n` numbers adding up to `n - 1`. -/
private theorem natCast_mul_bgwLaw_vertexCount_eq_sum (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ≥0∞) * bgwLaw ν {T : LocallyFiniteTree | T.vertexCount = n} =
      ∑ x ∈ Finset.finAntidiagonal n (n - 1), ∏ i, ν {x i} := by
  have hset : {x : Fin n → ℕ | ∑ i, x i + 1 = n} = Finset.finAntidiagonal n (n - 1) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_finAntidiagonal]
    omega
  rw [bgwLaw_vertexCount, natCast_mul_partitionFunction_eq_pi, hset, ← sum_measure_singleton]
  simp only [pi_singleton]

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

/-- The offspring law `½ δ₀ + ½ δ₂`. -/
noncomputable abbrev binary : Measure ℕ := (2 : ℝ≥0∞)⁻¹ • dirac 0 + (2 : ℝ≥0∞)⁻¹ • dirac 2

instance : IsProbabilityMeasure binary := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩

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

/-- The law conditioned on two vertices is the zero measure. -/
example : binary.sizeConditionedLaw 2 = 0 := by
  rw [sizeConditionedLaw_def, simplyGeneratedLaw_eq_zero_iff, ← bgwLaw_vertexCount]
  exact .inl bgwLaw_binary_vertexCount_two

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

/-- When `ν` charges no `k ≥ 2`, the only tree with `n ≥ 1` vertices that can have positive
probability is the path, and `P(|T| = n) = ν {0} * ν {1} ^ (n - 1)`. -/
theorem bgwLaw_vertexCount_of_forall_two_le (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν : ∀ k, 2 ≤ k → ν {k} = 0) {n : ℕ} (hn : 1 ≤ n) :
    bgwLaw ν {T : LocallyFiniteTree | T.vertexCount = n} = ν {0} * ν {1} ^ (n - 1) := by
  refine (ENNReal.mul_right_inj (a := (n : ℝ≥0∞)) (by simp; omega) (by simp)).1 ?_
  -- The words of numbers `0` and `1` adding up to `n - 1` have exactly one zero, at `i`.
  let word (i : Fin n) : Fin n → ℕ := Function.update 1 i 0
  have hword : Function.Injective word := fun i j hij ↦ by
    by_contra h
    simpa [word, h] using congrFun hij i
  have hprod (i : Fin n) : ∏ j, ν {word i j} = ν {0} * ν {1} ^ (n - 1) := by
    rw [Fintype.prod_eq_mul_prod_compl i, Finset.prod_congr rfl (g := fun _ ↦ ν {1})]
    · simp [word, Finset.card_compl]
    · intro j hj
      simp [word, Function.update_of_ne (by simpa using hj : j ≠ i)]
  have hsum (i : Fin n) : ∑ j, word i j = n - 1 := by
    simp [word, Finset.sum_update_of_mem, Finset.card_sdiff]
  rw [natCast_mul_bgwLaw_vertexCount_eq_sum ν hn,
    ← Finset.sum_subset (s₁ := Finset.univ.image word), Finset.sum_image hword.injOn]
  · simp [hprod]
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    simp [hsum]
  · intro x hx hx'
    rw [Finset.mem_finAntidiagonal] at hx
    by_contra hne
    have hle (i : Fin n) : x i ≤ 1 := by
      by_contra hi
      exact hne (Finset.prod_eq_zero (Finset.mem_univ i) (hν _ (by omega)))
    obtain ⟨i, hi⟩ : ∃ i, x i = 0 := by
      by_contra! h
      have hx1 (i : Fin n) : x i = 1 := le_antisymm (hle i) (Nat.one_le_iff_ne_zero.2 (h i))
      simp [hx1] at hx
      omega
    have hrest : ∑ j ∈ Finset.univ.erase i, x j = ∑ j ∈ Finset.univ.erase i, 1 := by
      rw [Finset.sum_erase _ hi, hx]
      simp
    have hone := (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hle j).1 hrest
    refine hx' (Finset.mem_image.2 ⟨i, Finset.mem_univ i, funext fun j ↦ ?_⟩)
    rcases eq_or_ne j i with rfl | hj
    · simp [word, hi]
    · simp [word, hj, hone j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)]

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

end TauCeti.Examples.GaltonWatsonConditionedTree

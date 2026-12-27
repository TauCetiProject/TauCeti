/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.TriangleCount
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Probability.Approximation.Poisson.IncreasingCoupling
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.AddEdges
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Clique
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Poisson approximation of the triangle count of `G(n, p)`

Let `T` be the number of triangles of the binomial random graph `G(V, p)` on `n` vertices, and let
`λ = C(n, 3) p³` be its mean. For every `n` and `p`, the law of `T` is within

  `2 (1 - e^(-λ)) (p³ + 3 (n - 3) p² (1 - p))`

of the Poisson law with mean `λ` in total variation. For `p = c / n` the bound is of order
`1 / n`.

The count is the number of occurrences in the family of the indicators that a three-element set
`α` of vertices is a triangle. Given that `α` is a triangle, the graph has the law of `G(V, p)`
with the edges of `α` added, and adding edges destroys no triangle. So the family has the
increasing couplings that `TauCeti.Probability.tvDist_le_of_increasingCoupling` asks for, and
that theorem bounds the distance by `2 (1 - e^(-λ)) / λ · (Var T - λ + 2 λ p³)`. The variance of
`T` (`SimpleGraph.variance_triangleCount`) turns the last factor into
`λ (p³ + 3 (n - 3) p² (1 - p))`.

Total variation is Mathlib's `MeasureTheory.tvDist`, which on probability measures takes values in
`[0, 2]`, twice the total variation distance of Ross's survey.

## Main results

* `TauCeti.Probability.tvDist_triangleCount_le`: the Poisson approximation;
* `TauCeti.Probability.abs_binomialRandom_real_setOf_cliqueFree_three_sub_exp_le`: the
  probability that `G(V, p)` has no triangle is within half the bound of `e^(-λ)`.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293,
  Theorem 4.15, p. 48, after A. D. Barbour, L. Holst and S. Janson, *Poisson approximation*
  (1992). There the bound is stated for copies of a general subgraph, in terms of the variance of
  the count and with the factor `min(1, 1 / λ)` in place of `(1 - e^(-λ)) / λ`.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval Finset SimpleGraph
open scoped NNReal

namespace TauCeti.Probability

variable {V : Type*} [Fintype V] (p : I)

open Classical in
/-- The family of indicators that a three-element set of vertices is a triangle. -/
private noncomputable def triangles (G : SimpleGraph V)
    (α : (univ : Finset V).powersetCard 3) : Bool :=
  decide (G.IsClique (α.val : Set V))

/-- The number of occurrences in the family of triangle indicators is the triangle count. -/
private theorem occurrences_triangles (G : SimpleGraph V) :
    occurrences (triangles G) = G.triangleCount := by
  classical
  have h := G.triangleCount_eq_sum_indicator (R := ℕ)
  rw [Nat.cast_id, ← sum_coe_sort] at h
  rw [h, occurrences_eq_sum_toNat]
  refine sum_congr rfl fun α _ ↦ ?_
  by_cases hα : G.IsClique (α.val : Set V) <;> simp [triangles, hα]

/-- The law of the triangle count is the law of the number of occurrences in the family of
triangle indicators. -/
private theorem map_triangles_map_occurrences :
    (G(V, p).map triangles).map occurrences = G(V, p).map triangleCount := by
  rw [Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  exact congrArg G(V, p).map (funext occurrences_triangles)

/-- A three-element set of vertices is a triangle with probability `p³`. -/
private theorem map_triangles_real (α : (univ : Finset V).powersetCard 3) :
    (G(V, p).map triangles).real {x | x α = true} = (p : ℝ) ^ 3 := by
  have hα := (mem_powersetCard.1 α.property).2
  rw [map_measureReal_apply (measurable_of_finite _) .of_discrete]
  simp [triangles, hα]

/-- The mean number of occurrences in the family of triangle indicators is `C(n, 3) p³`. -/
private theorem coe_intensity_map_triangles :
    (intensity (G(V, p).map triangles) : ℝ) = (Fintype.card V).choose 3 * (p : ℝ) ^ 3 := by
  simp [coe_intensity, map_triangles_real]

/-- For every three-element set `α` that is a triangle with positive probability, the family of
triangle indicators has an increasing coupling with its law given that `α` is a triangle. -/
private theorem exists_isCoupling_triangles {α : (univ : Finset V).powersetCard 3}
    (hα : G(V, p).map triangles {x | x α = true} ≠ 0) :
    ∃ γ : Measure (((univ : Finset V).powersetCard 3 → Bool) ×
        ((univ : Finset V).powersetCard 3 → Bool)),
      IsCoupling γ (G(V, p).map triangles) ((G(V, p).map triangles)[|{x | x α = true}]) ∧
        ∀ᵐ z ∂γ, ∀ β, z.1 β ≤ z.2 β := by
  classical
  refine exists_isCoupling_map_cond_ae_le_binomialRandom p
    (A := fun β ↦ ({e ∈ β.val.sym2 | ¬e.IsDiag} : Finset (Sym2 V))) (fun G β ↦ ?_) hα
  simp [triangles, isClique_iff_filter_sym2_subset_edgeSet]

/-- **Poisson approximation of the triangle count of `G(n, p)`.** Let `T` be the number of
triangles of `G(V, p)` on `n` vertices, and let `λ = C(n, 3) p³`, the mean of `T`
(`SimpleGraph.integral_triangleCount`). Then the law of `T` is within
`2 (1 - e^(-λ)) (p³ + 3 (n - 3) p² (1 - p))` of the Poisson law with mean `λ`, in
`MeasureTheory.tvDist`, which on laws on `ℕ` is `∑ₖ |μ{k} - ν{k}|`. -/
theorem tvDist_triangleCount_le {lam : ℝ≥0}
    (hlam : (lam : ℝ) = (Fintype.card V).choose 3 * (p : ℝ) ^ 3) :
    tvDist (G(V, p).map triangleCount) (poissonMeasure lam) ≤
      2 * (1 - Real.exp (-lam)) *
        ((p : ℝ) ^ 3 + 3 * ((Fintype.card V : ℝ) - 3) * (p : ℝ) ^ 2 * (1 - p)) := by
  have hint : intensity (G(V, p).map triangles) = lam :=
    NNReal.eq ((coe_intensity_map_triangles p).trans hlam.symm)
  have hvar : variance (fun x ↦ (occurrences x : ℝ)) (G(V, p).map triangles) =
      Var[fun G ↦ (G.triangleCount : ℝ); G(V, p)] := by
    rw [variance_map .of_discrete (measurable_of_finite _).aemeasurable]
    simp only [Function.comp_def, occurrences_triangles]
  have key := tvDist_le_of_increasingCoupling (G(V, p).map triangles) fun α hα ↦ by
    obtain ⟨γ, hγ, hle⟩ := exists_isCoupling_triangles p hα
    exact ⟨γ, hγ, hle.mono fun _ h β _ ↦ h β⟩
  rw [map_triangles_map_occurrences, hint, hvar, variance_triangleCount, ← hlam] at key
  simp only [map_triangles_real, sum_const, card_univ, Fintype.card_coe, card_powersetCard,
    nsmul_eq_mul] at key
  refine key.trans_eq ?_
  rcases eq_or_ne (lam : ℝ) 0 with h0 | h0
  · simp [h0]
  · have hsq : ((Fintype.card V).choose 3 : ℝ) * ((p : ℝ) ^ 3) ^ 2 = lam * (p : ℝ) ^ 3 := by
      rw [hlam]
      ring
    rw [hsq]
    field_simp
    ring

/-- **The probability of no triangle.** With `λ = C(n, 3) p³`, the probability that `G(V, p)` on
`n` vertices is triangle-free is within `(1 - e^(-λ)) (p³ + 3 (n - 3) p² (1 - p))` of `e^(-λ)`. -/
theorem abs_binomialRandom_real_setOf_cliqueFree_three_sub_exp_le {lam : ℝ≥0}
    (hlam : (lam : ℝ) = (Fintype.card V).choose 3 * (p : ℝ) ^ 3) :
    |G(V, p).real {G | G.CliqueFree 3} - Real.exp (-lam)| ≤
      (1 - Real.exp (-lam)) *
        ((p : ℝ) ^ 3 + 3 * ((Fintype.card V : ℝ) - 3) * (p : ℝ) ^ 2 * (1 - p)) := by
  have h := abs_measureReal_sub_le_tvDist_div_two
    (μ := G(V, p).map triangleCount) (ν := poissonMeasure lam) (by simp) {0}
  rw [map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton 0),
    poissonMeasure_real_singleton_zero] at h
  simp only [Set.preimage, Set.mem_singleton_iff, triangleCount_eq_zero_iff] at h
  refine h.trans ?_
  linarith [tvDist_triangleCount_le p hlam]

end TauCeti.Probability

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Combinatorics.SimpleGraph.Clique.Triangle.Count
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Probability.Approximation.Poisson.IncreasingCoupling
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.AddEdges
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Clique
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.TriangleCount

/-!
# Poisson approximation of the triangle count of `G(n, p)`

Let `T` be the number of triangles of the binomial random graph `G(V, p)` on `n` vertices and
`λ = C(n, 3) p³` its mean. Then the law of `T` is within

  `2 (1 - e^(-λ)) (p³ + 3 (n - 3) p² (1 - p))`

of the Poisson law `Po(λ)` in total variation, for every `n` and every `p`. For `p = c / n` the
bound is of order `1 / n`, which quantifies the Poisson limit of the triangle count of sparse
random graphs.

Total variation is Mathlib's `MeasureTheory.tvDist`, which on probability measures takes values in
`[0, 2]`, twice the total variation distance of Ross's survey; hence the factor `2`.

The count is the number of occurrences of the family of indicators `Y_α`, indexed by the
three-element sets `α` of vertices, that `α` is a triangle. Given that `α` is a triangle, the
binomial random graph has the law of the graph obtained by adding the three edges of `α`
(`SimpleGraph.binomialRandom_cond_setOf_subset_edgeSet`), and adding edges makes no triangle
indicator decrease. So the indicators admit the increasing couplings of
`TauCeti.Probability.tvDist_le_of_increasingCoupling`, which bounds the distance by
`2 (1 - e^(-λ)) / λ · (Var T - λ + 2 ∑ p_α²)`. With `p_α = p³` and the variance
`SimpleGraph.variance_triangleCount`, the last factor is `λ (p³ + 3 (n - 3) p² (1 - p))`.

## Main results

* `TauCeti.Probability.tvDist_triangleCount_le`: the Poisson approximation of the triangle count.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293,
  Theorem 4.15, p. 48, stated there with `min(1, 1/λ)` in place of `(1 - e^(-λ)) / λ` and for
  half the distance.
* A. D. Barbour, L. Holst and S. Janson, *Poisson approximation*, Oxford University Press, 1992.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval Finset SimpleGraph
open scoped NNReal

namespace TauCeti.Probability

variable {V : Type*} [Fintype V] (p : I)

/-- The three-element sets of vertices, the index type of the triangle indicators. -/
private abbrev Triple (V : Type*) [Fintype V] : Type _ :=
  ↥((univ : Finset V).powersetCard 3)

open Classical in
/-- The family of triangle indicators of a graph: whether each three-element set of vertices is a
clique. -/
private noncomputable def triangleIndicators (G : SimpleGraph V) (α : Triple V) : Bool :=
  decide (G.IsClique (α.val : Set V))

private theorem triangleIndicators_eq_true {G : SimpleGraph V} {α : Triple V} :
    triangleIndicators G α = true ↔ G.IsClique (α.val : Set V) := by
  simp [triangleIndicators]

/-- The number of occurrences of the triangle indicators is the triangle count. -/
private theorem occurrences_triangleIndicators (G : SimpleGraph V) :
    occurrences (triangleIndicators G) = G.triangleCount := by
  rw [occurrences_eq_sum_toNat, ← Nat.cast_id G.triangleCount,
    triangleCount_eq_sum_indicator (R := ℕ), ← sum_coe_sort (univ.powersetCard 3)]
  refine sum_congr rfl fun α _ ↦ ?_
  by_cases h : G.IsClique (α.val : Set V) <;> simp [triangleIndicators, h]

/-- The joint law of the triangle indicators of `G(V, p)`. -/
private noncomputable abbrev triangleLaw : Measure (Triple V → Bool) :=
  G(V, p).map triangleIndicators

private theorem measurable_triangleIndicators :
    Measurable (triangleIndicators : SimpleGraph V → Triple V → Bool) :=
  .of_discrete

/-- Each triangle indicator is `true` with probability `p³`. -/
private theorem triangleLaw_real_setOf_eq_true (α : Triple V) :
    (triangleLaw p).real {x | x α = true} = (p : ℝ) ^ 3 := by
  rw [map_measureReal_apply measurable_triangleIndicators .of_discrete]
  have hpre : triangleIndicators ⁻¹' {x : Triple V → Bool | x α = true} =
      {G : SimpleGraph V | G.IsClique (α.val : Set V)} :=
    Set.ext fun G ↦ triangleIndicators_eq_true
  rw [hpre, binomialRandom_real_setOf_isClique, (mem_powersetCard.1 α.property).2]
  rfl

/-- The intensity of the triangle indicators is the mean `C(n, 3) p³` of the triangle count. -/
private theorem intensity_triangleLaw :
    intensity (triangleLaw (V := V) p) =
      ((Fintype.card V).choose 3 : ℝ≥0) * unitInterval.toNNReal p ^ 3 := by
  refine NNReal.coe_injective ?_
  rw [coe_intensity]
  simp [triangleLaw_real_setOf_eq_true, card_powersetCard]

/-- The triangle indicators of `G(V, p)` admit increasing couplings: adding the edges of a
three-element set `α` turns `G(V, p)` into its conditioning on `α` being a triangle, and makes no
triangle indicator decrease. -/
private theorem exists_isCoupling_triangleLaw_cond (α : Triple V)
    (hα : triangleLaw p {x | x α = true} ≠ 0) :
    ∃ γ : Measure ((Triple V → Bool) × (Triple V → Bool)),
      TauCeti.IsCoupling γ (triangleLaw p) ((triangleLaw p)[|{x | x α = true}]) ∧
        ∀ᵐ z ∂γ, ∀ β, β ≠ α → z.1 β ≤ z.2 β := by
  classical
  obtain ⟨γ, hγ, hle⟩ := exists_isCoupling_map_cond_ae_le_binomialRandom p
    (A := fun β : Triple V ↦ (({e ∈ β.val.sym2 | ¬e.IsDiag} : Finset (Sym2 V)) : Set (Sym2 V)))
    (fun G β ↦ triangleIndicators_eq_true.trans isClique_iff_filter_sym2_subset_edgeSet) hα
  exact ⟨γ, hγ, hle.mono fun z hz β _ ↦ hz β⟩

/-- **Poisson approximation of the triangle count.** For every finite vertex type with `n`
elements and every `p`, with `λ = C(n, 3) p³` the mean number of triangles of `G(V, p)`, the law
of the triangle count is within `2 (1 - e^(-λ)) (p³ + 3 (n - 3) p² (1 - p))` of the Poisson law
`Po(λ)` in total variation. -/
theorem tvDist_triangleCount_le :
    tvDist (G(V, p).map triangleCount)
        (poissonMeasure (((Fintype.card V).choose 3 : ℝ≥0) * unitInterval.toNNReal p ^ 3)) ≤
      2 * (1 - Real.exp (-(((Fintype.card V).choose 3 : ℝ) * (p : ℝ) ^ 3))) *
        ((p : ℝ) ^ 3 + 3 * ((Fintype.card V : ℝ) - 3) * (p : ℝ) ^ 2 * (1 - p)) := by
  have hT := measurable_triangleIndicators (V := V)
  have h := tvDist_le_of_increasingCoupling (triangleLaw (V := V) p)
    (exists_isCoupling_triangleLaw_cond p)
  -- The law of the number of occurrences is the law of the triangle count.
  have hmap : (triangleLaw (V := V) p).map occurrences = G(V, p).map triangleCount := by
    rw [Measure.map_map .of_discrete hT]
    exact congrArg (G(V, p).map ·) (funext occurrences_triangleIndicators)
  have hvar : variance (fun x ↦ (occurrences x : ℝ)) (triangleLaw (V := V) p) =
      Var[fun G ↦ (G.triangleCount : ℝ); G(V, p)] := by
    rw [variance_map .of_discrete hT.aemeasurable]
    exact congrArg (variance · _) (funext fun G ↦ by simp [occurrences_triangleIndicators])
  rw [hmap, intensity_triangleLaw, hvar, variance_triangleCount] at h
  simp only [triangleLaw_real_setOf_eq_true, sum_const, card_univ, Fintype.card_coe,
    card_powersetCard, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow,
    coe_toNNReal] at h
  refine h.trans_eq ?_
  -- `Var T - λ + 2 ∑ p_α² = λ (p³ + 3 (n - 3) p² (1 - p))`, and the factor `λ` cancels.
  set lam : ℝ := ((Fintype.card V).choose 3 : ℝ) * (p : ℝ) ^ 3
  rcases eq_or_ne lam 0 with hlam | hlam
  · simp [lam, hlam]
  · field_simp
    ring

end TauCeti.Probability

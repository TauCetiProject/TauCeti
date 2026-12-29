/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.TriangleCount
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecialFunctions.Choose
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Data.Nat.Choose.Bounds
import TauCeti.Probability.Approximation.Poisson.IncreasingCoupling
import TauCeti.Probability.Approximation.Poisson.Zero
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.AddEdges
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Clique
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.TotalVariation

/-!
# Poisson approximation of the triangle count of `G(n, p)`

Let `T` be the number of triangles of the binomial random graph `G(V, p)` on `n` vertices, and let
`λ = C(n, 3) p³` be its mean. For every `n` and `p`, the law of `T` is within

  `2 (1 - e^(-λ)) (p³ + 3 (n - 3) p² (1 - p))`

of the Poisson law with mean `λ` in total variation.

At the threshold `p = c / n` this gives a Poisson limit with a rate. The bound is at most `6 n p²`,
and `λ` differs from `(n p)³ / 6` by at most `n² p³ / 2`. So the law of `T` is within
`c² (c + 6) / n` of the Poisson law with mean `c³ / 6`, and it converges to this law whenever
`n → ∞` and `n p → c`. In that case `n` times the first bound tends to `6 c² (1 - e^(-c³ / 6))`, so
that bound is of order `1 / n`.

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
  probability that `G(V, p)` has no triangle is within half the bound of `e^(-λ)`;
* `TauCeti.Probability.tendsto_natCast_mul_two_mul_one_sub_exp_mul_pow_three_add`: the order of the
  bound when `n p → c`, for real sequences `p` and natural sequences `n`;
* `TauCeti.Probability.tvDist_triangleCount_le_div` and
  `TauCeti.Probability.abs_binomialRandom_real_setOf_cliqueFree_three_sub_exp_le_div`: the explicit
  bounds at `p = c / n`, with the limiting mean `c³ / 6`;
* `TauCeti.Probability.tendsto_tvDist_triangleCount`,
  `TauCeti.Probability.tendsto_binomialRandom_real_setOf_triangleCount_eq` and
  `TauCeti.Probability.tendsto_binomialRandom_real_setOf_cliqueFree_three`: the Poisson limit, in
  total variation, for point masses, and for the probability of no triangle.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293,
  Theorem 4.15, p. 48, after A. D. Barbour, L. Holst and S. Janson, *Poisson approximation*
  (1992). There the bound is stated for copies of a general subgraph, in terms of the variance of
  the count and with the factor `min(1, 1 / λ)` in place of `(1 - e^(-λ)) / λ`.
* P. Erdős and A. Rényi, *On the evolution of random graphs*, Publ. Math. Inst. Hung. Acad. Sci. 5
  (1960), 17–61, Theorem 3a, for the Poisson limit at the threshold, in the model with a fixed
  number of edges.
-/

public section

open Filter MeasureTheory ProbabilityTheory unitInterval Finset SimpleGraph
open scoped NNReal Topology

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

/-! ### The threshold `p = c / n` -/

/-- The bound of `tvDist_triangleCount_le` is at most `6 n p²`. So the triangle count of `G(V, p)`
is close to the Poisson law of the same mean as long as `n p²` is small. -/
theorem tvDist_triangleCount_le_six_mul {lam : ℝ≥0}
    (hlam : (lam : ℝ) = (Fintype.card V).choose 3 * (p : ℝ) ^ 3) :
    tvDist (G(V, p).map triangleCount) (poissonMeasure lam) ≤ 6 * Fintype.card V * (p : ℝ) ^ 2 := by
  refine (tvDist_triangleCount_le p hlam).trans ?_
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · simp [show (lam : ℝ) = 0 by simp [hlam, hn], hn]
  have hn' : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hp₀ : 0 ≤ (p : ℝ) := nonneg p
  have hp₁ : (p : ℝ) ≤ 1 := le_one p
  have hle : (p : ℝ) ^ 3 + 3 * ((Fintype.card V : ℝ) - 3) * (p : ℝ) ^ 2 * (1 - p) ≤
      3 * Fintype.card V * (p : ℝ) ^ 2 := by
    -- the difference is `p² (9 - 10 p + 3 n p)`
    nlinarith [mul_nonneg (sq_nonneg (p : ℝ))
      (by nlinarith : 0 ≤ 9 - 10 * (p : ℝ) + 3 * Fintype.card V * p)]
  have he₀ : 0 ≤ 1 - Real.exp (-lam) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by simp))
  have he₁ : 1 - Real.exp (-lam) ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  calc 2 * (1 - Real.exp (-lam)) *
        ((p : ℝ) ^ 3 + 3 * ((Fintype.card V : ℝ) - 3) * (p : ℝ) ^ 2 * (1 - p))
      ≤ 2 * (1 - Real.exp (-lam)) * (3 * Fintype.card V * (p : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hle (mul_nonneg zero_le_two he₀)
    _ ≤ 2 * 1 * (3 * Fintype.card V * (p : ℝ) ^ 2) := by gcongr
    _ = 6 * Fintype.card V * (p : ℝ) ^ 2 := by ring

/-- **The Poisson approximation bound at the threshold is of order `1 / n`.** For the number `T` of
triangles of `G(n, p)`, with mean `λ = C(n, 3) p³`, the quantity
`2 (1 - e^(-λ)) (p³ + 3 (n - 3) p² (1 - p))` is the bound of
`TauCeti.Probability.tvDist_triangleCount_le` for the distance to the Poisson law of mean `λ`. If
`n → ∞` and `n p → c`, its product with `n` tends to `6 c² (1 - e^(-c³ / 6))`. This is a statement
about numbers only, for `n i : ℕ` and `p i : ℝ`. -/
theorem tendsto_natCast_mul_two_mul_one_sub_exp_mul_pow_three_add {ι : Type*} {l : Filter ι}
    {n : ι → ℕ} {p : ι → ℝ} {c : ℝ} (hn : Tendsto n l atTop)
    (h : Tendsto (fun i ↦ (n i : ℝ) * p i) l (𝓝 c)) :
    Tendsto (fun i ↦ (n i : ℝ) * (2 * (1 - Real.exp (-((n i).choose 3 * p i ^ 3))) *
        (p i ^ 3 + 3 * ((n i : ℝ) - 3) * p i ^ 2 * (1 - p i)))) l
      (𝓝 (6 * c ^ 2 * (1 - Real.exp (-(c ^ 3 / 6))))) := by
  have hp : Tendsto p l (𝓝 0) := tendsto_zero_of_isBoundedUnder_smul_of_tendsto_cobounded
    (f := fun i ↦ (n i : ℝ)) h.norm.isBoundedUnder_le (tendsto_natCast_atTop_cobounded.comp hn)
  have hμ := tendsto_choose_mul_pow_of_tendsto_mul hn h 3
  -- `n (p³ + 3 (n - 3) p² (1 - p)) = n p · p² + 3 n p (n p - 3 p) (1 - p)`
  have hlim := (((hμ.neg.rexp).const_sub 1).const_mul 2).mul ((h.mul (hp.pow 2)).add
    (((h.const_mul 3).mul (h.sub (hp.const_mul 3))).mul (hp.const_sub 1)))
  refine (hlim.congr fun i ↦ by ring).trans_eq ?_
  norm_num [Nat.factorial]
  ring

/-- **Poisson approximation of the triangle count at `p = c / n`.** On `n` vertices, if `n p = c`,
the law of the triangle count of `G(V, p)` is within `c² (c + 6) / n` of the Poisson law with mean
`c³ / 6`, which does not depend on `n`. -/
theorem tvDist_triangleCount_le_div {c : ℝ} (hc : Fintype.card V * (p : ℝ) = c) {lam : ℝ≥0}
    (hlam : (lam : ℝ) = c ^ 3 / 6) :
    tvDist (G(V, p).map triangleCount) (poissonMeasure lam) ≤
      c ^ 2 * (c + 6) / Fintype.card V := by
  have hp₀ : 0 ≤ (p : ℝ) := nonneg p
  -- Compare with the Poisson law of mean `r = C(n, 3) p³`, the mean of the count.
  obtain ⟨r, hrcoe⟩ : ∃ r : ℝ≥0, (r : ℝ) = (Fintype.card V).choose 3 * (p : ℝ) ^ 3 :=
    ⟨⟨_, by positivity⟩, rfl⟩
  have hr : |(r : ℝ) - lam| ≤ (Fintype.card V : ℝ) ^ 2 * (p : ℝ) ^ 3 / 2 := by
    have h := Nat.abs_choose_succ_sub_pow_div_factorial_le (α := ℝ) (Fintype.card V) 2
    norm_num [Nat.factorial] at h
    calc |(r : ℝ) - lam|
        = |((Fintype.card V).choose 3 : ℝ) - (Fintype.card V : ℝ) ^ 3 / 6| * (p : ℝ) ^ 3 := by
          rw [← abs_of_nonneg (pow_nonneg hp₀ 3), ← abs_mul, hrcoe, hlam, ← hc]
          congr 1
          ring
      _ ≤ 3 * (Fintype.card V : ℝ) ^ 2 / 6 * (p : ℝ) ^ 3 := by gcongr
      _ = (Fintype.card V : ℝ) ^ 2 * (p : ℝ) ^ 3 / 2 := by ring
  calc tvDist (G(V, p).map triangleCount) (poissonMeasure lam)
      ≤ tvDist (G(V, p).map triangleCount) (poissonMeasure r) +
          tvDist (poissonMeasure r) (poissonMeasure lam) := tvDist_triangle ..
    _ ≤ 6 * Fintype.card V * (p : ℝ) ^ 2 + 2 * (1 - Real.exp (-|(r : ℝ) - lam|)) :=
        add_le_add (tvDist_triangleCount_le_six_mul p hrcoe) (tvDist_poissonMeasure_le r lam)
    _ ≤ 6 * Fintype.card V * (p : ℝ) ^ 2 + (Fintype.card V : ℝ) ^ 2 * (p : ℝ) ^ 3 := by
        linarith [Real.one_sub_le_exp_neg |(r : ℝ) - lam|]
    _ = c ^ 2 * (c + 6) / Fintype.card V := by
        rw [← hc]
        rcases eq_or_ne (Fintype.card V : ℝ) 0 with hn | hn
        · simp [hn]
        · field_simp
          ring

/-- **The probability of no triangle at `p = c / n`.** On `n` vertices, if `n p = c`, the
probability that `G(V, p)` is triangle-free is within `c² (c + 6) / (2 n)` of `e^(-c³ / 6)`. -/
theorem abs_binomialRandom_real_setOf_cliqueFree_three_sub_exp_le_div {c : ℝ}
    (hc : Fintype.card V * (p : ℝ) = c) :
    |G(V, p).real {G | G.CliqueFree 3} - Real.exp (-(c ^ 3 / 6))| ≤
      c ^ 2 * (c + 6) / (2 * Fintype.card V) := by
  have hc₀ : 0 ≤ c := hc ▸ mul_nonneg (Nat.cast_nonneg _) (nonneg p)
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ≥0, (lam : ℝ) = c ^ 3 / 6 := ⟨⟨_, by positivity⟩, rfl⟩
  have h := abs_measureReal_eq_zero_sub_exp_le_tvDist_div_two (P := G(V, p)) (W := triangleCount)
    (measurable_of_finite _).aemeasurable lam
  simp only [triangleCount_eq_zero_iff, hlam] at h
  refine h.trans ((div_le_div_of_nonneg_right (tvDist_triangleCount_le_div p hc hlam)
    zero_le_two).trans_eq ?_)
  rw [div_div, mul_comm 2]

section Limit

variable {ι : Type*} {l : Filter ι} {V : ι → Type*} [∀ i, Fintype (V i)] {p : ι → I} {c : ℝ}

/-- **The Poisson limit of the triangle count at `p = c / n`**, in total variation. If `n → ∞` and
`n p → c`, the law of the triangle count of `G(V, p)` on `n` vertices converges to the Poisson law
with mean `c³ / 6`. -/
theorem tendsto_tvDist_triangleCount (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i) l (𝓝 c)) {lam : ℝ≥0}
    (hlam : (lam : ℝ) = c ^ 3 / 6) :
    Tendsto (fun i ↦ tvDist (G(V i, p i).map triangleCount) (poissonMeasure lam)) l (𝓝 0) := by
  -- Compare with the Poisson law of mean `r = (n p)³ / 6`, which tends to `c³ / 6`.
  let r : ι → ℝ≥0 := fun i ↦ Real.toNNReal ((Fintype.card (V i) * (p i : ℝ)) ^ 3 / 6)
  have hrcoe (i) : (r i : ℝ) = (Fintype.card (V i) * (p i : ℝ)) ^ 3 / 6 :=
    Real.coe_toNNReal _ (by have := nonneg (p i); positivity)
  have hr : Tendsto (fun i ↦ 2 * (1 - Real.exp (-|(r i : ℝ) - lam|))) l (𝓝 0) := by
    have := ((((h.pow 3).div_const 6).sub_const (c ^ 3 / 6)).abs.neg.rexp.const_sub 1).const_mul 2
    simpa [hrcoe, hlam] using this
  have hbound := ((h.pow 2).mul (h.add_const 6)).div_atTop (tendsto_natCast_atTop_atTop.comp hV)
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun i ↦ ?_) (by simpa using hbound.add hr)
  exact (tvDist_triangle _ (poissonMeasure (r i)) _).trans
    (add_le_add (tvDist_triangleCount_le_div (p i) rfl (hrcoe i)) (tvDist_poissonMeasure_le _ _))

/-- **The Poisson limit of the triangle count at `p = c / n`**, for point masses. If `n → ∞` and
`n p → c`, the probability that `G(V, p)` on `n` vertices has exactly `k` triangles tends to
`e^(-c³ / 6) (c³ / 6)^k / k!`. -/
theorem tendsto_binomialRandom_real_setOf_triangleCount_eq
    (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i) l (𝓝 c)) (k : ℕ) :
    Tendsto (fun i ↦ G(V i, p i).real {G | G.triangleCount = k}) l
      (𝓝 (Real.exp (-(c ^ 3 / 6)) * (c ^ 3 / 6) ^ k / k.factorial)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hc : 0 ≤ c := ge_of_tendsto' h fun i ↦ mul_nonneg (Nat.cast_nonneg _) (nonneg (p i))
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ≥0, (lam : ℝ) = c ^ 3 / 6 := ⟨⟨_, by positivity⟩, rfl⟩
  have hlim := (tendsto_tvDist_triangleCount hV h hlam).div_const 2
  rw [zero_div] at hlim
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ ?_) hlim
  have hk := abs_measureReal_sub_le_tvDist_div_two (μ := G(V i, p i).map triangleCount)
    (ν := poissonMeasure lam) (by simp) {k}
  rwa [map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton k),
    poissonMeasure_real_singleton, hlam, ← Real.dist_eq] at hk

/-- **The limiting probability of no triangle at `p = c / n`.** If `n → ∞` and `n p → c`, the
probability that `G(V, p)` on `n` vertices is triangle-free tends to `e^(-c³ / 6)`. -/
theorem tendsto_binomialRandom_real_setOf_cliqueFree_three
    (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i) l (𝓝 c)) :
    Tendsto (fun i ↦ G(V i, p i).real {G | G.CliqueFree 3}) l
      (𝓝 (Real.exp (-(c ^ 3 / 6)))) := by
  simpa [triangleCount_eq_zero_iff] using tendsto_binomialRandom_real_setOf_triangleCount_eq hV h 0

end Limit

end TauCeti.Probability

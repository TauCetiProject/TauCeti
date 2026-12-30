/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.IsolatedCount
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Algebra.Order.Field.Power
import TauCeti.Analysis.SpecialFunctions.Exp.BinomialApproximation
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Real
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.IsolatedCount
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.LeafCount
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.NeighborSet
import TauCeti.Probability.Distributions.Gaussian.Stein.SizeBias
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Moments.Covariance.Sum

/-!
# Normal approximation of the number of isolated vertices of `G(n, p)`

Let `X` be the number of isolated vertices of the binomial random graph `G(V, p)` on `n ≥ 2`
vertices, let `r = 1 - p`, and let

* `μ = n r ^ (n - 1)` and `s² = μ (1 + (n p - 1) r ^ (n - 2))`, the mean and the variance of `X`;
* `e₁ = (n - 1) p r ^ (n - 2)` and `e₂ = e₁ + (n - 1) (n - 2) p² r ^ (2 n - 5)`, the first two
  moments of the number of neighbours of degree one of a fixed vertex;
* `V₁ = n e₁ (1 - e₁) + n (n - 1) (p r ^ (2 n - 4) + (n - 2)² p² r ^ (2 n - 5) - e₁²)`, the
  variance of the number of vertices of degree one.

If `s > 0`, then the law of `(X - μ) / s` is within

  `μ s⁻² √(2/π) (√2 / n) √(V₁ + s²) + μ s⁻³ (e₂ + 2 e₁ + 1 - r ^ (n - 1))`

of the standard normal law in the `1`-Wasserstein distance.

This bound is at most `6 / s` for every `n` and `p`. So the normal approximation holds, with an
error of order `1 / s`, along every sequence of graphs whose variance `s²` tends to infinity, which
happens exactly when both `n² p` and `μ` do
(`SimpleGraph.tendsto_variance_isolatedCount_atTop_iff`). When `n ^ α p` tends to a positive
constant for some `1 ≤ α < 2`, the variance is of order `n ^ (2 - α)`, and the distance is at most a
constant times `n ^ (α / 2 - 1)`. More generally, the count is asymptotically normal when `n p` is
bounded and `n² p → ∞`.

There is no normal limit when `μ → 0`, for instance for fixed `p > 0`: the distance then tends to
`√(2/π)`, the distance of the unit mass at `0` from the standard normal law, since `X = 0` with
probability tending to one.

The proof applies the size-bias bound `TauCeti.Probability.wassersteinEDist_le_of_sizeBias`. On
`G(V, p)` with an independent uniform vertex `I`, the count `Xˢ` of the graph with the edges at `I`
erased is a size-bias coupling of `X`. The increment `Xˢ - X` is the number of neighbours of `I` of
degree one, plus one if `I` is not isolated. Averaged over `I`, that is, conditioned on the graph,
it is `(Y + n - X) / n` with `Y` the number of vertices of degree one, whose variance is at most
`2 (V₁ + s²) / n²`.

For the bound `6 / s`, write `s² = μ K` with `K = 1 + (n p - 1) r ^ (n - 2)`. Since
`(n - 1) p r ^ (n - 2)` and `(n - 2) p r ^ (n - 3)` are probabilities of exactly one success in
independent trials, they are at most `1`, and this gives `e₂ + 2 e₁ + 1 - r ^ (n - 1) ≤ 4 K` and
`r ^ (n - 1) V₁ ≤ 2 n K`.

## Main definitions

* `TauCeti.Probability.isolatedCountNormalBound`: the explicit bound above, as a function of `n`
  and `p`, with `TauCeti.Probability.isolatedCountNormalBound_def` its formula.

## Main results

* `TauCeti.Probability.wassersteinEDist_isolatedCount_le`: the normal approximation, with the
  explicit bound above.
* `TauCeti.Probability.isolatedCountNormalBound_le_six_div`: this explicit bound is at most
  `6 / s`.
* `TauCeti.Probability.wassersteinEDist_isolatedCount_le_six_div`: the normal approximation, with
  the bound `6 / s`.
* `TauCeti.Probability.tendsto_wassersteinEDist_isolatedCount_of_tendsto_variance`: the central
  limit theorem when the variance tends to infinity.
* `TauCeti.Probability.tendsto_wassersteinEDist_isolatedCount`: the central limit theorem when
  `n p` is bounded and `n² p → ∞`, and
  `TauCeti.Probability.tendsto_wassersteinEDist_isolatedCount_of_rpow`: its case
  `n ^ α p → c > 0` with `1 ≤ α < 2`.
* `TauCeti.Probability.exists_eventually_wassersteinEDist_isolatedCount_le_rpow`: the rate
  `n ^ (α / 2 - 1)` when `n ^ α p` tends to a positive constant for some `α ≥ 1`.
* `TauCeti.Probability.wassersteinEDist_isolatedCount_mem_Icc`: the distance differs from `√(2/π)`
  by at most `2 μ / s`.
* `TauCeti.Probability.tendsto_wassersteinEDist_isolatedCount_of_tendsto_mean`: when the mean tends
  to `0`, the distance tends to `√(2/π)`, and
  `TauCeti.Probability.tendsto_wassersteinEDist_isolatedCount_of_fixed`: its case of fixed `p > 0`.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293, Example 3.9 and
  Theorem 3.17, pp. 25–27. The theorem there bounds the distance by `C / s` with `C` depending on
  the sequence, when `n ^ α p` converges to a positive constant for some `1 ≤ α < 2`.
* L. Goldstein and Y. Rinott, *Multivariate normal approximations by Stein's method and size bias
  couplings*, Journal of Applied Probability 33 (1996), 1–17.
-/

public section

open MeasureTheory ProbabilityTheory Real unitInterval SimpleGraph Filter
open scoped Topology

namespace TauCeti.Probability

variable {V : Type*} (p : I)

/-- The law of the random graph `G(V, p)` with an independent uniform vertex. -/
private noncomputable abbrev graphVertexLaw [MeasurableSpace V] :
    Measure (SimpleGraph V × V) :=
  G(V, p).prod (uniformOn Set.univ)

section Finite

variable [Finite V] [Nonempty V] [MeasurableSpace V]

/-- A function of the graph has the same mean on the space of a graph and a vertex. -/
private theorem integral_graphVertexLaw_fst (g : SimpleGraph V → ℝ) :
    ∫ z, g z.1 ∂graphVertexLaw p = ∫ G, g G ∂G(V, p) := by
  simp [integral_fun_fst]

/-- A function of the graph has the same variance on the space of a graph and a vertex. -/
private theorem variance_graphVertexLaw_fst (g : SimpleGraph V → ℝ) :
    Var[fun z ↦ g z.1; graphVertexLaw p] = Var[g; G(V, p)] :=
  measurePreserving_fst.variance_fun_comp Measurable.of_discrete.aemeasurable

/-- If the mean over the graph does not depend on the vertex, it is the mean over the graph and an
independent vertex. -/
private theorem integral_graphVertexLaw_of_forall_eq [DiscreteMeasurableSpace V]
    {g : SimpleGraph V × V → ℝ} {c : ℝ}
    (h : ∀ v, ∫ G, g (G, v) ∂G(V, p) = c) : ∫ z, g z ∂graphVertexLaw p = c := by
  rw [integral_prod_symm _ .of_finite]
  simp [h]

end Finite

variable [Fintype V]

/-- The number of isolated vertices of the graph, on the space of a graph and a vertex. -/
private noncomputable abbrev count (z : SimpleGraph V × V) : ℝ := z.1.isolatedCount

/-- The number of isolated vertices once the edges at the vertex are erased. -/
private noncomputable abbrev erasedCount (z : SimpleGraph V × V) : ℝ :=
  (z.1.deleteIncidenceSet z.2).isolatedCount

section Coupling

variable [Nonempty V] [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- Erasing the edges at an independent uniform vertex is a size-bias coupling. -/
private theorem integral_count_mul (f : ℝ → ℝ) :
    ∫ z, count z * f (count z) ∂graphVertexLaw (V := V) p =
      (∫ z, count z ∂graphVertexLaw (V := V) p) *
        ∫ z, f (erasedCount z) ∂graphVertexLaw (V := V) p := by
  rw [integral_graphVertexLaw_fst p fun G ↦ (G.isolatedCount : ℝ) * f G.isolatedCount,
    integral_graphVertexLaw_fst p fun G ↦ (G.isolatedCount : ℝ), integral_isolatedCount,
    ← integral_const_mul]
  refine (integral_graphVertexLaw_of_forall_eq p fun v ↦ ?_).symm
  rw [integral_const_mul]
  exact (integral_isolatedCount_mul p (fun k ↦ f k) v).symm

/-- The conditional mean, given the graph, of the increment of the coupling. -/
private theorem condExp_erasedCount_sub_count :
    (graphVertexLaw p)[fun z ↦ erasedCount z - count z |
        MeasurableSpace.comap (Prod.fst : SimpleGraph V × V → _) inferInstance]
      =ᵐ[graphVertexLaw p] fun z ↦ (Fintype.card V : ℝ)⁻¹ *
        (Fintype.card V + ((z.1.leafCount : ℝ) - z.1.isolatedCount)) := by
  have hind : Indep (MeasurableSpace.comap (Prod.snd : SimpleGraph V × V → V) inferInstance)
      (MeasurableSpace.comap (Prod.fst : SimpleGraph V × V → _) inferInstance)
      (graphVertexLaw p) :=
    (IndepFun_iff_Indep _ _ _).1 (indepFun_prod measurable_id measurable_id).symm
  refine (condExp_comp_prodMk_ae_eq_integral_of_indep measurable_fst.comap_le
    (comap_measurable Prod.fst) measurable_snd hind
    (f := fun z ↦ erasedCount z - count z) (.of_discrete) .of_finite).trans
      (.of_forall fun z ↦ ?_)
  simp only [graphVertexLaw, Measure.map_snd_prod, measure_univ, one_smul,
    integral_uniformOn_univ, smul_eq_mul]
  rw [sum_isolatedCount_deleteIncidenceSet_sub]

/-- The variance of the conditional mean, given the graph, of the increment of the coupling. -/
private theorem variance_condExp_erasedCount_sub_count_le :
    Var[(graphVertexLaw p)[fun z ↦ erasedCount z - count z |
        MeasurableSpace.comap (Prod.fst : SimpleGraph V × V → _) inferInstance];
        graphVertexLaw p] ≤
      2 / (Fintype.card V : ℝ) ^ 2 * (Var[fun G ↦ (G.leafCount : ℝ); G(V, p)] +
        Var[fun G ↦ (G.isolatedCount : ℝ); G(V, p)]) := by
  rw [variance_congr (condExp_erasedCount_sub_count p),
    variance_graphVertexLaw_fst p fun G ↦ (Fintype.card V : ℝ)⁻¹ *
      (Fintype.card V + ((G.leafCount : ℝ) - G.isolatedCount)),
    variance_const_mul, variance_const_add Measurable.of_discrete.aestronglyMeasurable]
  calc _ ≤ ((Fintype.card V : ℝ)⁻¹) ^ 2 * _ :=
        mul_le_mul_of_nonneg_left (variance_sub_le_two_mul_add .of_discrete .of_discrete)
          (sq_nonneg _)
    _ = _ := by ring

end Coupling

/-- **The explicit bound in the normal approximation of the number of isolated vertices of
`G(n, p)`**, as a function of `n` and `p`. Let `X` be the number of isolated vertices, with mean
`μ = n (1 - p) ^ (n - 1)` and variance `s² = μ (1 + (n p - 1) (1 - p) ^ (n - 2))`. Let
`e₁ = (n - 1) p (1 - p) ^ (n - 2)` and `e₂ = e₁ + (n - 1) (n - 2) p² (1 - p) ^ (2 n - 5)` be the
first two moments of the number of neighbours of degree one of a vertex, and let
`V₁ = n e₁ (1 - e₁) + n (n - 1) (p (1 - p) ^ (2 n - 4) + (n - 2)² p² (1 - p) ^ (2 n - 5) - e₁²)`
be the variance of the number of vertices of degree one. The bound is
`μ s⁻² √(2/π) (√2 / n) √(V₁ + s²) + μ s⁻³ (e₂ + 2 e₁ + 1 - (1 - p) ^ (n - 1))`.

It bounds a distance when `n ≥ 2` and `s > 0`
(`TauCeti.Probability.wassersteinEDist_isolatedCount_le`), in particular for `0 < p < 1`. Where
`s = 0`, for example at `p = 0`, the formula has the value `0` and bounds nothing. -/
noncomputable def isolatedCountNormalBound (n : ℕ) (p : ℝ) : ℝ :=
  let r : ℝ := 1 - p
  let μ : ℝ := n * r ^ (n - 1)
  let s : ℝ := √(μ * (1 + (n * p - 1) * r ^ (n - 2)))
  let e₁ : ℝ := (n - 1) * p * r ^ (n - 2)
  let e₂ : ℝ := e₁ + (n - 1) * (n - 2) * p ^ 2 * r ^ (2 * n - 5)
  let V₁ : ℝ := n * e₁ * (1 - e₁) + n * (n - 1) *
    (p * r ^ (2 * n - 4) + (n - 2) ^ 2 * p ^ 2 * r ^ (2 * n - 5) - e₁ ^ 2)
  μ / s ^ 2 * √(2 / π) * (√2 / n) * √(V₁ + s ^ 2) + μ / s ^ 3 * (e₂ + 2 * e₁ + 1 - r ^ (n - 1))

/-- The formula for `isolatedCountNormalBound`. -/
theorem isolatedCountNormalBound_def (n : ℕ) (p : ℝ) :
    isolatedCountNormalBound n p =
      let r : ℝ := 1 - p
      let μ : ℝ := n * r ^ (n - 1)
      let s : ℝ := √(μ * (1 + (n * p - 1) * r ^ (n - 2)))
      let e₁ : ℝ := (n - 1) * p * r ^ (n - 2)
      let e₂ : ℝ := e₁ + (n - 1) * (n - 2) * p ^ 2 * r ^ (2 * n - 5)
      let V₁ : ℝ := n * e₁ * (1 - e₁) + n * (n - 1) *
        (p * r ^ (2 * n - 4) + (n - 2) ^ 2 * p ^ 2 * r ^ (2 * n - 5) - e₁ ^ 2)
      μ / s ^ 2 * √(2 / π) * (√2 / n) * √(V₁ + s ^ 2) +
        μ / s ^ 3 * (e₂ + 2 * e₁ + 1 - r ^ (n - 1)) :=
  (rfl)

/-- At `p = 0` the variance is `0`, and so is the value of `isolatedCountNormalBound`. -/
@[simp]
theorem isolatedCountNormalBound_zero_right (n : ℕ) : isolatedCountNormalBound n 0 = 0 := by
  simp [isolatedCountNormalBound]

/-- **Normal approximation of the number of isolated vertices of `G(n, p)`.** Let `X` be the number
of isolated vertices of `G(V, p)` on `n ≥ 2` vertices, with mean `μ = n (1 - p) ^ (n - 1)`, and let
`s > 0` with `s² = μ (1 + (n p - 1) (1 - p) ^ (n - 2))`, the variance of `X`
(`SimpleGraph.variance_isolatedCount`). Then the law of `(X - μ) / s` is within
`isolatedCountNormalBound n p` of the standard normal law in the `1`-Wasserstein distance.

For `0 < p < 1` one can take `s = √(Var X)`, which is positive by
`SimpleGraph.variance_isolatedCount_pos`. -/
theorem wassersteinEDist_isolatedCount_le [Nontrivial V] {s : ℝ} (hs : 0 < s)
    (hvar : s ^ 2 = Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1) *
      (1 + (Fintype.card V * p - 1) * (1 - p : ℝ) ^ (Fintype.card V - 2))) :
    wassersteinEDist 1 (G(V, p).map fun G ↦
        ((G.isolatedCount : ℝ) - Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)) / s)
        (gaussianReal 0 1) ≤
      ENNReal.ofReal (isolatedCountNormalBound (Fintype.card V) p) := by
  simp only [isolatedCountNormalBound_def, ← hvar, Real.sqrt_sq hs.le]
  set μ : ℝ := Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)
  let _ : MeasurableSpace V := ⊤
  have _ : DiscreteMeasurableSpace V := ⟨fun _ ↦ trivial⟩
  have hμ : ∫ z, count z ∂graphVertexLaw (V := V) p = μ :=
    (integral_graphVertexLaw_fst p fun G ↦ (G.isolatedCount : ℝ)).trans (integral_isolatedCount p)
  have hμ₀ : 0 ≤ μ := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (one_sub_nonneg p) _)
  have hvarX : Var[fun G : SimpleGraph V ↦ (G.isolatedCount : ℝ); G(V, p)] = s ^ 2 :=
    (variance_isolatedCount p).trans hvar.symm
  have hvarX' : Var[count (V := V); graphVertexLaw p] = s ^ 2 :=
    (variance_graphVertexLaw_fst p fun G ↦ (G.isolatedCount : ℝ)).trans hvarX
  have key := wassersteinEDist_le_of_sizeBias (P := graphVertexLaw p)
    (measurable_fst (α := SimpleGraph V) (β := V)).comap_le
    (X := count) (Xs := erasedCount)
    ((Measurable.of_discrete (f := fun G : SimpleGraph V ↦ (G.isolatedCount : ℝ))).comp
      (comap_measurable Prod.fst))
    .of_discrete hs hvarX' fun f ↦ integral_count_mul p f
  have hlaw : (graphVertexLaw p).map (fun z : SimpleGraph V × V ↦ (count z - μ) / s) =
      G(V, p).map fun G ↦ ((G.isolatedCount : ℝ) - μ) / s := by
    rw [← (measurePreserving_fst (μ := G(V, p)) (ν := uniformOn (Set.univ : Set V))).map_eq,
      Measure.map_map .of_discrete measurable_fst]
    rfl
  have hsq := integral_graphVertexLaw_of_forall_eq p
    (g := fun z : SimpleGraph V × V ↦ (erasedCount z - count z) ^ 2)
    (integral_sq_isolatedCount_deleteIncidenceSet_sub p)
  have hcond := variance_condExp_erasedCount_sub_count_le (V := V) p
  rw [variance_leafCount, hvarX] at hcond
  rw [hμ, hlaw, hsq, abs_of_nonneg hμ₀] at key
  refine key.trans (ENNReal.ofReal_le_ofReal (add_le_add_left ?_ _))
  rw [mul_assoc (μ / s ^ 2 * √(2 / π))]
  refine mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hcond).trans_eq ?_) (by positivity)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_two, Real.sqrt_sq (Nat.cast_nonneg _)]

section Order

variable {p}

/-- The second moment of the increment of the size-bias coupling is at most `4` times the variance
factor `1 + (n p - 1) r ^ (n - 2)`. Here `n = m + 2` and `r = 1 - p`. -/
private theorem secondMoment_increment_le (m : ℕ) :
    let n : ℝ := (m + 2 : ℕ)
    let r : ℝ := 1 - p
    let e₁ : ℝ := (n - 1) * p * r ^ m
    e₁ + (n - 1) * (n - 2) * p ^ 2 * r ^ (2 * (m + 2) - 5) + 2 * e₁ + 1 - r ^ (m + 1) ≤
      4 * (1 + (n * p - 1) * r ^ m) := by
  intro n r e₁
  have hp₀ : (0 : ℝ) ≤ p := unitInterval.nonneg p
  have hr₀ : (0 : ℝ) ≤ r := one_sub_nonneg p
  have hn : n = m + 2 := by simp [n]
  have he₁ : e₁ = (m + 1) * p * r ^ m := by simp only [e₁, hn]; ring
  have hρ : r ^ m ≤ 1 := pow_le_one₀ hr₀ (sub_le_self 1 hp₀)
  have hpρ : 0 ≤ p * r ^ m := by positivity
  -- the second term of the second moment is `e₁` times a binomial probability
  have hsecond : (n - 1) * (n - 2) * p ^ 2 * r ^ (2 * (m + 2) - 5) ≤ e₁ := by
    rw [hn, he₁]
    rcases m with _ | k
    · simpa using hp₀
    · have h := natCast_mul_mul_one_sub_pow_le_one (unitInterval.le_one p) (k + 1)
      rw [Nat.add_sub_cancel] at h
      calc _ = (((k + 1 : ℕ) : ℝ) + 1) * p * r ^ (k + 1) * ((k + 1 : ℕ) * p * r ^ k) := by
            rw [show 2 * (k + 1 + 2) - 5 = k + 1 + k by omega, pow_add]
            ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) h
  have hr : r ^ (m + 1) = r ^ m - p * r ^ m := by simp only [r]; ring
  calc _ ≤ 4 * e₁ + 1 - r ^ (m + 1) := by linarith
    _ ≤ _ := by rw [he₁, hr, hn]; linarith

/-- The variance of the number of vertices of degree one, multiplied by `r ^ (n - 1) / n`, is at
most `2` times the variance factor `1 + (n p - 1) r ^ (n - 2)`. Here `n = m + 2` and
`r = 1 - p`. -/
private theorem pow_mul_variance_leafCount_le (m : ℕ) :
    let n : ℝ := (m + 2 : ℕ)
    let r : ℝ := 1 - p
    let e₁ : ℝ := (n - 1) * p * r ^ m
    r ^ (m + 1) * (n * e₁ * (1 - e₁) + n * (n - 1) *
        (p * r ^ (2 * (m + 2) - 4) + (n - 2) ^ 2 * p ^ 2 * r ^ (2 * (m + 2) - 5) - e₁ ^ 2)) ≤
      2 * n * (1 + (n * p - 1) * r ^ m) := by
  intro n r e₁
  have hp₀ : (0 : ℝ) ≤ p := unitInterval.nonneg p
  have hr₀ : (0 : ℝ) ≤ r := one_sub_nonneg p
  have hr₁ : r ≤ 1 := sub_le_self 1 hp₀
  have hn : n = m + 2 := by simp [n]
  have hn₀ : 0 ≤ n := by positivity
  have he : e₁ = (m + 1) * p * r ^ m := by simp only [e₁, hn]; ring
  have he₀ : 0 ≤ e₁ := by rw [he]; positivity
  have he₁ : e₁ ≤ 1 := by
    simpa [he] using natCast_mul_mul_one_sub_pow_le_one (unitInterval.le_one p) (m + 1)
  have hρ₀ : 0 ≤ r ^ m := pow_nonneg hr₀ m
  have hρ : r ^ m ≤ 1 := pow_le_one₀ hr₀ hr₁
  have hpow : r * ((n - 2) ^ 2 * r ^ (2 * (m + 2) - 5)) = m ^ 2 * (r ^ m) ^ 2 := by
    rcases m with _ | k
    · simp [hn]
    · rw [hn, show 2 * (k + 1 + 2) - 5 = k + 1 + k by omega]
      ring
  -- the terms of degree three in `p` combine to at most `e₁ ^ 3`
  have hcube : r ^ m * ((m + 1) * p ^ 2 * (m ^ 2 * (r ^ m) ^ 2 - r * (m + 1) ^ 2 * (r ^ m) ^ 2)) ≤
      e₁ ^ 3 := by
    have h : (m : ℝ) ^ 2 - r * (m + 1) ^ 2 ≤ (m + 1) ^ 2 * p := by simp only [r]; nlinarith
    calc _ = r ^ m * ((m + 1) * p ^ 2 * (r ^ m) ^ 2) * ((m : ℝ) ^ 2 - r * (m + 1) ^ 2) := by ring
      _ ≤ r ^ m * ((m + 1) * p ^ 2 * (r ^ m) ^ 2) * ((m + 1) ^ 2 * p) := by gcongr
      _ = e₁ ^ 3 := by rw [he]; ring
  calc _ = n * (r ^ m * r * (e₁ * (1 - e₁)) + r ^ m * r * r ^ m * e₁ +
        r ^ m * ((m + 1) * p ^ 2 * (m ^ 2 * (r ^ m) ^ 2 - r * (m + 1) ^ 2 * (r ^ m) ^ 2))) := by
          rw [← hpow, show 2 * (m + 2) - 4 = 2 * m by omega, he, hn]
          ring
    _ ≤ n * (1 * (e₁ * (1 - e₁)) + 1 * e₁ + e₁ ^ 3) := by
          have h₁ : r ^ m * r ≤ 1 := (mul_le_of_le_one_left hr₀ hρ).trans hr₁
          have h₂ : r ^ m * r * r ^ m ≤ 1 := (mul_le_of_le_one_left hρ₀ h₁).trans hρ
          have := sub_nonneg.2 he₁
          gcongr
    _ ≤ n * (2 * e₁) := by
          have : e₁ ^ 3 ≤ e₁ ^ 2 := pow_le_pow_of_le_one he₀ he₁ (by norm_num)
          gcongr
          linarith
    _ ≤ n * (2 * (1 + (n * p - 1) * r ^ m)) := by
          have : 0 ≤ p * r ^ m := by positivity
          gcongr
          rw [he, hn]
          linarith
    _ = _ := by ring

/-- The size-bias bound is at most `6 / s`, given the estimates `S ≤ 4 K` and `ρ W ≤ 2 n K`, where
`s² = n ρ K`. Here `S` is the second moment of the increment of
the size-bias coupling, and `W` is the variance `V₁` of the number of vertices of degree one. -/
private theorem sizeBias_bound_le_six_div {n s ρ K S W : ℝ} (hn : 0 < n) (hs : 0 < s)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hK : n * ρ * K = s ^ 2) (hS : S ≤ 4 * K)
    (hW : ρ * W ≤ 2 * n * K) :
    n * ρ / s ^ 2 * √(2 / π) * (√2 / n) * √(W + s ^ 2) + n * ρ / s ^ 3 * S ≤ 6 / s := by
  have hsq : ρ ^ 2 * (W + s ^ 2) ≤ 3 * s ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hW hρ₀, mul_le_of_le_one_left (sq_nonneg s)
      (pow_le_one₀ hρ₀ hρ₁ (n := 2))]
  have hfirst : n * ρ / s ^ 2 * √(2 / π) * (√2 / n) * √(W + s ^ 2) ≤ 2 / s :=
    calc _ = √(2 / π * 2 * (ρ ^ 2 * (W + s ^ 2))) / s ^ 2 := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ₀]
          field
      _ ≤ √((2 * s) ^ 2) / s ^ 2 := by
          gcongr
          calc _ ≤ 2 / π * 2 * (3 * s ^ 2) := by gcongr
            _ = 12 * s ^ 2 / π := by ring
            _ ≤ (2 * s) ^ 2 := by
              rw [div_le_iff₀ Real.pi_pos]
              nlinarith [Real.pi_gt_three, sq_nonneg s]
      _ = 2 / s := by
          rw [Real.sqrt_sq (by positivity)]
          field
  have hsecond : n * ρ / s ^ 3 * S ≤ 4 / s :=
    calc _ ≤ n * ρ / s ^ 3 * (4 * K) := by gcongr
      _ = 4 * (n * ρ * K) / s ^ 3 := by ring
      _ = 4 / s := by
          rw [hK]
          field
  calc _ ≤ 2 / s + 4 / s := add_le_add hfirst hsecond
    _ = 6 / s := by ring

/-- **The explicit bound for isolated vertices is at most `6 / s`.** For `n ≥ 2` let `s²` be the
variance of the number of isolated vertices of `G(n, p)`, with `s > 0`. Then
`isolatedCountNormalBound n p` is at most `6 / s`. The constant depends neither on `n` nor on
`p`. -/
theorem isolatedCountNormalBound_le_six_div {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s)
    (hvar : s ^ 2 = n * (1 - p : ℝ) ^ (n - 1) * (1 + (n * p - 1) * (1 - p : ℝ) ^ (n - 2))) :
    isolatedCountNormalBound n p ≤ 6 / s := by
  simp only [isolatedCountNormalBound_def, ← hvar, Real.sqrt_sq hs.le]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] at hvar ⊢
  have hr₀ : (0 : ℝ) ≤ 1 - p := one_sub_nonneg p
  exact sizeBias_bound_le_six_div (by positivity) hs (pow_nonneg hr₀ _)
    (pow_le_one₀ hr₀ (sub_le_self 1 (unitInterval.nonneg p))) hvar.symm
    (secondMoment_increment_le m) (pow_mul_variance_leafCount_le m)

/-- **Normal approximation of the number of isolated vertices, with error `6 / s`.** The constant
depends neither on the number of vertices nor on `p`. Let `X` be the number of
isolated vertices of `G(V, p)` on `n` vertices, with mean `μ = n (1 - p) ^ (n - 1)` and variance
`s²`, where `s > 0`. Then the law of `(X - μ) / s` is within `6 / s` of the standard normal law in
the `1`-Wasserstein distance. -/
theorem wassersteinEDist_isolatedCount_le_six_div {s : ℝ} (hs : 0 < s)
    (hvar : Var[fun G : SimpleGraph V ↦ (G.isolatedCount : ℝ); G(V, p)] = s ^ 2) :
    wassersteinEDist 1 (G(V, p).map fun G ↦
        ((G.isolatedCount : ℝ) - Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)) / s)
        (gaussianReal 0 1) ≤ ENNReal.ofReal (6 / s) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [variance_isolatedCount_of_subsingleton] at hvar
    exact absurd hvar (pow_pos hs 2).ne
  rw [variance_isolatedCount] at hvar
  exact (wassersteinEDist_isolatedCount_le p hs hvar.symm).trans
    (ENNReal.ofReal_le_ofReal
      (isolatedCountNormalBound_le_six_div Fintype.one_lt_card hs hvar.symm))

/-- **Asymptotic normality of the number of isolated vertices.** Along any filter, if the variance
of the number `X` of isolated vertices of `G(V, p)` tends to infinity, then the law of `X`, centred
at its mean and divided by its standard deviation, converges to the standard normal law in the
`1`-Wasserstein distance. By `SimpleGraph.tendsto_variance_isolatedCount_atTop_iff` the hypothesis
holds exactly when both `n ^ 2 p` and the mean `n (1 - p) ^ (n - 1)` tend to infinity. -/
theorem tendsto_wassersteinEDist_isolatedCount_of_tendsto_variance {ι : Type*} {l : Filter ι}
    {V : ι → Type*} [∀ i, Fintype (V i)] {p : ι → I}
    (h : Tendsto (fun i ↦ Var[fun G ↦ (G.isolatedCount : ℝ); G(V i, p i)]) l atTop) :
    Tendsto (fun i ↦ wassersteinEDist 1 (G(V i, p i).map fun G ↦
        ((G.isolatedCount : ℝ) -
          Fintype.card (V i) * (1 - p i : ℝ) ^ (Fintype.card (V i) - 1)) /
            √(Var[fun G ↦ (G.isolatedCount : ℝ); G(V i, p i)]))
        (gaussianReal 0 1)) l (𝓝 0) := by
  have hlim : Tendsto (fun i ↦ ENNReal.ofReal
      (6 / √(Var[fun G ↦ (G.isolatedCount : ℝ); G(V i, p i)]))) l (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((Real.tendsto_sqrt_atTop.comp h).const_div_atTop 6)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [h.eventually_gt_atTop 0] with i hi
  exact wassersteinEDist_isolatedCount_le_six_div (Real.sqrt_pos.2 hi)
    (Real.sq_sqrt hi.le).symm

/-- For `x ≤ 1 / 2` the power `(1 - x) ^ (2 n - 3)` is at least `e ^ (-4 n x)`. -/
private theorem exp_neg_le_one_sub_pow {x : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ 1 / 2) (n : ℕ) :
    exp (-(4 * (n * x))) ≤ (1 - x) ^ (2 * n - 3) := by
  refine le_trans (exp_le_exp.2 (neg_le_neg ?_))
    (Real.exp_neg_mul_div_one_sub_le_one_sub_pow (by linarith) (2 * n - 3))
  have hx₁ : 0 < 1 - x := by linarith
  have h : x / (1 - x) ≤ 2 * x := by
    rw [div_le_iff₀ hx₁]
    nlinarith
  have hm : ((2 * n - 3 : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast Nat.sub_le _ _
  calc _ ≤ 2 * (n : ℝ) * (2 * x) := by gcongr
    _ = _ := by ring

/-- **The central limit theorem for the number of isolated vertices of `G(n, p)`.** If `n p` is
bounded and `n² p → ∞`, then the standardized number of isolated vertices of `G(n, p)` tends to the
standard normal law in the `1`-Wasserstein distance. -/
theorem tendsto_wassersteinEDist_isolatedCount {ι : Type*} {l : Filter ι} {V : ι → Type*}
    [∀ i, Fintype (V i)] {p : ι → I}
    (hbdd : l.IsBoundedUnder (· ≤ ·) fun i ↦ (Fintype.card (V i) : ℝ) * p i)
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) ^ 2 * p i) l atTop) :
    Tendsto (fun i ↦ wassersteinEDist 1 (G(V i, p i).map fun G ↦
        ((G.isolatedCount : ℝ) - Fintype.card (V i) * (1 - p i : ℝ) ^ (Fintype.card (V i) - 1)) /
          √Var[fun G ↦ (G.isolatedCount : ℝ); G(V i, p i)])
        (gaussianReal 0 1)) l (𝓝 0) := by
  obtain ⟨K, hK⟩ := hbdd
  rw [eventually_map] at hK
  -- the variance is at least `n² p (1 - p) ^ (2 n - 3) ≥ n² p e ^ (-4 K)`
  refine tendsto_wassersteinEDist_isolatedCount_of_tendsto_variance
    (tendsto_atTop_mono' l ?_ (h.atTop_mul_const (exp_pos (-(4 * K)))))
  filter_upwards [hK, h.eventually_gt_atTop 1, h.eventually_ge_atTop (2 * K ^ 2)] with i hi h₁ h₂
  have hp₀ : 0 ≤ (p i : ℝ) := unitInterval.nonneg (p i)
  -- `n² p ≥ 2 K² ≥ 2 (n p)²` gives `p ≤ 1 / 2`
  have hp : (p i : ℝ) ≤ 1 / 2 := by
    have hnp : ((Fintype.card (V i) : ℝ) * p i) ^ 2 ≤ K ^ 2 := by gcongr
    have : 0 < (Fintype.card (V i) : ℝ) ^ 2 * p i := one_pos.trans h₁
    refine le_of_mul_le_mul_left ?_ this
    linear_combination hnp + h₂ / 2
  have : Nontrivial (V i) := by
    refine Fintype.one_lt_card_iff_nontrivial.1 ?_
    by_contra! hlt
    have : (Fintype.card (V i) : ℝ) ≤ 1 := by exact_mod_cast hlt
    have := pow_le_one₀ (n := 2) (Nat.cast_nonneg _) this
    nlinarith [unitInterval.le_one (p i)]
  have hρ := exp_neg_le_one_sub_pow hp₀ hp (Fintype.card (V i))
  refine le_trans ?_ (card_sq_mul_le_variance_isolatedCount (V := V i) (p i))
  gcongr
  exact (exp_le_exp.2 (by linarith)).trans hρ

/-- **Asymptotic normality of the number of isolated vertices for `p` of order `n ^ (-α)`.** If
`n ^ α p` tends to a positive constant for some `1 ≤ α < 2`, then the standardized number of
isolated vertices of `G(n, p)` tends to the standard normal law in the `1`-Wasserstein distance. -/
theorem tendsto_wassersteinEDist_isolatedCount_of_rpow {p : ℕ → I} {α c : ℝ} (hα₁ : 1 ≤ α)
    (hα : α < 2) (hc : 0 < c) (h : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α * p n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ wassersteinEDist 1 (G(Fin n, p n).map fun G ↦
        ((G.isolatedCount : ℝ) - n * (1 - p n : ℝ) ^ (n - 1)) /
          √Var[fun G ↦ (G.isolatedCount : ℝ); G(Fin n, p n)])
        (gaussianReal 0 1)) atTop (𝓝 0) := by
  have key := tendsto_wassersteinEDist_isolatedCount (V := fun n ↦ Fin n) (p := p) (l := atTop)
    ?_ ?_
  · simpa only [Fintype.card_fin] using key
  · refine h.isBoundedUnder_le.mono_le ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Fintype.card_fin]
    gcongr
    · exact unitInterval.nonneg _
    · exact self_le_rpow_of_one_le hn hα₁
  · have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 - α)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    refine (hpow.atTop_mul_pos hc h).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Fintype.card_fin, rpow_sub hn]
    norm_num
    field_simp

/-- **Isolated vertices at `p` of order `n ^ (-α)`** (Ross, Theorem 3.17). If `n ^ α p` tends to a
positive constant for some `α ≥ 1`, then the law of the number of isolated vertices of `G(n, p)`,
centred at its mean and divided by its standard deviation, is within `C n ^ (α / 2 - 1)` of the
standard normal law in the `1`-Wasserstein distance, for some constant `C` and every large `n`.
The bound tends to `0` when `α < 2`. -/
theorem exists_eventually_wassersteinEDist_isolatedCount_le_rpow {α c : ℝ} (hα : 1 ≤ α)
    (hc : 0 < c) {p : ℕ → I}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α * p n) atTop (𝓝 c)) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, wassersteinEDist 1 (G(Fin n, p n).map fun G ↦
        ((G.isolatedCount : ℝ) - n * (1 - p n : ℝ) ^ (n - 1)) /
          √(Var[fun G ↦ (G.isolatedCount : ℝ); G(Fin n, p n)]))
        (gaussianReal 0 1) ≤ ENNReal.ofReal (C * (n : ℝ) ^ (α / 2 - 1)) := by
  obtain ⟨a, ha, hbound⟩ := (isTheta_variance_isolatedCount hα hc hp).2.exists_pos
  refine ⟨6 * √a, ?_⟩
  filter_upwards [hbound.bound, eventually_gt_atTop 0] with n hn hn₀
  set v := Var[fun G ↦ (G.isolatedCount : ℝ); G(Fin n, p n)]
  have hn₀' : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hpow : 0 < (n : ℝ) ^ (2 - α) := Real.rpow_pos_of_pos hn₀' _
  rw [Real.norm_of_nonneg hpow.le, Real.norm_of_nonneg (variance_nonneg _ _)] at hn
  have hv : 0 < v := pos_of_mul_pos_right (hpow.trans_le hn) ha.le
  have key := wassersteinEDist_isolatedCount_le_six_div (V := Fin n) (p := p n)
    (Real.sqrt_pos.2 hv) (Real.sq_sqrt hv.le).symm
  rw [Fintype.card_fin] at key
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  have hsqrt : √((n : ℝ) ^ (2 - α)) * (n : ℝ) ^ (α / 2 - 1) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn₀'.le, ← Real.rpow_add hn₀']
    ring_nf
    exact Real.rpow_zero _
  rw [div_le_iff₀ (Real.sqrt_pos.2 hv)]
  calc (6 : ℝ) = 6 * (√((n : ℝ) ^ (2 - α)) * (n : ℝ) ^ (α / 2 - 1)) := by rw [hsqrt, mul_one]
    _ ≤ 6 * (√(a * v) * (n : ℝ) ^ (α / 2 - 1)) := by gcongr
    _ = 6 * √a * (n : ℝ) ^ (α / 2 - 1) * √v := by
      rw [Real.sqrt_mul ha.le]
      ring

end Order

/-! ### Vanishing mean -/

/-- For every `s > 0`, the distance from the standard normal law of the number of isolated vertices,
centred at its mean `μ` and divided by `s`, differs from `√(2/π)`, the distance of the unit mass at
`0`, by at most `2 μ / s`. The standardized count is the case where `s` is the standard
deviation. -/
theorem wassersteinEDist_isolatedCount_mem_Icc {s : ℝ} (hs : 0 < s) :
    wassersteinEDist 1 (G(V, p).map fun G ↦ ((G.isolatedCount : ℝ) -
        Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)) / s) (gaussianReal 0 1) ∈
      Set.Icc
        (ENNReal.ofReal
          (√(2 / π) - 2 * (Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)) / s))
        (ENNReal.ofReal
          (√(2 / π) + 2 * (Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)) / s)) := by
  set μ : ℝ := Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)
  have hμ₀ : 0 ≤ μ := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (one_sub_nonneg p) _)
  set f : SimpleGraph V → ℝ := fun G ↦ ((G.isolatedCount : ℝ) - μ) / s
  have hf : Measurable f := .of_discrete
  have hint : Integrable (fun x ↦ x) (G(V, p).map f) :=
    (integrable_map_measure aestronglyMeasurable_id hf.aemeasurable).2 .of_finite
  have habs : ∫ x, |x| ∂(G(V, p).map f) ≤ 2 * μ / s := by
    rw [integral_map hf.aemeasurable (by fun_prop)]
    calc ∫ G, |f G| ∂G(V, p) ≤ ∫ G, ((G.isolatedCount : ℝ) + μ) / s ∂G(V, p) := by
          refine integral_mono .of_finite .of_finite fun G ↦ ?_
          simp only [f, abs_div, abs_of_pos hs]
          gcongr
          exact (abs_sub _ _).trans_eq (by rw [Nat.abs_cast, abs_of_nonneg hμ₀])
      _ = 2 * μ / s := by
          rw [integral_div, integral_add .of_finite .of_finite, integral_isolatedCount,
            integral_const, probReal_univ, one_smul, two_mul]
  have hlow := ofReal_sqrt_sub_integral_abs_le_wassersteinEDist_gaussianReal (G(V, p).map f) 1
  have hup := wassersteinEDist_gaussianReal_le_ofReal_sqrt_add_integral_abs hint 0 1
  simp only [sub_zero] at hup
  rw [NNReal.coe_one, mul_one] at hlow hup
  exact ⟨(ENNReal.ofReal_le_ofReal (by linarith)).trans hlow,
    hup.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩

/-- When the mean `μ` of the number of isolated vertices is less than `1`, the distance of the
standardized count from the standard normal law differs from `√(2/π)` by at most `2 √μ`. -/
private theorem wassersteinEDist_isolatedCount_mem_Icc_sqrt
    (hμ : Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1) < 1) :
    wassersteinEDist 1 (G(V, p).map fun G ↦ ((G.isolatedCount : ℝ) -
        Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)) /
          √Var[fun G ↦ (G.isolatedCount : ℝ); G(V, p)]) (gaussianReal 0 1) ∈
      Set.Icc
        (ENNReal.ofReal
          (√(2 / π) - 2 * √(Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1))))
        (ENNReal.ofReal
          (√(2 / π) + 2 * √(Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)))) := by
  set μ : ℝ := Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)
  have hr₀ : 0 ≤ 1 - (p : ℝ) := one_sub_nonneg p
  have hμ₀ : 0 ≤ μ := by positivity
  obtain hvar | hvar := (variance_nonneg (fun G : SimpleGraph V ↦ (G.isolatedCount : ℝ))
    G(V, p)).eq_or_lt
  · -- without variance the standardized count is `0`
    have h := wassersteinEDist_dirac_gaussianReal 0 1
    rw [NNReal.coe_one, mul_one] at h
    simp only [← hvar, sqrt_zero, div_zero, Measure.map_const, measure_univ, one_smul, h]
    constructor <;> gcongr <;> linarith [sqrt_nonneg μ]
  -- otherwise there are two vertices, and `μ < 1` forces `n p ≥ 1`
  have hs := sqrt_pos.2 hvar
  have : Nontrivial V := by
    by_contra h
    have := not_nontrivial_iff_subsingleton.1 h
    exact hvar.ne' (variance_isolatedCount_of_subsingleton p)
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have hn' : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hnp : 1 ≤ Fintype.card V * (p : ℝ) := by
    by_contra! h
    have hpow := one_add_mul_le_pow (a := -(p : ℝ)) (by linarith) (Fintype.card V - 1)
    rw [Nat.cast_sub hn, Nat.cast_one, ← sub_eq_add_neg] at hpow
    have := mul_le_mul_of_nonneg_left hpow (zero_le_one.trans hn')
    nlinarith
  -- so the variance is at least the mean, and `2 μ / s ≤ 2 √μ`
  have hle : 2 * μ / √Var[fun G ↦ (G.isolatedCount : ℝ); G(V, p)] ≤ 2 * √μ := by
    rw [div_le_iff₀ hs, mul_assoc]
    nth_rw 1 [← mul_self_sqrt hμ₀]
    gcongr
    rw [variance_isolatedCount]
    exact le_mul_of_one_le_right hμ₀ (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.2 hnp) (pow_nonneg hr₀ _)))
  have h := wassersteinEDist_isolatedCount_mem_Icc (V := V) p hs
  exact ⟨(ENNReal.ofReal_le_ofReal (by linarith)).trans h.1,
    h.2.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩

/-- **No normal limit when the mean vanishes.** Along any filter, if the mean `n (1 - p) ^ (n - 1)`
of the number of isolated vertices of `G(V, p)` tends to `0`, then the distance of the standardized
count from the standard normal law tends to `√(2/π)`, the distance of the unit mass at `0`. -/
theorem tendsto_wassersteinEDist_isolatedCount_of_tendsto_mean {ι : Type*} {l : Filter ι}
    {V : ι → Type*} [∀ i, Fintype (V i)] {p : ι → I}
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * (1 - p i : ℝ) ^ (Fintype.card (V i) - 1))
      l (𝓝 0)) :
    Tendsto (fun i ↦ wassersteinEDist 1 (G(V i, p i).map fun G ↦
        ((G.isolatedCount : ℝ) - Fintype.card (V i) * (1 - p i : ℝ) ^ (Fintype.card (V i) - 1)) /
          √Var[fun G ↦ (G.isolatedCount : ℝ); G(V i, p i)])
        (gaussianReal 0 1)) l (𝓝 (ENNReal.ofReal √(2 / π))) := by
  have hsqrt := h.sqrt.const_mul 2
  rw [sqrt_zero, mul_zero] at hsqrt
  have hlow := ENNReal.tendsto_ofReal (hsqrt.const_sub √(2 / π))
  have hup := ENNReal.tendsto_ofReal (hsqrt.const_add √(2 / π))
  rw [sub_zero] at hlow
  rw [add_zero] at hup
  have key := (h.eventually_lt_const one_pos).mono fun i hi ↦
    wassersteinEDist_isolatedCount_mem_Icc_sqrt (p i) hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup (key.mono fun _ hi ↦ hi.1)
    (key.mono fun _ hi ↦ hi.2)

/-- **No normal limit for fixed `p`.** For fixed `p > 0`, the distance of the standardized number of
isolated vertices of `G(n, p)` from the standard normal law tends to `√(2/π)`, the distance of the
unit mass at `0`. -/
theorem tendsto_wassersteinEDist_isolatedCount_of_fixed (hp₀ : 0 < (p : ℝ)) :
    Tendsto (fun n : ℕ ↦ wassersteinEDist 1 (G(Fin n, p).map fun G ↦ ((G.isolatedCount : ℝ) -
        n * (1 - p : ℝ) ^ (n - 1)) / √Var[fun G ↦ (G.isolatedCount : ℝ); G(Fin n, p)])
        (gaussianReal 0 1)) atTop (𝓝 (ENNReal.ofReal √(2 / π))) := by
  have hr₀ : 0 ≤ 1 - (p : ℝ) := one_sub_nonneg p
  have hr₁ : 1 - (p : ℝ) < 1 := by linarith
  have hμ : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - p : ℝ) ^ (n - 1)) atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    simpa [add_mul] using (tendsto_self_mul_const_pow_of_lt_one hr₀ hr₁).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁)
  simpa only [Fintype.card_fin] using
    tendsto_wassersteinEDist_isolatedCount_of_tendsto_mean (V := fun n ↦ Fin n) (p := fun _ ↦ p)
      (by simpa only [Fintype.card_fin] using hμ)

end TauCeti.Probability

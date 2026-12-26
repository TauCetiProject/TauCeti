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
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.IsolatedCount
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.LeafCount
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.NeighborSet
import TauCeti.Probability.Distributions.Gaussian.Stein.SizeBias
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Independence.CondExp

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

of the standard normal law in the `1`-Wasserstein distance. When `n ^ α p` tends to a positive
constant for some `1 ≤ α < 2`, the bound is of order `1 / s`.

The proof applies the size-bias bound `TauCeti.Probability.wassersteinEDist_le_of_sizeBias`. On
`G(V, p)` with an independent uniform vertex `I`, the count `Xˢ` of the graph with the edges at `I`
erased is a size-bias coupling of `X`. The increment `Xˢ - X` is the number of neighbours of `I` of
degree one, plus one if `I` is not isolated. Averaged over `I`, that is, conditioned on the graph,
it is `(Y + n - X) / n` with `Y` the number of vertices of degree one, whose variance is at most
`2 (V₁ + s²) / n²`.

## Main results

* `TauCeti.Probability.wassersteinEDist_isolatedCount_le`: the normal approximation.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293, Example 3.9 and
  Theorem 3.17, pp. 25–27.
* L. Goldstein and Y. Rinott, *Multivariate normal approximations by Stein's method and size bias
  couplings*, Journal of Applied Probability 33 (1996), 1–17.
-/

public section

open MeasureTheory ProbabilityTheory Real unitInterval SimpleGraph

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

/-- Summed over the erased vertex, the numbers of isolated vertices gained by erasing the edges at a
vertex add up to `n + (Y - X)`, where `X` is the number of isolated vertices and `Y` that of
vertices of degree one. -/
private theorem sum_isolatedCount_deleteIncidenceSet_sub (G : SimpleGraph V) :
    ∑ v, (((G.deleteIncidenceSet v).isolatedCount : ℝ) - G.isolatedCount) =
      Fintype.card V + ((G.leafCount : ℝ) - G.isolatedCount) := by
  simp_rw [isolatedCount_deleteIncidenceSet_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← isolatedCount_eq_sum_indicator,
    ← Nat.cast_sum, sum_leafNeighborCount]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

/-- The variance of `Y - X` is at most twice the sum of the variances. -/
private theorem variance_leafCount_sub_isolatedCount_le :
    Var[fun G : SimpleGraph V ↦ (G.leafCount : ℝ) - G.isolatedCount; G(V, p)] ≤
      2 * (Var[fun G ↦ (G.leafCount : ℝ); G(V, p)] +
        Var[fun G ↦ (G.isolatedCount : ℝ); G(V, p)]) := by
  have h := variance_nonneg (fun G : SimpleGraph V ↦ (G.leafCount : ℝ) + G.isolatedCount) G(V, p)
  rw [variance_fun_add .of_discrete .of_discrete] at h
  rw [variance_fun_sub .of_discrete .of_discrete]
  linarith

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
        mul_le_mul_of_nonneg_left (variance_leafCount_sub_isolatedCount_le p) (sq_nonneg _)
    _ = _ := by ring

end Coupling

/-- **Normal approximation of the number of isolated vertices of `G(n, p)`.** Let `X` be the number
of isolated vertices of `G(V, p)` on `n ≥ 2` vertices, with mean `μ = n (1 - p) ^ (n - 1)`, and let
`s > 0` with `s² = μ (1 + (n p - 1) (1 - p) ^ (n - 2))`, the variance of `X`
(`SimpleGraph.variance_isolatedCount`). Let `e₁ = (n - 1) p (1 - p) ^ (n - 2)` and
`e₂ = e₁ + (n - 1) (n - 2) p² (1 - p) ^ (2 n - 5)` be the first two moments of the number of
neighbours of degree one of a vertex, and let
`V₁ = n e₁ (1 - e₁) + n (n - 1) (p (1 - p) ^ (2 n - 4) + (n - 2)² p² (1 - p) ^ (2 n - 5) - e₁²)`
be the variance of the number of vertices of degree one. Then the law of `(X - μ) / s` is within
`μ s⁻² √(2/π) (√2 / n) √(V₁ + s²) + μ s⁻³ (e₂ + 2 e₁ + 1 - (1 - p) ^ (n - 1))`
of the standard normal law in the `1`-Wasserstein distance.

For `0 < p < 1` one can take `s = √(Var X)`, which is positive by
`SimpleGraph.variance_isolatedCount_pos`. -/
theorem wassersteinEDist_isolatedCount_le [Nontrivial V] {s : ℝ} (hs : 0 < s)
    (hvar : s ^ 2 = Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1) *
      (1 + (Fintype.card V * p - 1) * (1 - p : ℝ) ^ (Fintype.card V - 2))) :
    let n : ℝ := Fintype.card V
    let r : ℝ := 1 - p
    let μ : ℝ := n * r ^ (Fintype.card V - 1)
    let e₁ : ℝ := (n - 1) * p * r ^ (Fintype.card V - 2)
    let e₂ : ℝ := e₁ + (n - 1) * (n - 2) * p ^ 2 * r ^ (2 * Fintype.card V - 5)
    let V₁ : ℝ := n * e₁ * (1 - e₁) + n * (n - 1) *
      (p * r ^ (2 * Fintype.card V - 4) +
        (n - 2) ^ 2 * p ^ 2 * r ^ (2 * Fintype.card V - 5) - e₁ ^ 2)
    wassersteinEDist 1 (G(V, p).map fun G ↦ ((G.isolatedCount : ℝ) - μ) / s)
        (gaussianReal 0 1) ≤
      ENNReal.ofReal (μ / s ^ 2 * √(2 / π) * (√2 / n) * √(V₁ + s ^ 2) +
        μ / s ^ 3 * (e₂ + 2 * e₁ + 1 - r ^ (Fintype.card V - 1))) := by
  intro n r μ e₁ e₂ V₁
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
  have hsq : ∫ z, (erasedCount z - count z) ^ 2 ∂graphVertexLaw (V := V) p =
      e₂ + 2 * e₁ + 1 - r ^ (Fintype.card V - 1) :=
    integral_graphVertexLaw_of_forall_eq p
      (integral_sq_isolatedCount_deleteIncidenceSet_sub p)
  have hcond := variance_condExp_erasedCount_sub_count_le (V := V) p
  rw [variance_leafCount, hvarX] at hcond
  rw [hμ, hlaw, hsq, abs_of_nonneg hμ₀] at key
  refine key.trans (ENNReal.ofReal_le_ofReal (add_le_add_left ?_ _))
  rw [mul_assoc (μ / s ^ 2 * √(2 / π))]
  refine mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hcond).trans_eq ?_) (by positivity)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_two, Real.sqrt_sq (Nat.cast_nonneg _)]

end TauCeti.Probability

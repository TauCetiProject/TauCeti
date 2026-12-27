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
import TauCeti.Analysis.SpecialFunctions.Exp.BinomialApproximation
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

For `0 < p < 1` this is at most `3 (n p + 2) / (r ^ (2 n - 3) s)`, which is of order `1 / s` as long
as `n p` is bounded. So the count is asymptotically normal when `n p` is bounded and
`n² p → ∞`; in particular when `n ^ α p` tends to a positive constant for some `1 ≤ α < 2`.

The proof applies the size-bias bound `TauCeti.Probability.wassersteinEDist_le_of_sizeBias`. On
`G(V, p)` with an independent uniform vertex `I`, the count `Xˢ` of the graph with the edges at `I`
erased is a size-bias coupling of `X`. The increment `Xˢ - X` is the number of neighbours of `I` of
degree one, plus one if `I` is not isolated. Averaged over `I`, that is, conditioned on the graph,
it is `(Y + n - X) / n` with `Y` the number of vertices of degree one, whose variance is at most
`2 (V₁ + s²) / n²`.

## Main results

* `TauCeti.Probability.wassersteinEDist_isolatedCount_le`: the normal approximation;
* `TauCeti.Probability.wassersteinEDist_isolatedCount_le_div`: the bound
  `3 (n p + 2) / (r ^ (2 n - 3) s)`;
* `TauCeti.Probability.wassersteinEDist_isolatedCount_le_exp_div`: for `p ≤ 1 / 2`, the bound
  `3 (n p + 2) e ^ (4 n p) / s`;
* `TauCeti.Probability.tendsto_wassersteinEDist_isolatedCount`: the central limit theorem when
  `n p` is bounded and `n² p → ∞`, and
  `TauCeti.Probability.tendsto_wassersteinEDist_isolatedCount_of_rpow`: its case
  `n ^ α p → c > 0` with `1 ≤ α < 2`.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293, Example 3.9 and
  Theorem 3.17, pp. 25–27.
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

section Rate

variable {n : ℕ} {x : ℝ}

/-- The variance of the number of vertices of degree one is at most `n (n x) (2 + (n x)²)`, with
`x` the edge probability. -/
private theorem leafCount_variance_le (hn : 2 ≤ n) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    n * ((n - 1) * x * (1 - x) ^ (n - 2)) * (1 - (n - 1) * x * (1 - x) ^ (n - 2)) +
        n * (n - 1) * (x * (1 - x) ^ (2 * n - 4) +
          (n - 2) ^ 2 * x ^ 2 * (1 - x) ^ (2 * n - 5) - ((n - 1) * x * (1 - x) ^ (n - 2)) ^ 2) ≤
      n * (n * x) * (2 + (n * x) ^ 2) := by
  have hr₀ : 0 ≤ 1 - x := sub_nonneg.2 hx₁
  have hr₁ : 1 - x ≤ 1 := sub_le_self 1 hx₀
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (0 : ℝ) ≤ n - 1 := by linarith
  have hsq : ((1 - x) ^ (n - 2)) ^ 2 = (1 - x) ^ (2 * n - 4) := by
    rw [← pow_mul]
    congr 1
    omega
  -- the two powers differ by the factor `1 - x`; at `n = 2` the coefficient vanishes
  have hdiff : ((n : ℝ) - 2) ^ 2 * (1 - x) ^ (2 * n - 5) ≤
      (n - 2) ^ 2 * ((1 - x) ^ (2 * n - 4) + x) := by
    rcases hn.eq_or_lt with rfl | h
    · norm_num
    · rw [show 2 * n - 4 = 2 * n - 5 + 1 by omega, pow_succ]
      gcongr
      linear_combination mul_le_of_le_one_left hx₀ (pow_le_one₀ (n := 2 * n - 5) hr₀ hr₁)
  have : 0 ≤ (1 - x) ^ (2 * n - 4) := pow_nonneg hr₀ _
  have hP₁ : (1 - x) ^ (2 * n - 4) ≤ 1 := pow_le_one₀ hr₀ hr₁
  have hQ₁ : (1 - x) ^ (n - 2) ≤ 1 := pow_le_one₀ hr₀ hr₁
  have h₁ : n * ((n - 1) * x * (1 - x) ^ (n - 2)) * (1 - (n - 1) * x * (1 - x) ^ (n - 2)) ≤
      n * (n * x) := by
    have he₁ : (n - 1) * x * (1 - x) ^ (n - 2) ≤ n * x :=
      (mul_le_of_le_one_right (by positivity) hQ₁).trans (by gcongr; linarith)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
    linear_combination he₁ + sq_nonneg ((n - 1) * x * (1 - x) ^ (n - 2))
  have h₂ : x * (1 - x) ^ (2 * n - 4) + (n - 2) ^ 2 * x ^ 2 * (1 - x) ^ (2 * n - 5) -
      ((n - 1) * x * (1 - x) ^ (n - 2)) ^ 2 ≤ x + n ^ 2 * x ^ 3 := by
    have h₃ : ((n : ℝ) - 2) ^ 2 * (1 - x) ^ (2 * n - 4) ≤ (n - 1) ^ 2 * (1 - x) ^ (2 * n - 4) := by
      gcongr; linarith
    have h₄ : ((n : ℝ) - 2) ^ 2 * x ≤ n ^ 2 * x := by
      gcongr; linarith
    rw [mul_pow, hsq]
    linear_combination mul_le_mul_of_nonneg_left hP₁ hx₀ +
      mul_le_mul_of_nonneg_left (hdiff.trans (by linear_combination h₃ + h₄ :
        _ ≤ ((n : ℝ) - 1) ^ 2 * (1 - x) ^ (2 * n - 4) + n ^ 2 * x)) (sq_nonneg x)
  calc _ ≤ n * (n * x) + n * (n - 1) * (x + n ^ 2 * x ^ 3) := by gcongr
    _ ≤ n * (n * x) + n * n * (x + n ^ 2 * x ^ 3) := by
        gcongr
        linarith
    _ = _ := by ring

/-- The second moment of the increment of the coupling is at most `n x (n x + 4)`, with `x` the
edge probability. -/
private theorem increment_sq_le (hn : 2 ≤ n) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    (n - 1) * x * (1 - x) ^ (n - 2) + (n - 1) * (n - 2) * x ^ 2 * (1 - x) ^ (2 * n - 5) +
        2 * ((n - 1) * x * (1 - x) ^ (n - 2)) + 1 - (1 - x) ^ (n - 1) ≤
      n * x * (n * x + 4) := by
  have hr₀ : 0 ≤ 1 - x := sub_nonneg.2 hx₁
  have hr₁ : 1 - x ≤ 1 := sub_le_self 1 hx₀
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (0 : ℝ) ≤ n - 1 := by linarith
  have : (0 : ℝ) ≤ n - 2 := by linarith
  have he : (n - 1) * x * (1 - x) ^ (n - 2) ≤ n * x :=
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr₀ hr₁)).trans (by gcongr; linarith)
  have he₂ : (n - 1) * (n - 2) * x ^ 2 * (1 - x) ^ (2 * n - 5) ≤ n * n * x ^ 2 :=
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr₀ hr₁)).trans (by gcongr <;> linarith)
  -- Bernoulli's inequality
  have hb := one_add_mul_le_pow (a := -x) (by linarith) (n - 1)
  rw [Nat.cast_pred (by omega), ← sub_eq_add_neg] at hb
  linear_combination 3 * he + he₂ + hb + hx₀

/-- The square root in the bound for the number of isolated vertices, for a mean degree `d`. -/
private theorem sqrt_add_sq_le {d s v ρ : ℝ} (hd : 0 < d) (hs : 0 < s) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hv : v ≤ s ^ 2 / ρ * (2 + d ^ 2)) : √(v + s ^ 2) ≤ √π * ((1 + d) * s / ρ) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h₁ : s ^ 2 ≤ s ^ 2 / ρ := le_div_self (sq_nonneg s) hρ₀ hρ₁
  calc v + s ^ 2 ≤ s ^ 2 / ρ * (2 + d ^ 2) + s ^ 2 / ρ := by gcongr
    _ ≤ s ^ 2 / ρ * (3 * (1 + d) ^ 2) := by
        rw [← mul_add_one]
        gcongr
        nlinarith
    _ ≤ s ^ 2 / ρ * (3 * (1 + d) ^ 2) / ρ := le_div_self (by positivity) hρ₀ hρ₁
    _ ≤ s ^ 2 / ρ * (π * (1 + d) ^ 2) / ρ := by
        gcongr
        exact pi_gt_three.le
    _ = _ := by
        rw [mul_pow, Real.sq_sqrt pi_pos.le]
        ring

/-- The bound for the number of isolated vertices, simplified: `x` is the edge probability, `s²` the
variance, `v` stands for the variance of the number of vertices of degree one and `E` for the second
moment of the increment of the coupling. -/
private theorem rate_le {s v E : ℝ} (hn : 0 < n) (hx₀ : 0 < x) (hx₁ : x < 1) (hs : 0 < s)
    (hlow : (n : ℝ) ^ 2 * x * (1 - x) ^ (2 * n - 3) ≤ s ^ 2)
    (hv : v ≤ n * (n * x) * (2 + (n * x) ^ 2)) (hE : E ≤ n * x * (n * x + 4)) :
    n * (1 - x) ^ (n - 1) / s ^ 2 * √(2 / π) * (√2 / n) * √(v + s ^ 2) +
        n * (1 - x) ^ (n - 1) / s ^ 3 * E ≤
      3 * (n * x + 2) / ((1 - x) ^ (2 * n - 3) * s) := by
  have hr₀ : 0 < 1 - x := sub_pos.2 hx₁
  have hr₁ : 1 - x ≤ 1 := sub_le_self 1 hx₀.le
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hμ : n * (1 - x) ^ (n - 1) ≤ (n : ℝ) :=
    mul_le_of_le_one_right hn'.le (pow_le_one₀ hr₀.le hr₁)
  have hρ₀ : 0 < (1 - x) ^ (2 * n - 3) := pow_pos hr₀ _
  have hρ₁ : (1 - x) ^ (2 * n - 3) ≤ 1 := pow_le_one₀ hr₀.le hr₁
  generalize (1 - x) ^ (2 * n - 3) = ρ at *
  have hns : n * (n * x) ≤ s ^ 2 / ρ := by
    rw [le_div_iff₀ hρ₀]
    linear_combination hlow
  have hd : 0 < n * x := by positivity
  have hroot := sqrt_add_sq_le hd hs hρ₀ hρ₁ (hv.trans (by gcongr))
  calc _ ≤ n / s ^ 2 * √(2 / π) * (√2 / n) * (√π * ((1 + n * x) * s / ρ)) +
        n * (1 - x) ^ (n - 1) / s ^ 3 * (n * x * (n * x + 4)) := by gcongr
    _ ≤ n / s ^ 2 * √(2 / π) * (√2 / n) * (√π * ((1 + n * x) * s / ρ)) +
        n / s ^ 3 * (n * x * (n * x + 4)) := by gcongr
    _ = √2 * √2 * (1 + n * x) / (ρ * s) + n * (n * x) * (n * x + 4) / s ^ 3 := by
        have := Real.sqrt_pos.2 pi_pos
        rw [Real.sqrt_div zero_le_two]
        field_simp
    _ = 2 * (1 + n * x) / (ρ * s) + n * (n * x) * (n * x + 4) / s ^ 3 := by
        rw [Real.mul_self_sqrt zero_le_two]
    _ ≤ 2 * (1 + n * x) / (ρ * s) + s ^ 2 / ρ * (n * x + 4) / s ^ 3 := by gcongr
    _ = _ := by
        field_simp
        ring

end Rate

/-- **The rate of the normal approximation of the number of isolated vertices.** On `n ≥ 2`
vertices and for `0 < p < 1`, the standardized number of isolated vertices of `G(V, p)`, with
standard deviation `s`, is within `3 (n p + 2) / ((1 - p) ^ (2 n - 3) s)` of the standard normal
law in the `1`-Wasserstein distance. -/
theorem wassersteinEDist_isolatedCount_le_div [Nontrivial V] (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) :
    wassersteinEDist 1 (G(V, p).map fun G ↦
        ((G.isolatedCount : ℝ) - Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)) /
          √Var[fun G ↦ (G.isolatedCount : ℝ); G(V, p)])
        (gaussianReal 0 1) ≤
      ENNReal.ofReal (3 * (Fintype.card V * p + 2) / ((1 - p : ℝ) ^ (2 * Fintype.card V - 3) *
        √Var[fun G ↦ (G.isolatedCount : ℝ); G(V, p)])) := by
  have hv := variance_isolatedCount_pos (V := V) p hp₀ hp₁
  have hlow := card_sq_mul_le_variance_isolatedCount (V := V) p
  have hs := Real.sqrt_pos.2 hv
  have hs2 := Real.sq_sqrt hv.le
  refine (wassersteinEDist_isolatedCount_le p hs (hs2.trans (variance_isolatedCount p))).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hn : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hV := leafCount_variance_le hn hp₀.le hp₁.le
  have hE := increment_sq_le hn hp₀.le hp₁.le
  set s := √Var[fun G ↦ (G.isolatedCount : ℝ); G(V, p)]
  rw [← hs2] at hlow
  exact rate_le (by omega) hp₀ hp₁ hs hlow hV hE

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

/-- **The rate for bounded mean degree.** On `n ≥ 2` vertices and for `0 < p ≤ 1 / 2`, the
standardized number of isolated vertices of `G(V, p)`, with standard deviation `s`, is within
`3 (n p + 2) e ^ (4 n p) / s` of the standard normal law in the `1`-Wasserstein distance. This
bound is of order `1 / s` as long as `n p` is bounded. -/
theorem wassersteinEDist_isolatedCount_le_exp_div [Nontrivial V] (hp₀ : 0 < (p : ℝ))
    (hp : (p : ℝ) ≤ 1 / 2) :
    wassersteinEDist 1 (G(V, p).map fun G ↦
        ((G.isolatedCount : ℝ) - Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)) /
          √Var[fun G ↦ (G.isolatedCount : ℝ); G(V, p)])
        (gaussianReal 0 1) ≤
      ENNReal.ofReal (3 * (Fintype.card V * (p : ℝ) + 2) * exp (4 * (Fintype.card V * (p : ℝ))) /
        √Var[fun G ↦ (G.isolatedCount : ℝ); G(V, p)]) := by
  have hp₁ : (p : ℝ) < 1 := by linarith
  have hs := Real.sqrt_pos.2 (variance_isolatedCount_pos (V := V) p hp₀ hp₁)
  have hρ := exp_neg_le_one_sub_pow hp₀.le hp (Fintype.card V)
  refine (wassersteinEDist_isolatedCount_le_div p hp₀ hp₁).trans (ENNReal.ofReal_le_ofReal ?_)
  calc _ ≤ 3 * (Fintype.card V * (p : ℝ) + 2) / (exp (-(4 * (Fintype.card V * (p : ℝ)))) *
        √Var[fun G ↦ (G.isolatedCount : ℝ); G(V, p)]) := by gcongr
    _ = _ := by
        rw [exp_neg]
        field_simp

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
  have hlim : Tendsto (fun i ↦ ENNReal.ofReal (3 * (K + 2) * exp (4 * K) /
      √((Fintype.card (V i) : ℝ) ^ 2 * p i * exp (-(4 * K))))) l (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal
      ((tendsto_sqrt_atTop.comp (h.atTop_mul_const (exp_pos _))).const_div_atTop _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hK, h.eventually_gt_atTop 1, h.eventually_ge_atTop (2 * K ^ 2)] with i hi h₁ h₂
  have hp₀' : 0 ≤ (p i : ℝ) := unitInterval.nonneg (p i)
  have hp₀ : 0 < (p i : ℝ) := hp₀'.lt_of_ne' fun h0 ↦ by norm_num [h0] at h₁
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
  have hK₀ : 0 ≤ K := (by positivity : 0 ≤ (Fintype.card (V i) : ℝ) * p i).trans hi
  have hρ := exp_neg_le_one_sub_pow hp₀' hp (Fintype.card (V i))
  have hlow := card_sq_mul_le_variance_isolatedCount (V := V i) (p i)
  refine (wassersteinEDist_isolatedCount_le_exp_div (p i) hp₀ hp).trans
    (ENNReal.ofReal_le_ofReal ?_)
  gcongr
  refine le_trans ?_ hlow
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

end TauCeti.Probability

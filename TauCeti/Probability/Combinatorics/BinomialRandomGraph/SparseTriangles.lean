/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.TriangleCount
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecialFunctions.Choose

/-!
# Triangles of `G(n, p)` at the threshold `p = c / n`

Let `T` be the number of triangles of the binomial random graph `G(V, p)` on `n` vertices, with mean
`E T = C(n, 3) p³`. This file describes `T` at the threshold, where `n → ∞` and `n p → c`.

* The mean and the variance of `T` both tend to `c³ / 6`, as they would for Poisson laws.
* With `λ = E T`, the bound `2 (1 - e^(-λ)) (p³ + 3 (n - 3) p² (1 - p))` of
  `TauCeti.Probability.tvDist_triangleCount_le` for the distance between the law of `T` and the
  Poisson law of mean `λ`, multiplied by `n`, tends to `6 c² (1 - e^(-c³ / 6))`. So it is of order
  `1 / n`.

The graphs live on finite vertex types `V i` indexed along any filter.

## Main results

* `SimpleGraph.tendsto_integral_triangleCount_nhds` and
  `SimpleGraph.tendsto_variance_triangleCount_nhds`: the limits of the mean and the variance;
* `SimpleGraph.tendsto_card_mul_two_mul_one_sub_exp_mul`: the order of the Poisson approximation
  bound.

## References

* P. Erdős and A. Rényi, *On the evolution of random graphs*, Publ. Math. Inst. Hung. Acad. Sci. 5
  (1960), 17–61, for the threshold.
* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293, Theorem 4.15,
  for the Poisson approximation bound.
-/

public section

open Filter MeasureTheory ProbabilityTheory unitInterval
open scoped Topology

namespace SimpleGraph

variable {ι : Type*} {l : Filter ι} {V : ι → Type*} [∀ i, Fintype (V i)] {p : ι → I}
  {c : ℝ} (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
  (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i) l (𝓝 c))

include hV h

/-- If `n → ∞` and `n p` converges, then `p → 0`. -/
private theorem tendsto_coe_nhds_zero : Tendsto (fun i ↦ (p i : ℝ)) l (𝓝 0) :=
  tendsto_zero_of_isBoundedUnder_smul_of_tendsto_cobounded
    (f := fun i ↦ (Fintype.card (V i) : ℝ)) h.norm.isBoundedUnder_le
    (tendsto_natCast_atTop_cobounded.comp hV)

/-- **The mean number of triangles at the threshold.** If `n → ∞` and `n p → c`, the mean number of
triangles of `G(V, p)` tends to `c³ / 6`. -/
theorem tendsto_integral_triangleCount_nhds :
    Tendsto (fun i ↦ ∫ G, (G.triangleCount : ℝ) ∂G(V i, p i)) l (𝓝 (c ^ 3 / 6)) := by
  have hlim := TauCeti.tendsto_choose_div_pow_of_tendsto_div (a := fun i ↦ Fintype.card (V i))
    (b := fun i ↦ (p i : ℝ)⁻¹) (by simpa using h) (by simpa using tendsto_coe_nhds_zero hV h) 3
  simpa [integral_triangleCount, Nat.factorial] using hlim

/-- **The variance of the number of triangles at the threshold.** If `n → ∞` and `n p → c`, the
variance of the number of triangles of `G(V, p)` tends to `c³ / 6`, the limit of the mean. -/
theorem tendsto_variance_triangleCount_nhds :
    Tendsto (fun i ↦ Var[fun G ↦ (G.triangleCount : ℝ); G(V i, p i)]) l (𝓝 (c ^ 3 / 6)) := by
  have hp := tendsto_coe_nhds_zero hV h
  -- `3 (n - 3) p² (1 - p) = 3 (n p - 3 p) p (1 - p)`
  have hlim := (tendsto_integral_triangleCount_nhds hV h).mul
    (((hp.pow 3).const_sub 1).add ((((h.sub (hp.const_mul 3)).const_mul 3).mul hp).mul
      (hp.const_sub 1)))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_zero, add_zero,
    mul_one] at hlim
  refine hlim.congr fun i ↦ ?_
  rw [variance_triangleCount, integral_triangleCount]
  ring

/-- **The Poisson approximation bound at the threshold is of order `1 / n`.** For the number `T` of
triangles of `G(V, p)`, with mean `λ = C(n, 3) p³`, the quantity
`2 (1 - e^(-λ)) (p³ + 3 (n - 3) p² (1 - p))` is the bound of
`TauCeti.Probability.tvDist_triangleCount_le` for the distance to the Poisson law of mean `λ`. If
`n → ∞` and `n p → c`, its product with `n` tends to `6 c² (1 - e^(-c³ / 6))`. -/
theorem tendsto_card_mul_two_mul_one_sub_exp_mul :
    Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) *
      (2 * (1 - Real.exp (-((Fintype.card (V i)).choose 3 * (p i : ℝ) ^ 3))) *
        ((p i : ℝ) ^ 3 + 3 * ((Fintype.card (V i) : ℝ) - 3) * (p i : ℝ) ^ 2 * (1 - p i)))) l
      (𝓝 (6 * c ^ 2 * (1 - Real.exp (-(c ^ 3 / 6))))) := by
  have hp := tendsto_coe_nhds_zero hV h
  have hμ := tendsto_integral_triangleCount_nhds hV h
  simp only [integral_triangleCount] at hμ
  -- `n (p³ + 3 (n - 3) p² (1 - p)) = n p · p² + 3 n p (n p - 3 p) (1 - p)`
  have hlim := (((hμ.neg.rexp).const_sub 1).const_mul 2).mul ((h.mul (hp.pow 2)).add
    (((h.const_mul 3).mul (h.sub (hp.const_mul 3))).mul (hp.const_sub 1)))
  refine (hlim.congr fun i ↦ by ring).trans_eq ?_
  congr 1
  ring

end SimpleGraph

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.TriangleCount
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecialFunctions.Choose

/-!
# Triangles of `G(n, p)` at the threshold `p = c / n`

Let `T` be the number of triangles of the binomial random graph `G(V, p)` on `n` vertices, with mean
`E T = C(n, 3) p³`. At the threshold, where `n → ∞` and `n p → c`, the mean and the variance of `T`
both tend to `c³ / 6`, as they would for Poisson laws. The Poisson limit itself, and the order of
the Poisson approximation bound, are in `TauCeti.Probability.Approximation.Poisson.TriangleCount`.

The graphs live on finite vertex types `V i` indexed along any filter.

## Main results

* `SimpleGraph.tendsto_integral_triangleCount_nhds` and
  `SimpleGraph.tendsto_variance_triangleCount_nhds`: the limits of the mean and the variance.

## References

* P. Erdős and A. Rényi, *On the evolution of random graphs*, Publ. Math. Inst. Hung. Acad. Sci. 5
  (1960), 17–61, for the threshold.
-/

public section

open Filter MeasureTheory ProbabilityTheory unitInterval
open scoped Topology

namespace SimpleGraph

variable {ι : Type*} {l : Filter ι} {V : ι → Type*} [∀ i, Fintype (V i)] {p : ι → I}
  {c : ℝ} (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
  (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i) l (𝓝 c))

include hV h

/-- **The mean number of triangles at the threshold.** If `n → ∞` and `n p → c`, the mean number of
triangles of `G(V, p)` tends to `c³ / 6`. -/
theorem tendsto_integral_triangleCount_nhds :
    Tendsto (fun i ↦ ∫ G, (G.triangleCount : ℝ) ∂G(V i, p i)) l (𝓝 (c ^ 3 / 6)) := by
  simpa [integral_triangleCount, Nat.factorial] using
    TauCeti.tendsto_choose_mul_pow_of_tendsto_mul hV h 3

/-- **The variance of the number of triangles at the threshold.** If `n → ∞` and `n p → c`, the
variance of the number of triangles of `G(V, p)` tends to `c³ / 6`, the limit of the mean. -/
theorem tendsto_variance_triangleCount_nhds :
    Tendsto (fun i ↦ Var[fun G ↦ (G.triangleCount : ℝ); G(V i, p i)]) l (𝓝 (c ^ 3 / 6)) := by
  have hp : Tendsto (fun i ↦ (p i : ℝ)) l (𝓝 0) :=
    tendsto_zero_of_isBoundedUnder_smul_of_tendsto_cobounded (f := fun i ↦ (Fintype.card (V i) : ℝ))
      h.norm.isBoundedUnder_le (tendsto_natCast_atTop_cobounded.comp hV)
  -- `3 (n - 3) p² (1 - p) = 3 (n p - 3 p) p (1 - p)`
  have hlim := (tendsto_integral_triangleCount_nhds hV h).mul
    (((hp.pow 3).const_sub 1).add ((((h.sub (hp.const_mul 3)).const_mul 3).mul hp).mul
      (hp.const_sub 1)))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_zero, add_zero,
    mul_one] at hlim
  refine hlim.congr fun i ↦ ?_
  rw [variance_triangleCount, integral_triangleCount]
  ring

end SimpleGraph

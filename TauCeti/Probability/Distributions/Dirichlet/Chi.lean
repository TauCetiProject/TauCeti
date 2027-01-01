/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Factorization

/-!
# Chi variables times Dirichlet vectors

Let `w` be a Dirichlet vector with parameters `aᵢ` and let `b` be an independent chi variable with
`2 ∑ᵢ aᵢ` degrees of freedom. Then `b²` has a Gamma law whose shape is the sum of the parameters, so
the coordinates of `b² w` are independent Gamma variables with shapes `aᵢ`.

If every `2 aᵢ` is a positive integer, then this describes a standard Gaussian vector split into
blocks of `2 aᵢ` coordinates: `b` has the law of its length, and `wᵢ` that of the sum of the squares
of the coordinates in the `i`-th block of its direction. In general there is no such vector.

## Main results

* `TauCeti.Probability.map_sq_mul_prod_chiMeasure_dirichletMeasure`: the law of `b² w`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The square of a chi variable of scale `s` with `2 ∑ᵢ aᵢ` degrees of freedom, times an
independent Dirichlet vector with parameters `aᵢ`, is a vector of independent Gamma variables with
shapes `aᵢ` and rate `1 / (2 s²)`. -/
theorem map_sq_mul_prod_chiMeasure_dirichletMeasure {a : ι → ℝ} {s : ℝ} (ha : ∀ i, 0 < a i)
    (hs : 0 < s) :
    ((chiMeasure (2 * ∑ i, a i) s).prod (dirichletMeasure a)).map (fun z i ↦ z.1 ^ 2 * z.2 i) =
      Measure.pi fun i ↦ gammaMeasure (a i) (1 / (2 * s ^ 2)) := by
  have hsum : 0 < 2 * ∑ i, a i :=
    mul_pos two_pos (Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty)
  have := isProbabilityMeasure_chiMeasure hsum.le hs
  have := isProbabilityMeasure_dirichletMeasure ha
  have h := chiMeasure_map_sq_eq_gammaMeasure hsum hs
  rw [mul_div_cancel_left₀ _ two_ne_zero] at h
  rw [← map_mul_prod_gammaMeasure_dirichletMeasure ha (by positivity), ← h,
    ← Measure.map_id (μ := dirichletMeasure a), Measure.map_prod_map _ _ (by fun_prop)
      measurable_id, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_id]
  rfl

end TauCeti.Probability

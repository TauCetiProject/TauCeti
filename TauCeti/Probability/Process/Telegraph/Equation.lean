/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Telegraph.KacSystem

/-!
# Kac's telegraph equation for a fixed initial direction

Let `X^c` be the telegraph position with initial sign `1` and signed speed `c`.
For independent measurable holding times with exponential law of rate `a` and a twice
continuously differentiable real function `f`, write `u_c(t, x) = E f(x + X^c_t)`.
Kac's first-order system (`TauCeti.Probability.hasDerivWithinAt_integral_comp_telegraphPosition`)
gives the time derivative

`v_c = c E f′(x + X^c_t) + a (u_(-c) - u_c)`.

Then `TauCeti.Probability.hasDerivWithinAt_telegraph_equation_one` gives
`∂_t v_c = c² E f''(x + X^c_t) - 2a v_c` for `t ≥ 0`, with right derivatives at zero.
By `TauCeti.Probability.hasDerivAt_deriv_integral_comp_add_telegraphPosition`, this is the
telegraph equation `∂²_t u_c + 2a ∂_t u_c = c² ∂²_x u_c`.

For the tests `sin(ξx)` and `cos(ξx)`, the spatial derivative satisfies `∂²_x u_c = -ξ² u_c`,
so the equation reduces to `∂²_t u_c + 2a ∂_t u_c + c² ξ² u_c = 0` at each fixed `x`.

## References

* Mark Kac, *A stochastic model related to the telegrapher's equation*, Rocky Mountain J. Math.
  4 (1974), no. 3, 497–510, doi:10.1216/RMJ-1974-4-3-497.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Kac's telegraph equation.** For independent measurable holding times with exponential law
of rate `a`, initial sign `1` and a twice continuously differentiable `f`, let `v_c` be the time
derivative of `u_c(t, x) = E f(x + X^c_t)` given by Kac's first-order system. For every signed
speed `c` and time `t ≥ 0`, the time derivative of `v_c` is `c² E f''(x + X^c_t) - 2a v_c(t, x)`.
Both time derivatives are taken from the right at zero. -/
theorem hasDerivWithinAt_telegraph_equation_one
    {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {a : ℝ≥0}
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure a) P)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (c x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ c * ∫ ω, deriv f (x + telegraphPosition c (fun _ ↦ 1) T s ω) ∂P +
        a * (∫ ω, f (x + telegraphPosition (-c) (fun _ ↦ 1) T s ω) ∂P -
          ∫ ω, f (x + telegraphPosition c (fun _ ↦ 1) T s ω) ∂P))
      (c ^ 2 * ∫ ω, deriv (deriv f) (x + telegraphPosition c (fun _ ↦ 1) T t ω) ∂P -
        2 * a * (c * ∫ ω, deriv f (x + telegraphPosition c (fun _ ↦ 1) T t ω) ∂P +
          a * (∫ ω, f (x + telegraphPosition (-c) (fun _ ↦ 1) T t ω) ∂P -
            ∫ ω, f (x + telegraphPosition c (fun _ ↦ 1) T t ω) ∂P))) (Ici 0) t := by
  have htime (v : ℝ) :=
    hasDerivWithinAt_integral_comp_telegraphPosition hT hindep hlaw hf.of_succ v x ht
  have htransport :=
    hasDerivWithinAt_integral_comp_telegraphPosition hT hindep hlaw hf.deriv' c x ht
  have hswitch := (htime (-c)).fun_sub (htime c)
  refine ((htransport.const_mul c).fun_add (hswitch.const_mul (a : ℝ))).congr_deriv ?_
  -- The two contributions involving the spatial derivative at speed `-c` cancel.
  rw [neg_neg]
  ring

end TauCeti.Probability

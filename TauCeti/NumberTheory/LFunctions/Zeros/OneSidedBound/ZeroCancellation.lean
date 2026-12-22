/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Poles

/-!
# A two-sided bound for `R_q` makes the zeros of the two families cancel

Let `d` be an odd prime, `χ_K = (· / d)`, `q` coprime to `d`, and `R_q` the remainder
`TauCeti.OneSidedBound.primeRemainder d q`. The function
`TauCeti.OneSidedBound.primeRemainderTransform d q`, evaluated at `s`, continues the Laplace
transform of `u ↦ R_q(exp u)` evaluated at `s - 1`. At `ρ ≠ 0, 1` its residue is
`Σ_ψ (ord_ρ E_ψ - ord_ρ E_{ψχ_K}) / (φ(q) ρ (1 - ρ))`, and at `1` it is analytic. If
`|R_q(y)| ≤ C y^(β - 1)` for all large `y`, the two-sided Landau theorem shows that the
transform has no pole in `Re s > β`, so these residues vanish there: counted with multiplicity,
the zeros of the `L(s, ψ)` and of the `L(s, ψχ_K)`, `ψ` running over the Dirichlet characters
modulo `q`, agree at every `ρ ≠ 0` with `Re ρ > β`. If `β ≥ 0`, every such `ρ` is nonzero. So a
two-sided bound for one `d` gives equality of total multiplicities: at such a `ρ`, no `L(s, ψ)`
vanishes if and only if no `L(s, ψχ_K)` vanishes, so nonvanishing of either family transfers to
the other.

## Main results

* `sum_analyticOrderNatAt_LFunction_eq_sum_quadraticTwist_of_eventually_abs_le` (in the
  namespace `TauCeti.OneSidedBound`): under the two-sided bound, the total orders of vanishing of
  the `L(·, ψ)` and of the `L(·, ψχ_K)` agree at every `ρ ≠ 0` with `Re ρ > β`.

## Related results

The analytic input is
`TauCeti.OneSidedBound.analyticAt_and_hasLaplace_primeRemainderTransform_of_eventually_abs_le`,
the two-sided form of
`TauCeti.OneSidedBound.analyticAt_and_hasLaplace_primeRemainderTransform_of_eventually_le`, and
the pole structure is `TauCeti.OneSidedBound.analyticAt_primeRemainderTransform_iff`.
-/

public section

open DirichletCharacter Filter

namespace TauCeti.OneSidedBound

variable {d q : ℕ} [Fact d.Prime] [NeZero q]

/-- **Cancellation of zeros under a two-sided bound.** Let `d` be an odd prime coprime to `q`.
If `|R_q(x)| ≤ C x^(β - 1)` for all large `x`, then at every `ρ ≠ 0` with `Re ρ > β`, the sum
over the Dirichlet characters `ψ` modulo `q` of the orders of vanishing of `L(·, ψ)` at `ρ` equals
that of `L(·, ψχ_K)`. At `ρ = 1` both sums are `0`, the order of the principal L-function at its
pole being `0` by the convention of `analyticOrderAt`; at `ρ ≠ 1` these orders are the
meromorphic orders, by `DirichletCharacter.meromorphicOrderAt_LFunction_eq_analyticOrderNatAt`.
The same holds for the entire functions `E_ψ`, which have the same orders
(`DirichletCharacter.analyticOrderNatAt_entireLFunction`). -/
theorem sum_analyticOrderNatAt_LFunction_eq_sum_quadraticTwist_of_eventually_abs_le
    (hd : d ≠ 2) (hc : q.Coprime d) {β C : ℝ}
    (hR : ∀ᶠ x : ℝ in atTop, |primeRemainder d q x| ≤ C * x ^ (β - 1)) {ρ : ℂ}
    (hρ : β < ρ.re) (h₀ : ρ ≠ 0) :
    ∑ ψ : DirichletCharacter ℂ q, analyticOrderNatAt ψ.LFunction ρ =
      ∑ ψ : DirichletCharacter ℂ q, analyticOrderNatAt (quadraticTwist d ψ).LFunction ρ := by
  simpa only [DirichletCharacter.analyticOrderNatAt_entireLFunction] using
    (analyticAt_primeRemainderTransform_iff d q h₀).mp
      (analyticAt_and_hasLaplace_primeRemainderTransform_of_eventually_abs_le d q hd hc hR hρ).1

end TauCeti.OneSidedBound

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.BirthDeath
public import TauCeti.Probability.Queueing.ErlangLoss

/-!
# The stationary law of the Erlang loss system

The Erlang loss system M/M/c/c has `c` servers and no waiting room. Customers arrive as a
Poisson process of rate `λ`, a customer who finds every server busy is lost, and the service times
are independent exponential times of rate `μ`, independent of the arrivals. The number of busy
servers is a birth-death chain on `{0, 1, ..., c}` with birth rates `λ` and death rates `n μ`. For
`λ ≥ 0` and `μ > 0`, its stationary law is the truncated Poisson law `erlangLaw c (λ / μ)`.

## Main results

* `TauCeti.productWeight_erlang`: the product weights of this generator are `(λ / μ)ⁿ / n!`.
* `TauCeti.stationary_iff_eq_erlangLaw`: for `λ ≥ 0` and `μ > 0`, the truncated Poisson law with
  load `λ / μ` is the unique stationary probability vector of the birth-death generator with
  birth rates `λ` and death rates `n μ`.

## References

* M. Zukerman, *Introduction to Queueing Theory and Stochastic Teletraffic Models*,
  arXiv:1307.2968, §8.2 (the truncated Poisson law, equations (339)-(344)).
* I. Adan and J. Resing, *Queueing Systems*, lecture notes, Eindhoven University of Technology,
  §11.2 (Example 11.2.1 and equation (11.2)).
* The proofs follow the Engset precedents in `TauCeti.Probability.Queueing.Engset`:
  `TauCeti.stationary_iff_eq_erlangLaw` follows `TauCeti.stationary_iff_eq_engsetLaw`, and
  `TauCeti.productWeight_erlang` comes from `TauCeti.productWeight_linear_death`, as
  `TauCeti.productWeight_engset` does.
-/

public noncomputable section

open Matrix
open scoped Nat

namespace TauCeti

variable {c : ℕ}

/-- The product weights of the Erlang birth-death generator, with birth rates `λ` and death rates
`n μ`, are `(λ / μ)ⁿ / n!`; for `μ = 0` both sides vanish beyond the state `0`. -/
@[simp]
theorem productWeight_erlang (l μ : ℝ) (n : ℕ) :
    productWeight (fun _ ↦ l) (fun k ↦ (k : ℝ) * μ) n = (l / μ) ^ n / n ! := by
  rw [productWeight_linear_death, Finset.prod_const, Finset.card_range]

/-- **Stationary law of the Erlang loss system.** With arrivals at rate `λ ≥ 0` and `c` servers of
rate `μ > 0`, the truncated Poisson law with load `λ / μ` is the unique stationary probability
vector of the birth-death generator on `{0, 1, ..., c}` with birth rates `λ` and death rates
`n μ`. -/
theorem stationary_iff_eq_erlangLaw {l μ : ℝ} (hl : 0 ≤ l) (hμ : 0 < μ) (π : Fin (c + 1) → ℝ) :
    ((∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧
        π ᵥ* birthDeathGenerator c (fun _ ↦ l) (fun k ↦ (k : ℝ) * μ) = 0) ↔
      π = fun i : Fin (c + 1) ↦ erlangLaw c (l / μ) i := by
  rw [stationary_iff_eq_birthDeathLaw (fun _ _ ↦ hl)
    (fun k hk _ ↦ mul_pos (by exact_mod_cast hk) hμ)]
  refine Eq.congr_right (funext fun i ↦ ?_)
  rw [birthDeathLaw_apply, erlangLaw_of_le (Nat.lt_succ_iff.1 i.isLt)]
  simp only [productWeight_erlang, ← Fin.sum_univ_eq_sum_range]

end TauCeti

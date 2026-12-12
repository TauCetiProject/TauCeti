/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Binomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Basic

/-!
# The evaluations `ev_a : Λ_ℤ → A` at small elements of λ-rings

Checks of `TauCeti.SymmetricFunction.plethysm` over `ℤ`, where `f ↦ f[a]` is the evaluation
`ev_a : Λ_ℤ → A` with `ev_a(eₙ) = λⁿ(a)`:

* In `ℤ` with the binomial structure and `a = d ≥ 0`: `ev_d(eₙ) = C(d, n)` and `ev_d(pₙ) = d`,
  and `ev_d` is the evaluation at `d` variables equal to `1`.
* `a = -1` in binomial `ℤ`: `ev(eₙ) = (-1)ⁿ`, `ev(h₁) = -1`, `ev(hₙ) = 0` for `n ≥ 2` and
  `ev(pₙ) = -1`. This is not the evaluation at one variable equal to `-1`, which sends `p₂` to `1`.
* A line element `u` of a pre-λ ring: `ev_u(eₙ) = 0` for `n ≥ 2` and `ev_u(pₙ) = uⁿ`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 8.
-/

public section

namespace TauCeti.Examples

open TauCeti.SymmetricFunction TauCeti.PreLambdaStructure

/-- `ev_d(eₙ) = C(d, n)` in binomial `ℤ`. -/
example (d n : ℕ) :
    plethysm ℤ (binomial ℤ) (d : ℤ) (DirectSum.of _ n (stableEsymm ℤ n)) = d.choose n := by
  rw [plethysm_of_stableEsymm, binomial_lambda_natCast]

/-- `ev_d(pₙ) = d` in binomial `ℤ`, for `n ≠ 0`. -/
example (d : ℕ) {n : ℕ} (hn : n ≠ 0) :
    plethysm ℤ (binomial ℤ) (d : ℤ) (DirectSum.of _ n (stablePsum ℤ hn)) = d := by
  rw [plethysm_of_stablePsum, binomial_adams_apply hn]

/-- In binomial `ℤ`, `ev_d` is the evaluation at `d` variables equal to `1`. -/
example (d : ℕ) : plethysm ℤ (binomial ℤ) (d : ℤ) = eval ℤ (fun _ : Fin d => (1 : ℤ)) := by
  rw [← plethysm_sum_of_isLine _ fun _ => isLine_binomial_one]
  simp

/-- `ev_(-1)(eₙ) = (-1)ⁿ` in binomial `ℤ`. -/
example (n : ℕ) :
    plethysm ℤ (binomial ℤ) (-1) (DirectSum.of _ n (stableEsymm ℤ n)) = (-1) ^ n := by
  rw [plethysm_of_stableEsymm, isLine_binomial_one.lambda_neg]

/-- `ev_(-1)(h₁) = -1` in binomial `ℤ`. -/
example : plethysm ℤ (binomial ℤ) (-1) (DirectSum.of _ 1 (stableHsymm ℤ 1)) = -1 := by
  simp

/-- `ev_(-1)(hₙ) = 0` in binomial `ℤ`, for `n ≥ 2`. -/
example {n : ℕ} (hn : 2 ≤ n) :
    plethysm ℤ (binomial ℤ) (-1) (DirectSum.of _ n (stableHsymm ℤ n)) = 0 := by
  rw [plethysm_of_stableHsymm, neg_neg, isLine_binomial_one.lambda_eq_zero hn, mul_zero]

/-- `ev_(-1)(pₙ) = -1` in binomial `ℤ`, for `n ≠ 0`. -/
example {n : ℕ} (hn : n ≠ 0) :
    plethysm ℤ (binomial ℤ) (-1) (DirectSum.of _ n (stablePsum ℤ hn)) = -1 := by
  rw [plethysm_of_stablePsum, binomial_adams_apply hn]

/-- The evaluation at one variable equal to `-1` sends `p₂` to `1`, not to `ev_(-1)(p₂) = -1`. -/
example : eval ℤ ![(-1 : ℤ)] (DirectSum.of _ 2 (stablePsum ℤ two_ne_zero)) = 1 := by
  simp [MvPolynomial.psum]

/-- `ev_u(eₙ) = 0` for a line element `u` and `n ≥ 2`. -/
example {A : Type*} [CommRing A] {Λ : PreLambdaStructure A} {u : A} (hu : Λ.IsLine u) {n : ℕ}
    (hn : 2 ≤ n) : plethysm ℤ Λ u (DirectSum.of _ n (stableEsymm ℤ n)) = 0 := by
  rw [plethysm_of_stableEsymm, hu.lambda_eq_zero hn]

/-- `ev_u(pₙ) = uⁿ` for a line element `u` and `n ≠ 0`. -/
example {A : Type*} [CommRing A] {Λ : PreLambdaStructure A} {u : A} (hu : Λ.IsLine u) {n : ℕ}
    (hn : n ≠ 0) : plethysm ℤ Λ u (DirectSum.of _ n (stablePsum ℤ hn)) = u ^ n := by
  rw [plethysm_of_stablePsum, hu.adams_eq_pow hn]

end TauCeti.Examples

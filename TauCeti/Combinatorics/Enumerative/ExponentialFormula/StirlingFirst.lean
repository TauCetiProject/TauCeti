/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
public import TauCeti.Combinatorics.Enumerative.Stirling.Basic
import TauCeti.RingTheory.PowerSeries.Log.Basic

/-!
# Exponential generating functions of the Stirling numbers of the first kind

Over a commutative `ℚ`-algebra, the columns of the two Stirling triangles of the first kind have
the exponential generating functions

`k! ∑ₙ [n k] Xⁿ / n! = (log (1 / (1 - X)))ᵏ` and `k! ∑ₙ s(n, k) Xⁿ / n! = (log (1 + X))ᵏ`,

where `[n k]` is Mathlib's `Nat.stirlingFirst n k` and `s(n, k) = (-1)^(n - k) [n k]` is
`TauCeti.signedStirlingFirst n k`. The series `log (1 / (1 - X)) = ∑_{n ≥ 1} Xⁿ / n` is written
`PowerSeries.logOf (PowerSeries.mk 1)`, since `mk 1 = ∑ Xⁿ = 1 / (1 - X)`.

Both identities are instances of `TauCeti.factorial_smul_egf_eq_pow` for a triangle `a` with
the recurrence
`a (n + 1) (k + 1) = a n k + c n a n (k + 1)`, for `c = ± 1`: the recurrence says that the column
series `Fₖ` satisfy `(1 - c X) Fₖ₊₁' = Fₖ`, and the series `Lᵏ / k!` satisfy the same equations
when `(1 - c X) L' = 1`.

For `c = 1` the series `L = log (1 / (1 - X))` satisfies `(1 - X) L' = 1` by
`PowerSeries.derivative_logOf_mk_one_mul_one_sub_X`; for `c = -1`, `L = log (1 + X)` satisfies
`(1 + X) L' = 1` by Mathlib's `PowerSeries.derivative_log_mul_one_add_X`. The general passage from
column series to the generating function of the rows, `TauCeti.egf_sum_mul_pow_eq_exp`, then gives
the series of the row polynomials.

## Main results

* `TauCeti.factorial_smul_egf_stirlingFirst`, `TauCeti.factorial_smul_egf_signedStirlingFirst`: the
  column series of the unsigned and of the signed numbers; `TauCeti.egf_stirlingFirst` states both.
* `TauCeti.egf_sum_stirlingFirst_mul_pow`, `TauCeti.egf_sum_signedStirlingFirst_mul_pow`: the
  series of the row polynomials, `exp (y log (1 / (1 - X)))` and `exp (y log (1 + X))`.

## References

* R. L. Graham, D. E. Knuth and O. Patashnik, *Concrete Mathematics*, second edition,
  Addison-Wesley, 1994, (7.50) and (7.55), p. 352.
* Ch. A. Charalambides, *Enumerative Combinatorics*, Chapman & Hall/CRC, 2002, Theorem 8.3, (8.16),
  p. 282, and Corollary 8.1, (8.18), p. 283.
* B. Braams, `lean-COMB`, file `COMB/Stirling/GeneratingFunction.lean`,
  <https://github.com/bjbraams/lean-COMB>, from which the unsigned case is adapted.
-/

public section

open Finset PowerSeries

open scoped Nat

namespace TauCeti

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- **Exponential generating function of the unsigned Stirling numbers of the first kind**
(Graham–Knuth–Patashnik, (7.50); Charalambides, (8.18)). For every `k`,
`k! ∑ₙ [n k] Xⁿ / n! = (log (1 / (1 - X)))ᵏ`. -/
theorem factorial_smul_egf_stirlingFirst (k : ℕ) :
    (k ! : ℚ) • egf (fun n ↦ (Nat.stirlingFirst n k : A)) = logOf (mk 1 : A⟦X⟧) ^ k :=
  factorial_smul_egf_eq_pow (fun n k ↦ (Nat.stirlingFirst n k : A)) 1 _
    (constantCoeff_logOf (by simp)) (by simpa using derivative_logOf_mk_one_mul_one_sub_X)
    (by simp) (by simp [Nat.stirlingFirst_succ_zero]) (by simp [Nat.stirlingFirst_zero_succ])
    (fun n k ↦ by simp [Nat.stirlingFirst_succ_succ, add_comm]) k

/-- **Exponential generating function of the signed Stirling numbers of the first kind**
(Charalambides, (8.16)). For every `k`, `k! ∑ₙ s(n, k) Xⁿ / n! = (log (1 + X))ᵏ`. -/
theorem factorial_smul_egf_signedStirlingFirst (k : ℕ) :
    (k ! : ℚ) • egf (fun n ↦ (signedStirlingFirst n k : A)) = log A ^ k :=
  factorial_smul_egf_eq_pow (fun n k ↦ (signedStirlingFirst n k : A)) (-1) _
    constantCoeff_log (by simpa using derivative_log_mul_one_add_X (A := A))
    (by simp) (by simp) (by simp)
    (fun n k ↦ by simp [signedStirlingFirst_succ_succ, sub_eq_add_neg]) k

/-- The exponential generating functions of the Stirling numbers of the first kind:
`k! ∑ₙ [n k] Xⁿ / n! = (log (1 / (1 - X)))ᵏ` and `k! ∑ₙ s(n, k) Xⁿ / n! = (log (1 + X))ᵏ`. -/
theorem egf_stirlingFirst (k : ℕ) :
    (k ! : ℚ) • egf (fun n ↦ (Nat.stirlingFirst n k : A)) = logOf (mk 1 : A⟦X⟧) ^ k ∧
      (k ! : ℚ) • egf (fun n ↦ (signedStirlingFirst n k : A)) = log A ^ k :=
  ⟨factorial_smul_egf_stirlingFirst k, factorial_smul_egf_signedStirlingFirst k⟩

/-- **Bivariate generating function of the unsigned Stirling numbers of the first kind**
(Graham–Knuth–Patashnik, (7.55)): `∑ₙ (∑ₖ [n k] yᵏ) Xⁿ / n! = exp (y log (1 / (1 - X)))`, the series
`(1 - X)^(-y)`. -/
theorem egf_sum_stirlingFirst_mul_pow (y : A) :
    egf (fun n ↦ ∑ k ∈ range (n + 1), (Nat.stirlingFirst n k : A) * y ^ k) =
      (exp A).subst (y • logOf (mk 1 : A⟦X⟧)) :=
  egf_sum_mul_pow_eq_exp (fun n k ↦ (Nat.stirlingFirst n k : A)) _
    (constantCoeff_logOf (by simp)) factorial_smul_egf_stirlingFirst y

/-- **Bivariate generating function of the signed Stirling numbers of the first kind**:
`∑ₙ (∑ₖ s(n, k) yᵏ) Xⁿ / n! = exp (y log (1 + X))`, the series `(1 + X)^y`. -/
theorem egf_sum_signedStirlingFirst_mul_pow (y : A) :
    egf (fun n ↦ ∑ k ∈ range (n + 1), (signedStirlingFirst n k : A) * y ^ k) =
      (exp A).subst (y • log A) :=
  egf_sum_mul_pow_eq_exp (fun n k ↦ (signedStirlingFirst n k : A)) _ constantCoeff_log
    factorial_smul_egf_signedStirlingFirst y

end TauCeti

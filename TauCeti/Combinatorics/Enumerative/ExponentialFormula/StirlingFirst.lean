/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
public import TauCeti.Combinatorics.Enumerative.Stirling.Basic
import TauCeti.Data.Nat.Factorial.Field
import TauCeti.RingTheory.PowerSeries.Log.Basic

/-!
# Exponential generating functions of the Stirling numbers of the first kind

Over a commutative `ℚ`-algebra, the columns of the two Stirling triangles of the first kind have
the exponential generating functions

`k! ∑ₙ [n k] Xⁿ / n! = (log (1 / (1 - X)))ᵏ` and `k! ∑ₙ s(n, k) Xⁿ / n! = (log (1 + X))ᵏ`,

where `[n k]` is Mathlib's `Nat.stirlingFirst n k` and `s(n, k) = (-1)^(n - k) [n k]` is
`TauCeti.signedStirlingFirst n k`. The series `log (1 / (1 - X)) = ∑_{n ≥ 1} Xⁿ / n` is written
`PowerSeries.logOf (PowerSeries.mk 1)`, since `mk 1 = ∑ Xⁿ = 1 / (1 - X)`.

Both identities are instances of one statement about a triangle `a` with the recurrence
`a (n + 1) (k + 1) = a n k + c n a n (k + 1)`, for `c = ± 1`: the recurrence says that the column
series `Fₖ` satisfy `(1 - c X) Fₖ₊₁' = Fₖ`, and the series `Lᵏ / k!` satisfy the same equations
when `(1 - c X) L' = 1`.

A general step passes from such column series to the generating function of the rows: if `L` has no
constant term and `k! ∑ₙ a(n, k) Xⁿ / n! = Lᵏ` for every `k`, then
`∑ₙ (∑_{k ≤ n} a(n, k) yᵏ) Xⁿ / n! = exp (y L)` for every `y`.

## Main results

* `TauCeti.egf_sum_mul_pow_eq_exp`: the passage from columns to rows.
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
  <https://github.com/bjbraams/lean-COMB>, from which the unsigned case and the passage from
  columns to rows are adapted.
-/

public section

open Finset PowerSeries

open scoped Nat

namespace TauCeti

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- **From columns to rows.** Let `L` be a power series without constant term such that
`k! ∑ₙ a(n, k) Xⁿ / n! = Lᵏ` for every `k`. Then `∑ₙ (∑_{k ≤ n} a(n, k) yᵏ) Xⁿ / n! = exp (y L)`
for every `y`. -/
theorem egf_sum_mul_pow_eq_exp (a : ℕ → ℕ → A) (L : A⟦X⟧) (hL : constantCoeff L = 0)
    (h : ∀ k, (k ! : ℚ) • egf (fun n ↦ a n k) = L ^ k) (y : A) :
    egf (fun n ↦ ∑ k ∈ range (n + 1), a n k * y ^ k) = (exp A).subst (y • L) := by
  ext n
  rw [coeff_subst_eq_sum_range (exp A) (g := y • L) (by simp [hL]), coeff_egf, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [smul_pow, ← h k, coeff_smul, coeff_smul, coeff_egf, coeff_exp, Algebra.smul_def (k ! : ℚ),
    map_natCast, smul_eq_mul, smul_eq_mul]
  linear_combination (-(algebraMap ℚ A (1 / n !) * a n k * y ^ k)) *
    Nat.algebraMap_one_div_mul_natCast_factorial (K := ℚ) (A := A) k

/-- The column series of a triangle with the recurrence
`a (n + 1) (k + 1) = a n k + c n a n (k + 1)` and the boundary values `a 0 0 = 1`, `a (n + 1) 0 = 0`
and `a 0 (k + 1) = 0` are the powers `Lᵏ / k!` of the series `L` with `L(0) = 0` and
`(1 - c X) L' = 1`. -/
private theorem factorial_smul_egf_eq_pow (a : ℕ → ℕ → A) (c : A) (L : A⟦X⟧)
    (hL : constantCoeff L = 0) (hdL : d⁄dX L * (1 - C c * X) = 1) (h00 : a 0 0 = 1)
    (hn0 : ∀ n, a (n + 1) 0 = 0) (h0k : ∀ k, a 0 (k + 1) = 0)
    (hrec : ∀ n k, a (n + 1) (k + 1) = a n k + c * n * a n (k + 1)) (k : ℕ) :
    (k ! : ℚ) • egf (fun n ↦ a n k) = L ^ k := by
  have : HasUniqueDiv A := .of_module_rat A
  induction k with
  | zero =>
    ext n
    cases n <;> simp [h00, hn0, coeff_one]
  | succ k ih =>
    -- The recurrence of the triangle as a differential equation.
    have hcol : d⁄dX (egf fun n ↦ a n (k + 1)) * (1 - C c * X) = egf fun n ↦ a n k := by
      have hX : d⁄dX (egf fun n ↦ a n (k + 1)) * X = egf fun n ↦ n * a n (k + 1) := by
        ext (_ | n)
        · simp
        · rw [coeff_succ_mul_X, coeff_derivative, coeff_egf, coeff_egf]
          push_cast
          ring
      rw [mul_sub, mul_one, mul_left_comm, hX, derivative_egf]
      ext n
      simp only [map_sub, coeff_C_mul, coeff_egf, hrec]
      ring
    have hfac : ((k + 1) ! : ℚ) • egf (fun n ↦ a n (k + 1)) =
        ((k + 1 : ℕ) : A⟦X⟧) * ((k ! : ℚ) • egf fun n ↦ a n (k + 1)) := by
      rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.factorial_succ, Nat.cast_mul]
    have hunit : IsUnit (1 - C c * X : A⟦X⟧) := .of_mul_eq_one_right _ hdL
    refine derivative.ext (hunit.mul_right_cancel ?_) (by simp [hL, h0k])
    rw [hfac, Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, smul_eq_mul,
      Derivation.map_smul_of_tower, derivative_pow, add_tsub_cancel_right, mul_assoc,
      smul_mul_assoc, hcol, ih]
    linear_combination (-((k + 1 : ℕ) : A⟦X⟧) * L ^ k) * hdL

/-- The derivative of `log (1 / (1 - X))` is the inverse of `1 - X`. -/
private theorem derivative_logOf_mk_one_mul_one_sub_X :
    d⁄dX (logOf (mk 1 : A⟦X⟧)) * (1 - X) = 1 := by
  have hlog := logDeriv_mul (mk 1 : A⟦X⟧) (by simp)
  have hgeom : (mk 1 : A⟦X⟧) * (1 - X) = 1 := mk_one_mul_one_sub_eq_one A
  have hder := congrArg (d⁄dX) hgeom
  rw [Derivation.leibniz, map_sub, derivative_X, Derivation.map_one_eq_zero, smul_eq_mul,
    smul_eq_mul] at hder
  rw [logDeriv_def] at hlog
  linear_combination (1 - d⁄dX (logOf (mk 1 : A⟦X⟧)) * (1 - X)) * hgeom +
    (1 - X) ^ 2 * hlog + (1 - X) * hder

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

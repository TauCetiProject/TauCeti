/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.EulerProduct.SymPower
public import TauCeti.NumberTheory.LucasSequence.Basic
public import TauCeti.RingTheory.PowerSeries.EvalAt

/-!
# The local Rankin–Selberg factor of a `GL₂` recurrence

Let `u : ℕ → R` obey the `GL₂` Hecke recurrence `u (n + 2) = P u (n + 1) - Q u n` with
`u 0 = 1` and `u 1 = P`, so that `u n = lucasU P Q (n + 1)`. For the Hecke eigenvalues
`u n = a(pⁿ)` of a cusp form at a prime `p`, the parameters are `P = a(p)` and the second Euler
coefficient `Q`. The generating function of the squares `u n ^ 2` is rational:

`(1 - (P² - Q) X + Q (P² - Q) X² - Q³ X³) ∑ₙ u n ² Xⁿ = 1 + Q X`.

If `P = α + β` and `Q = α β`, the cubic factor is the symmetric square Euler factor
`(1 - α² X)(1 - α β X)(1 - β² X)` (`TauCeti.symPowerEulerFactor_two`). This is the local
Rankin–Selberg identity behind `∑ a(n)² n^(-s) = ζ(s) L(s, Sym² f) / ζ(2 s)` in the unitary
normalization `Q = 1`, where the right side is `1 + X = (1 - X²) / (1 - X)`.

The identity holds over every commutative ring. Evaluated at a point `x` of a complete normed
commutative ring at which `∑ₙ u n ² xⁿ` converges absolutely, it gives
`symPowerEulerFactor 2 α β x * ∑' n, u n ^ 2 * x ^ n = 1 + α β x`.

## Main results

* `TauCeti.mk_lucasU_succ_sq_mul_eq`: the generating function identity in terms of `P` and `Q`.
* `TauCeti.mk_lucasU_succ_sq_mul_symPowerEulerPolynomial_two`: the same identity with the
  symmetric square Euler polynomial of `α` and `β`.
* `TauCeti.symPowerEulerFactor_two_mul_tsum_lucasU_succ_sq`: its evaluation at a point of
  absolute convergence.

## References

* R. A. Rankin, *Contributions to the theory of Ramanujan's function τ(n) and similar arithmetical
  functions. I.*, Proc. Cambridge Philos. Soc. **35** (1939), 351–356.
* R. Holowinsky and K. Soundararajan, *Mass equidistribution for Hecke eigenforms*, Ann. of Math.
  **172** (2010), §2, (2.1)–(2.2).
-/

public section

open PowerSeries

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- **The generating function of the squares of a Lucas sequence.** For the shifted Lucas sequence
`u n = lucasU P Q (n + 1)`, which obeys `u (n + 2) = P u (n + 1) - Q u n` with `u 0 = 1` and
`u 1 = P`,
`(∑ₙ u n ² Xⁿ) (1 - (P² - Q) X + Q (P² - Q) X² - Q³ X³) = 1 + Q X` in `R⟦X⟧`. -/
theorem mk_lucasU_succ_sq_mul_eq (P Q : R) :
    mk (fun n ↦ lucasU P Q (n + 1) ^ 2) *
        (1 - C (P ^ 2 - Q) * X + C (Q * (P ^ 2 - Q)) * X ^ 2 - C (Q ^ 3) * X ^ 3) =
      1 + C Q * X := by
  set F := mk fun n ↦ lucasU P Q (n + 1) ^ 2
  set a := P ^ 2 - Q
  set b := Q * (P ^ 2 - Q)
  set c := Q ^ 3
  -- Multiplying by `X ^ j` shifts the coefficients, so the coefficient of `X ^ (m + 3)` is the
  -- third-order recurrence for the squares, which `lucasU_add_two` reduces to a polynomial
  -- identity in `lucasU P Q m` and `lucasU P Q (m + 1)`.
  have hF : F * (1 - C a * X + C b * X ^ 2 - C c * X ^ 3) =
      F - C a * (F * X ^ 1) + C b * (F * X ^ 2) - C c * (F * X ^ 3) := by
    ring
  rw [hF]
  ext n
  simp only [F, map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X]
  rcases n with _ | _ | _ | m <;> simp [a, b, c, lucasU_two] <;> ring

/-- **The local Rankin–Selberg identity for the symmetric square.** For `P = α + β` and
`Q = α β`, the cubic factor of `TauCeti.mk_lucasU_succ_sq_mul_eq` is the symmetric square Euler
polynomial `(1 - α² X)(1 - α β X)(1 - β² X)`:
`(∑ₙ lucasU P Q (n + 1) ² Xⁿ) (1 - α² X)(1 - α β X)(1 - β² X) = 1 + α β X`. -/
theorem mk_lucasU_succ_sq_mul_symPowerEulerPolynomial_two (α β : R) :
    mk (fun n ↦ lucasU (α + β) (α * β) (n + 1) ^ 2) * (symPowerEulerPolynomial 2 α β : R⟦X⟧) =
      1 + C (α * β) * X := by
  rw [← mk_lucasU_succ_sq_mul_eq, symPowerEulerPolynomial_eq_symPowerEulerFactor,
    symPowerEulerFactor_two]
  congr 1
  simp only [← Polynomial.C_add, ← Polynomial.C_mul, ← Polynomial.C_pow, ← Polynomial.C_sub,
    Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X]

/-- **The local Rankin–Selberg identity at a point.** Let `x` be a point of a complete normed
commutative ring at which the series `∑ₙ lucasU (α + β) (α β) (n + 1) ² xⁿ` converges absolutely.
Then its sum times the symmetric square Euler factor `(1 - α² x)(1 - α β x)(1 - β² x)` is
`1 + α β x`. -/
theorem symPowerEulerFactor_two_mul_tsum_lucasU_succ_sq {A : Type*} [NormedCommRing A]
    [CompleteSpace A] {α β x : A}
    (h : Summable fun n ↦ ‖lucasU (α + β) (α * β) (n + 1) ^ 2 * x ^ n‖) :
    symPowerEulerFactor 2 α β x * ∑' n, lucasU (α + β) (α * β) (n + 1) ^ 2 * x ^ n =
      1 + α * β * x := by
  have hF : Summable fun n ↦
      ‖coeff n (mk fun n ↦ lucasU (α + β) (α * β) (n + 1) ^ 2) • x ^ n‖ := by
    simpa only [coeff_mk, smul_eq_mul] using h
  have key := congrArg (evalAt · x) (mk_lucasU_succ_sq_mul_symPowerEulerPolynomial_two α β)
  have hrhs : (1 + C (α * β) * X : A⟦X⟧) =
      ((1 + Polynomial.C (α * β) * Polynomial.X : Polynomial A) : A⟦X⟧) := by
    simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_one, Polynomial.coe_C,
      Polynomial.coe_X]
  rw [evalAt_mul_of_summable_norm hF (summable_norm_coeff_coe_smul_pow _ x), evalAt_coe,
    hrhs, evalAt_coe, Polynomial.coe_aeval_eq_eval,
    eval_symPowerEulerPolynomial, evalAt_def] at key
  simpa [mul_comm, smul_eq_mul] using key

end TauCeti

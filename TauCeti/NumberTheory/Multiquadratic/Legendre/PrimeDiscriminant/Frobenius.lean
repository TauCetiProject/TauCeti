/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Character
public import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Frobenius

/-!
# Frobenius on the square root of a prime-discriminant radicand

Let `P` be a prime discriminant and `x` a square root of its radicand in a field of characteristic
zero. At every rational prime `q` not dividing `P`, an arithmetic Frobenius fixes `x` exactly when
the character `primeDiscriminantCharFun P` attached to `P` takes the value `1` at `q`. This is the
form in which the genus characters of a quadratic field meet the Galois action on its genus field.

The statement makes no parity assumption on `q`. It is the case of the radicand of `P` in the
Kronecker-symbol criterion `isArithFrobAt_apply_sqrt_eq_self_iff_kroneckerSym`: the fundamental
discriminant of the radicand is `P`, and `primeDiscriminantCharFun P` is the Kronecker symbol of `P`
(`primeDiscriminantCharFun_eq_kroneckerSym`).

See D. A. Cox, *Primes of the Form x² + ny²*, §5.A and §6.A.

## Main results

* `TauCeti.Multiquadratic.isArithFrobAt_apply_sqrt_primeDiscriminantRadicand_eq_self_iff`: a
  Frobenius at a prime `q ∤ P` fixes `√(primeDiscriminantRadicand P)` exactly when the character
  of `P` is `1` at `q`.
-/

public section

open NumberField Ideal

namespace TauCeti.Multiquadratic

/-- **Frobenius acts on the square root of the radicand of `P` by the character of the prime
discriminant `P`.** Let `K` be a field of characteristic zero, `P` a prime discriminant, and `x ∈ K`
a square root of the radicand of `P`. For a rational prime `q` not dividing `P` (including `q = 2`
when `P` is odd), an arithmetic Frobenius `σ` at an ideal of `𝓞 K` above `q` fixes `x` exactly when
`primeDiscriminantCharFun P q = 1`. -/
theorem isArithFrobAt_apply_sqrt_primeDiscriminantRadicand_eq_self_iff
    {K : Type*} [Field K] [CharZero K] {P : ℤ} (hP : IsPrimeDiscriminant P)
    {q : ℕ} [Fact q.Prime] (hq : ¬ (q : ℤ) ∣ P)
    {x : K} (hx : x ^ 2 = algebraMap ℤ K (primeDiscriminantRadicand P))
    (Q : Ideal (𝓞 K)) [Q.LiesOver (span {(q : ℤ)})]
    {σ : K ≃ₐ[ℚ] K} (hσ : IsArithFrobAt ℤ σ Q) :
    σ x = x ↔ primeDiscriminantCharFun P q = 1 := by
  have hPd := fundamentalDiscriminant_primeDiscriminantRadicand hP
  rw [isArithFrobAt_apply_sqrt_eq_self_iff_kroneckerSym (by rwa [hPd]) hx Q hσ, hPd,
    primeDiscriminantCharFun_eq_kroneckerSym hP]

end TauCeti.Multiquadratic

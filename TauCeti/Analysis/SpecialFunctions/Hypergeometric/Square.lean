/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Gauss
public import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Terminating.Basic
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.EvalAt
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The square of a Gauss function

For all parameters `a`, `b`, `c` such that no denominator vanishes, the square of a Gauss
hypergeometric function is a power series whose coefficients are terminating `₄F₃` sums at `1`
(DLMF 16.12.3):

```text
F(a, b; c; z)² = ∑ₖ (2a)ₖ (2b)ₖ (c - 1/2)ₖ / ((c)ₖ (2c - 1)ₖ k!) ·
  ₄F₃(-k/2, (1 - k)/2, a + b - c + 1/2, 1/2; a + 1/2, b + 1/2, 3/2 - k - c; 1) zᵏ,   |z| < 1.
```

For `c = a + b + 1/2` the inner sum is `1`, and the formula is Clausen's formula.

## The proof

The symmetric square of Gauss's differential equation is a third-order equation for the square; it
gives a three-term recurrence for the coefficients `yₙ` of the square. On the other side,
`(c)ₙ (2c - 1)ₙ` times the claimed coefficient is a sum `∑ⱼ K(n, j)`, `2j ≤ n`, of terms without
the denominators that depend on `a`, `b` and `c`. These terms satisfy

```text
(n + 2) K(n + 2, j) - q(n + 1) K(n + 1, j) + l(n) K(n, j) = G(n, j + 1) - G(n, j),
```

where `G(n, 0) = 0` and `G(n, j + 1)` is an explicit polynomial times `K(n, j)`. The sum over `j`
is the recurrence of `(c)ₙ (2c - 1)ₙ yₙ`, and the two sides agree for `n = 0` and `n = 1`.

## Main results

* `TauCeti.coeff_mk_ordinaryHypergeometricCoefficient_sq_recurrence`: the recurrence of the
  coefficients of the square of the Gauss series.
* `TauCeti.mk_ordinaryHypergeometricCoefficient_sq_eq_mk_terminatingSum`: the formula for formal
  power series over a field of characteristic zero.
* `TauCeti.hasSum_ordinaryHypergeometric_sq_terminatingSum`: the formula on the open unit ball of a
  complete normed division algebra over `ℝ` or `ℂ`.
* `Complex.hasSum_gaussHypergeometric_sq`: the formula for the function `F({a, b}; {c}; ·)`.

## References

* NIST Digital Library of Mathematical Functions, 16.12.3, <https://dlmf.nist.gov/16.12.E3>.
-/

public section

open Finset
open scoped Nat

namespace TauCeti

variable {K : Type*} [Field K]

/-! ### The recurrence of the coefficients of the square -/

section Recurrence

open _root_.PowerSeries

/-- The coefficients `yₙ` of the square of the Gauss series `∑ (a)ₙ (b)ₙ / ((c)ₙ n!) Xⁿ` satisfy a
three-term recurrence. It is the coefficient form of the symmetric square of Gauss's equation. -/
theorem coeff_mk_ordinaryHypergeometricCoefficient_sq_recurrence [CharZero K] (a b : K) {c : K}
    (hc : ∀ k : ℕ, c ≠ -k) (n : ℕ) :
    (n + 2) * (c + n + 1) * (2 * c + n) *
          coeff (n + 2) (mk (ordinaryHypergeometricCoefficient a b c) ^ 2) -
        (2 * (n + 1) ^ 3 + 3 * (a + b + c - 1) * (n + 1) ^ 2 +
          (4 * a * b + 4 * a * c + 4 * b * c - 3 * a - 3 * b - c + 1) * (n + 1) +
          2 * a * b * (2 * c - 1)) *
          coeff (n + 1) (mk (ordinaryHypergeometricCoefficient a b c) ^ 2) +
      (2 * a + n) * (2 * b + n) * (a + b + n) *
        coeff n (mk (ordinaryHypergeometricCoefficient a b c) ^ 2) = 0 := by
  have hu := mk_ordinaryHypergeometricCoefficient_gaussEquation_eulerOperator a b c
    fun k hk => hc k (by rw [hk, neg_neg])
  generalize mk (ordinaryHypergeometricCoefficient a b c) = u at hu ⊢
  -- The Euler operator `θ = X * d⁄dX`, as a derivation `D`
  obtain ⟨D, hD⟩ : ∃ D : Derivation K K⟦X⟧ K⟦X⟧, ∀ f, X * d⁄dX f = D f :=
    ⟨(X : K⟦X⟧) • d⁄dX, fun f => rfl⟩
  have hDC (k : K) : D (C k) = 0 := by rw [← hD, derivative_C, mul_zero]
  have hDX : D X = X := by rw [← hD, derivative_X, mul_one]
  have hcoeff (m : ℕ) (f : K⟦X⟧) : coeff m (D f) = m * coeff m f := by
    rw [← hD, coeff_X_mul_derivative]
  simp only [hD] at hu
  have hu' := congrArg D hu
  simp only [map_add, Derivation.leibniz, smul_eq_mul, hDC, hDX, mul_zero, add_zero] at hu'
  have h1 : D (u ^ 2) = C 2 * (u * D u) := by
    rw [sq, Derivation.leibniz, smul_eq_mul, map_ofNat]; ring
  have h2 : D (D (u ^ 2)) = C 2 * (D u ^ 2 + u * D (D u)) := by
    rw [h1]; simp only [Derivation.leibniz, smul_eq_mul, hDC]; ring
  have h3 : D (D (D (u ^ 2))) = C 2 * (3 * D u * D (D u) + u * D (D (D u))) := by
    rw [h2, sq]; simp only [map_add, Derivation.leibniz, smul_eq_mul, hDC]; ring
  have hY : D (D (D (u ^ 2))) + C (3 * (c - 1)) * D (D (u ^ 2)) +
        C (2 * (c - 1) ^ 2) * D (u ^ 2) -
      X * (C 2 * D (D (D (u ^ 2))) + C (3 * (a + b + c - 1)) * D (D (u ^ 2)) +
        C (4 * a * b + 4 * a * c + 4 * b * c - 3 * a - 3 * b - c + 1) * D (u ^ 2) +
        C (2 * a * b * (2 * c - 1)) * u ^ 2) +
      X * (X * (D (D (D (u ^ 2))) + C (3 * (a + b)) * D (D (u ^ 2)) +
        C (2 * (a + b) ^ 2 + 4 * (a * b)) * D (u ^ 2) +
        C (4 * (a * b) * (a + b)) * u ^ 2)) = 0 := by
    rw [h3, h2, h1]
    simp only [map_mul, map_sub, map_add, map_pow, map_ofNat, map_one] at hu hu' ⊢
    linear_combination (2 * (1 - X) * u) * hu' +
      (6 * (1 - X) * D u + (4 * (C c - 1 - X * (C a + C b)) + 2 * X) * u) * hu
  have h := congrArg (coeff (n + 2)) hY
  simp only [LinearMap.map_add, LinearMap.map_sub, coeff_succ_X_mul, coeff_C_mul, hcoeff,
    map_zero] at h
  push_cast at h
  linear_combination h

end Recurrence

/-! ### The terms of the finite sum and their telescoping relation -/

/-- The term of index `j` in the finite sum for `(c)ₙ (2c - 1)ₙ yₙ`, where `n = 2j + m`. -/
private noncomputable def squareTerm (a b c : K) (j m : ℕ) : K :=
  (-1) ^ j * (ascPochhammer K j).eval a * (ascPochhammer K j).eval b *
      (ascPochhammer K j).eval (a + b - c + 1 / 2) * (ascPochhammer K (j + m)).eval (c - 1 / 2) *
      (ascPochhammer K m).eval (2 * a + 2 * j) * (ascPochhammer K m).eval (2 * b + 2 * j) *
      (2 * j)! / (m ! * (j ! : K) ^ 2)

/-- The step `m → m + 1` in the terms. -/
private theorem succ_mul_squareTerm_succ [CharZero K] (a b c : K) (j m : ℕ) :
    (m + 1) * squareTerm a b c j (m + 1) =
      (c - 1 / 2 + j + m) * (2 * a + 2 * j + m) * (2 * b + 2 * j + m) *
        squareTerm a b c j m := by
  have hm : (m : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
  simp only [squareTerm, ← add_assoc, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  generalize (m ! : K) = M
  generalize (j ! : K) = J
  generalize ((2 * j)! : K) = f
  generalize (ascPochhammer K j).eval a = P
  generalize (ascPochhammer K j).eval b = Q
  generalize (ascPochhammer K j).eval (a + b - c + 1 / 2) = R
  generalize (ascPochhammer K (j + m)).eval (c - 1 / 2) = S
  generalize (ascPochhammer K m).eval (2 * a + 2 * j) = A
  generalize (ascPochhammer K m).eval (2 * b + 2 * j) = B
  generalize (-1 : K) ^ j = s
  rw [← mul_div_assoc, ← mul_div_assoc, mul_assoc _ M, mul_div_mul_left _ _ hm]
  ring

/-- The factor `r` of the telescoping certificate `G(n, j + 1) = r(n, j) K(n, j)`. -/
private def certificateFactor (a b c : K) (n j : ℕ) : K :=
  (2 * j + 1) * (2 * c + n - 1) * (a + b - c + 1 / 2 + j) * (2 * a + n) * (2 * b + n) / 2

private theorem certificateFactor_two_mul_add_add_one (a b c : K) (j m : ℕ) :
    certificateFactor a b c (2 * j + (m + 1)) j = (2 * j + 1) * (2 * c + 2 * j + m) *
      (a + b - c + 1 / 2 + j) * (2 * a + 2 * j + m + 1) * (2 * b + 2 * j + m + 1) / 2 := by
  rw [certificateFactor]
  push_cast
  ring

/-- `(x)ₘ₊₁ (x + m + 1) = x (x + 1) (x + 2)ₘ`. -/
private theorem ascPochhammer_succ_eval_mul_add (x : K) (m : ℕ) :
    (ascPochhammer K (m + 1)).eval x * (x + m + 1) =
      x * (x + 1) * (ascPochhammer K m).eval (x + 2) := by
  have h := ascPochhammer_succ_eval (m + 1) x
  rw [ascPochhammer_succ_eval_left, ascPochhammer_succ_eval_left, add_assoc,
    one_add_one_eq_two] at h
  push_cast at h
  linear_combination -h

/-- The step `(j, m + 1) → (j + 1, m)` in the terms. -/
private theorem succ_mul_certificateFactor_mul_squareTerm [CharZero K] (a b c : K) (j m : ℕ) :
    (m + 1) * (certificateFactor a b c (2 * j + (m + 1)) j * squareTerm a b c j (m + 1)) =
      -((j + 1) * (2 * c + 2 * j + m) * (2 * a + 2 * j + 1) * (2 * b + 2 * j + 1) *
        squareTerm a b c (j + 1) m) := by
  have hm : (m : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
  have hj : (j : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
  have ha := ascPochhammer_succ_eval_mul_add (2 * a + 2 * j) m
  have hb := ascPochhammer_succ_eval_mul_add (2 * b + 2 * j) m
  have hshift (x : K) : 2 * x + 2 * ((j + 1 : ℕ) : K) = 2 * x + 2 * j + 2 := by push_cast; ring
  have hfac : (2 * (j + 1))! = 2 * (j + 1) * ((2 * j + 1) * (2 * j)!) := by
    rw [mul_add_one, Nat.factorial_succ, Nat.factorial_succ]
  have hsucc : j + 1 + m = j + (m + 1) := by omega
  rw [← mul_add 2 a] at ha
  rw [← mul_add 2 b] at hb
  simp only [squareTerm, certificateFactor_two_mul_add_add_one, hshift, hsucc]
  simp only [hfac, ascPochhammer_succ_eval j, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat, pow_succ (-1 : K)]
  -- With every factor an atom, both sides are monomials.
  rw [← mul_add 2 a, ← mul_add 2 b]
  generalize (ascPochhammer K (m + 1)).eval (2 * (a + j)) = A at ha ⊢
  generalize (ascPochhammer K (m + 1)).eval (2 * (b + j)) = B at hb ⊢
  generalize (ascPochhammer K m).eval (2 * (a + j) + 2) = A' at ha ⊢
  generalize (ascPochhammer K m).eval (2 * (b + j) + 2) = B' at hb ⊢
  generalize 2 * (a + (j : K)) + m + 1 = x at ha ⊢
  generalize 2 * (b + (j : K)) + m + 1 = y at hb ⊢
  generalize 2 * (a + (j : K)) + 1 = x' at ha ⊢
  generalize 2 * (b + (j : K)) + 1 = y' at hb ⊢
  generalize a + (j : K) = p at ha ⊢
  generalize b + (j : K) = q at hb ⊢
  generalize a + b - c + 1 / 2 + (j : K) = ρ
  generalize 2 * c + 2 * (j : K) + m = γ
  generalize 2 * (j : K) + 1 = δ
  generalize (j : K) + 1 = j' at hj ⊢
  generalize (m : K) + 1 = m' at hm ⊢
  have hAB := congrArg₂ (· * ·) ha hb
  generalize (ascPochhammer K j).eval a = P
  generalize (ascPochhammer K j).eval b = Q
  generalize (ascPochhammer K j).eval (a + b - c + 1 / 2) = R
  generalize (ascPochhammer K (j + (m + 1))).eval (c - 1 / 2) = S
  generalize ((2 * j)! : K) = f
  generalize (m ! : K) = M
  generalize (j ! : K) = J
  generalize (-1 : K) ^ j = s
  have e₁ : m' * (m' * M * J ^ 2)⁻¹ = (M * J ^ 2)⁻¹ := by
    rw [mul_assoc, mul_inv, mul_inv_cancel_left₀ hm]
  have e₂ : j' ^ 2 * (M * (j' * J) ^ 2)⁻¹ = (M * J ^ 2)⁻¹ := by
    rw [mul_pow, mul_left_comm, mul_inv, mul_inv_cancel_left₀ (pow_ne_zero 2 hj)]
  rw [div_eq_mul_inv _ (m' * M * J ^ 2), div_eq_mul_inv _ (M * (j' * J) ^ 2)]
  generalize (m' * M * J ^ 2)⁻¹ = I₁ at e₁ ⊢
  generalize (M * (j' * J) ^ 2)⁻¹ = I₂ at e₂ ⊢
  generalize (M * J ^ 2)⁻¹ = I at e₁ e₂
  linear_combination
    (δ * γ * ρ / 2 * (s * P * Q * R * S * f)) * (A * x * (B * y) * e₁ + I * hAB) -
    (2 * δ * γ * ρ * x' * y' * p * q * A' * B' * (s * P * Q * R * S * f)) * e₂

/-- The step `(j, 0) → (j + 1, 0)` in the terms. -/
private theorem certificateFactor_mul_squareTerm_zero [CharZero K] (a b c : K) (j : ℕ) :
    certificateFactor a b c (2 * j) j * squareTerm a b c j 0 =
      -(2 * (j + 1) * squareTerm a b c (j + 1) 0) := by
  have hj : (j : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
  have hfac : (2 * (j + 1))! = (2 * j + 2) * ((2 * j + 1) * (2 * j)!) := by
    rw [mul_add_one, Nat.factorial_succ, Nat.factorial_succ]
  simp only [squareTerm, certificateFactor, hfac, add_zero, ascPochhammer_succ_eval,
    ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, one_mul, mul_one]
  generalize (j ! : K) = J
  have e : ((j : K) + 1) ^ 2 * (((j + 1) * J) ^ 2)⁻¹ = (J ^ 2)⁻¹ := by field_simp
  simp only [div_eq_mul_inv _ (_ ^ 2), ← e]
  ring

/-- The terms of the finite sum, indexed by `n` and `j`, with the value `0` for `n < 2j`. -/
private noncomputable def squareKernel (a b c : K) (n j : ℕ) : K :=
  if 2 * j ≤ n then squareTerm a b c j (n - 2 * j) else 0

private theorem squareKernel_two_mul_add (a b c : K) (j m : ℕ) :
    squareKernel a b c (2 * j + m) j = squareTerm a b c j m := by
  simp [squareKernel]

private theorem squareKernel_eq_zero (a b c : K) {n j : ℕ} (h : n < 2 * j) :
    squareKernel a b c n j = 0 := by
  simp [squareKernel, h]

/-- The telescoping certificate `G(n, j)`. -/
private noncomputable def squareCertificate (a b c : K) (n : ℕ) : ℕ → K
  | 0 => 0
  | j + 1 => certificateFactor a b c n j * squareKernel a b c n j

/-- The certificate in terms of the term with the same index `j`. -/
private theorem add_two_mul_squareCertificate [CharZero K] (a b c : K) (j m : ℕ) :
    (m + 2) * squareCertificate a b c (2 * j + m) j =
      -(j * (2 * c + 2 * j + m - 1) * (2 * a + 2 * j - 1) * (2 * b + 2 * j - 1) *
        squareTerm a b c j (m + 1)) := by
  cases j with
  | zero => simp [squareCertificate]
  | succ j =>
    have h := succ_mul_certificateFactor_mul_squareTerm a b c j (m + 1)
    have hn : 2 * (j + 1) + m = 2 * j + (m + 1 + 1) := by omega
    rw [hn, squareCertificate, squareKernel_two_mul_add]
    push_cast at h ⊢
    linear_combination h

/-- The middle coefficient of the recurrence, at `t = n + 1`. -/
private def middleCoeff (a b c t : K) : K :=
  2 * t ^ 3 + 3 * (a + b + c - 1) * t ^ 2 +
    (4 * a * b + 4 * a * c + 4 * b * c - 3 * a - 3 * b - c + 1) * t + 2 * a * b * (2 * c - 1)

/-- The last coefficient of the recurrence, after the lower products have been cleared. -/
private def lastCoeff (a b c t : K) : K :=
  (2 * a + t) * (2 * b + t) * (a + b + t) * (c + t) * (2 * c + t - 1)

/-- The telescoping relation for `2j ≤ n`. -/
private theorem squareKernel_telescope_of_le [CharZero K] (a b c : K) (j m : ℕ) :
    ((2 * j + m : ℕ) + 2) * squareKernel a b c (2 * j + m + 2) j -
        middleCoeff a b c ((2 * j + m : ℕ) + 1) * squareKernel a b c (2 * j + m + 1) j +
        lastCoeff a b c (2 * j + m : ℕ) * squareKernel a b c (2 * j + m) j =
      squareCertificate a b c (2 * j + m) (j + 1) - squareCertificate a b c (2 * j + m) j := by
  have h₁ := succ_mul_squareTerm_succ a b c j m
  have h₂ := succ_mul_squareTerm_succ a b c j (m + 1)
  have hG := add_two_mul_squareCertificate a b c j m
  have hm₁ : (m : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
  have hm₂ : (m : K) + 2 ≠ 0 := by exact_mod_cast (m + 1).succ_ne_zero
  -- the two polynomial identities behind the relation
  have h₃ : (2 * j + m + 2) * ((c - 1 / 2 + j + (m + 1)) * (2 * a + 2 * j + (m + 1)) *
        (2 * b + 2 * j + (m + 1))) -
      j * (2 * c + 2 * j + m - 1) * (2 * a + 2 * j - 1) * (2 * b + 2 * j - 1) -
      (m + 2) * middleCoeff a b c (2 * j + m + 1) =
      -((m + 1) * (m + 2) * (2 * c + 2 * j + m - 1) * (a + b + 3 * j + m + 1 / 2)) := by
    rw [middleCoeff]
    ring
  have h₄ : lastCoeff a b c (2 * j + m) - certificateFactor a b c (2 * j + m) j =
      (2 * c + 2 * j + m - 1) * (a + b + 3 * j + m + 1 / 2) *
        ((c - 1 / 2 + j + m) * (2 * a + 2 * j + m) * (2 * b + 2 * j + m)) := by
    rw [lastCoeff, certificateFactor]
    push_cast
    ring
  rw [add_assoc (2 * j) m 2, add_assoc (2 * j) m 1, squareCertificate]
  simp only [squareKernel_two_mul_add]
  push_cast at h₂ ⊢
  generalize squareCertificate a b c (2 * j + m) j = G at hG ⊢
  generalize squareTerm a b c j (m + 2) = T₂ at h₂ ⊢
  generalize squareTerm a b c j (m + 1) = T₁ at h₁ h₂ hG ⊢
  generalize squareTerm a b c j m = T₀ at h₁ ⊢
  generalize middleCoeff a b c (2 * j + m + 1) = q at h₃ ⊢
  generalize lastCoeff a b c (2 * j + m) = l at h₄ ⊢
  generalize certificateFactor a b c (2 * j + m) j = r at h₄ ⊢
  generalize (c - 1 / 2 + j + m) * (2 * a + 2 * j + m) * (2 * b + 2 * j + m) = α at h₁ h₄
  generalize (c - 1 / 2 + j + (m + 1)) * (2 * a + 2 * j + (m + 1)) *
    (2 * b + 2 * j + (m + 1)) = β at h₂ h₃
  generalize (j : K) * (2 * c + 2 * j + m - 1) * (2 * a + 2 * j - 1) * (2 * b + 2 * j - 1) = γ
    at hG h₃
  generalize a + b + 3 * (j : K) + m + 1 / 2 = σ at h₃ h₄
  generalize 2 * c + 2 * (j : K) + m - 1 = ν at h₃ h₄
  refine mul_left_cancel₀ (mul_ne_zero hm₁ hm₂) ?_
  linear_combination ((m + 1) * (2 * j + m + 2)) * h₂ + (m + 1 : K) * hG + ((m + 1) * T₁) * h₃ +
    ((m + 1) * (m + 2) * T₀) * h₄ - ((m + 1) * (m + 2) * ν * σ) * h₁

/-- The telescoping relation at every index. -/
private theorem squareKernel_telescope [CharZero K] (a b c : K) (n j : ℕ) :
    (n + 2) * squareKernel a b c (n + 2) j -
        middleCoeff a b c (n + 1) * squareKernel a b c (n + 1) j +
        lastCoeff a b c n * squareKernel a b c n j =
      squareCertificate a b c n (j + 1) - squareCertificate a b c n j := by
  rcases le_or_gt (2 * j) n with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    exact squareKernel_telescope_of_le a b c j m
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [squareCertificate, squareCertificate, squareKernel_eq_zero a b c h, mul_zero, mul_zero,
    add_zero, zero_sub]
  obtain hn | rfl | rfl : n < 2 * i ∨ n = 2 * i ∨ n = 2 * i + 1 := by omega
  · simp [squareKernel_eq_zero a b c (show n + 2 < 2 * (i + 1) by omega),
      squareKernel_eq_zero a b c (show n + 1 < 2 * (i + 1) by omega),
      squareKernel_eq_zero a b c hn]
  · have h₀ := certificateFactor_mul_squareTerm_zero a b c i
    have h₂ : squareKernel a b c (2 * i + 2) (i + 1) = squareTerm a b c (i + 1) 0 :=
      squareKernel_two_mul_add a b c (i + 1) 0
    have h₁ : squareKernel a b c (2 * i) i = squareTerm a b c i 0 :=
      squareKernel_two_mul_add a b c i 0
    rw [squareKernel_eq_zero a b c (show 2 * i + 1 < 2 * (i + 1) by omega), h₁, h₂, h₀]
    push_cast
    ring
  · have h₀ := succ_mul_certificateFactor_mul_squareTerm a b c i 0
    have hs := succ_mul_squareTerm_succ a b c (i + 1) 0
    have h₃ : squareKernel a b c (2 * i + 1 + 2) (i + 1) = squareTerm a b c (i + 1) 1 :=
      squareKernel_two_mul_add a b c (i + 1) 1
    have h₂ : squareKernel a b c (2 * i + 1 + 1) (i + 1) = squareTerm a b c (i + 1) 0 :=
      squareKernel_two_mul_add a b c (i + 1) 0
    rw [squareKernel_two_mul_add, h₂, h₃]
    simp only [zero_add, middleCoeff] at h₀ hs ⊢
    push_cast at h₀ hs ⊢
    linear_combination (2 * i + 3 : K) * hs + h₀

/-! ### The finite sum -/

/-- The finite sum for `(c)ₙ (2c - 1)ₙ yₙ`. -/
private noncomputable def squareSum (a b c : K) (n : ℕ) : K :=
  ∑ j ∈ range (n + 1), squareKernel a b c n j

private theorem squareSum_eq_sum_range (a b c : K) {n N : ℕ} (h : n < N) :
    squareSum a b c n = ∑ j ∈ range N, squareKernel a b c n j :=
  sum_subset (range_subset_range.2 h) fun j _ hj =>
    squareKernel_eq_zero a b c (by simp only [mem_range] at hj; omega)

private theorem squareSum_recurrence [CharZero K] (a b c : K) (n : ℕ) :
    (n + 2) * squareSum a b c (n + 2) - middleCoeff a b c (n + 1) * squareSum a b c (n + 1) +
      lastCoeff a b c n * squareSum a b c n = 0 := by
  have h := sum_congr (rfl : range (n + 3) = _) fun j _ => squareKernel_telescope a b c n j
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_range_sub,
    ← squareSum_eq_sum_range a b c (by omega), ← squareSum_eq_sum_range a b c (by omega),
    ← squareSum_eq_sum_range a b c (by omega)] at h
  rw [h, squareCertificate, squareCertificate, squareKernel_eq_zero a b c (by omega), mul_zero,
    sub_zero]

/-- The finite sum is `(c)ₙ (2c - 1)ₙ` times the coefficient of the square. -/
private theorem squareSum_eq_mul_coeff [CharZero K] (a b : K) {c : K} (hc : ∀ k : ℕ, c ≠ -k)
    (n : ℕ) :
    squareSum a b c n = (ascPochhammer K n).eval c * (ascPochhammer K n).eval (2 * c - 1) *
      PowerSeries.coeff n (PowerSeries.mk (ordinaryHypergeometricCoefficient a b c) ^ 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [squareSum, squareKernel, squareTerm, sq, ordinaryHypergeometricCoefficient]
  | one =>
    have hc0 : c ≠ 0 := by simpa using hc 0
    rw [squareSum, sum_range_succ, squareKernel_eq_zero a b c (by omega), add_zero]
    simp [squareKernel, squareTerm, sq, ordinaryHypergeometricCoefficient,
      PowerSeries.coeff_one_mul]
    field_simp
    ring
  | more n ih₀ ih₁ =>
    have hS := squareSum_recurrence a b c n
    have hD := coeff_mk_ordinaryHypergeometricCoefficient_sq_recurrence a b hc n
    have hn : (n : K) + 2 ≠ 0 := by exact_mod_cast (n + 1).succ_ne_zero
    rw [ih₀, ih₁] at hS
    refine mul_left_cancel₀ hn ?_
    simp only [ascPochhammer_succ_eval, middleCoeff, lastCoeff, Nat.cast_add, Nat.cast_one]
      at hS ⊢
    linear_combination hS - ((ascPochhammer K n).eval c * (c + n) *
      (ascPochhammer K n).eval (2 * c - 1) * (2 * c - 1 + n)) * hD

/-! ### The terminating hypergeometric sum -/

/-- `(-n/2)ⱼ ((1 - n)/2)ⱼ = n! / (4ʲ (n - 2j)!)` for `n = 2j + m`. -/
private theorem ascPochhammer_eval_neg_half_mul [CharZero K] (j m : ℕ) :
    (ascPochhammer K j).eval (-((2 * j + m : ℕ) : K) / 2) *
        (ascPochhammer K j).eval ((1 - ((2 * j + m : ℕ) : K)) / 2) * (4 ^ j * m !) =
      (2 * j + m)! := by
  have h := ascPochhammer_eval_two_mul (-((2 * j + m : ℕ) : K) / 2) j
  have h₁ : 2 * (-((2 * j + m : ℕ) : K) / 2) = -((2 * j + m : ℕ) : K) := by ring
  have h₂ : -((2 * j + m : ℕ) : K) / 2 + 1 / 2 = (1 - ((2 * j + m : ℕ) : K)) / 2 := by ring
  have h₃ := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (2 * j) m)
  rw [Nat.add_sub_cancel_left] at h₃
  rw [h₁, h₂, ascPochhammer_eval_neg_natCast, pow_mul, neg_one_sq, one_pow, one_mul] at h
  rw [← h₃]
  push_cast at h ⊢
  linear_combination -(m ! : K) * h

/-- The term of index `j` of the terminating sum, multiplied by the outer factors, for
`n = 2j + m`. -/
private theorem mul_terminatingSum_term_eq_squareTerm [CharZero K] {a b c : K}
    (hc : ∀ k : ℕ, c - 1 / 2 ≠ -k) (ha : ∀ k : ℕ, a + 1 / 2 ≠ -k) (hb : ∀ k : ℕ, b + 1 / 2 ≠ -k)
    {j m n : ℕ} (hn : 2 * j + m = n) :
    (ascPochhammer K n).eval (2 * a) * (ascPochhammer K n).eval (2 * b) *
          (ascPochhammer K n).eval (c - 1 / 2) / n ! *
        ((ascPochhammer K j).eval (-(n : K) / 2) * ((ascPochhammer K j).eval ((1 - (n : K)) / 2) *
            ((ascPochhammer K j).eval (a + b - c + 1 / 2) * (ascPochhammer K j).eval (1 / 2))) /
          ((ascPochhammer K j).eval (a + 1 / 2) * ((ascPochhammer K j).eval (b + 1 / 2) *
            (ascPochhammer K j).eval (3 / 2 - (n : K) - c)) * j !)) =
      squareTerm a b c j m := by
  have hA := ascPochhammer_eval_ne_zero ha j
  have hB := ascPochhammer_eval_ne_zero hb j
  have hC : (ascPochhammer K n).eval (c - 1 / 2) ≠ 0 := ascPochhammer_eval_ne_zero hc n
  have h2 (x : K) : (ascPochhammer K n).eval (2 * x) = 4 ^ j * (ascPochhammer K j).eval x *
      (ascPochhammer K j).eval (x + 1 / 2) * (ascPochhammer K m).eval (2 * x + 2 * j) := by
    rw [← hn, ascPochhammer_eval_eq_mul_of_le (2 * x) (Nat.le_add_right (2 * j) m),
      ascPochhammer_eval_two_mul, Nat.add_sub_cancel_left, Nat.cast_mul, Nat.cast_ofNat]
  have hrefl := ascPochhammer_eval_mul_ascPochhammer_eval_one_sub_sub (c - 1 / 2)
    (show j + m ≤ n by omega)
  rw [show n - (j + m) = j by omega,
    show 1 - (n : K) - (c - 1 / 2) = 3 / 2 - (n : K) - c by ring] at hrefl
  have hD : (ascPochhammer K j).eval (3 / 2 - (n : K) - c) ≠ 0 := fun h0 => by
    rw [h0, mul_zero, eq_comm, mul_eq_zero] at hrefl
    exact hrefl.elim (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hC
  have hneg := ascPochhammer_eval_neg_half_mul (K := K) j m
  have hhalf := ascPochhammer_eval_one_half_mul_four_pow_mul_factorial (K := K) j
  have h4 : (4 : K) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
  have hN : (n ! : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have hJ : (j ! : K) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
  have hM : (m ! : K) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  rw [hn] at hneg
  have hC' : (ascPochhammer K n).eval (c - 1 / 2) = (-1) ^ j *
      ((ascPochhammer K (j + m)).eval (c - 1 / 2) *
        (ascPochhammer K j).eval (3 / 2 - (n : K) - c)) := by
    rw [hrefl, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [← hneg] at hN
  rw [h2, h2, squareTerm, hC', ← hneg, ← hhalf]
  generalize (ascPochhammer K j).eval (-(n : K) / 2) = X at hN ⊢
  generalize (ascPochhammer K j).eval ((1 - (n : K)) / 2) = Y at hN ⊢
  generalize (ascPochhammer K j).eval (a + 1 / 2) = A at hA ⊢
  generalize (ascPochhammer K j).eval (b + 1 / 2) = B at hB ⊢
  generalize (ascPochhammer K j).eval (3 / 2 - (n : K) - c) = D at hD ⊢
  have hX : X ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hN)
  have hY : Y ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hN)
  generalize (ascPochhammer K j).eval (a + b - c + 1 / 2) = R
  generalize (ascPochhammer K m).eval (2 * a + 2 * j) = A'
  generalize (ascPochhammer K m).eval (2 * b + 2 * j) = B'
  field_simp

/-! ### The formula -/

/-- **The square of the Gauss series** (DLMF 16.12.3), as an identity of formal power series: if
`2c - 1`, `a + 1/2` and `b + 1/2` are not in `{0, -1, -2, …}`, the coefficient of `Xⁿ` in the square
of `∑ (a)ₙ (b)ₙ / ((c)ₙ n!) Xⁿ` is `(2a)ₙ (2b)ₙ (c - 1/2)ₙ / ((c)ₙ (2c - 1)ₙ n!)` times the
terminating sum `₄F₃(-n/2, (1 - n)/2, a + b - c + 1/2, 1/2; a + 1/2, b + 1/2, 3/2 - n - c; 1)`. The
condition on `2c - 1` implies `c ∉ {0, -1, -2, …}`. -/
theorem mk_ordinaryHypergeometricCoefficient_sq_eq_mk_terminatingSum [CharZero K] {a b c : K}
    (hc : ∀ k : ℕ, 2 * c - 1 ≠ -k) (ha : ∀ k : ℕ, a + 1 / 2 ≠ -k)
    (hb : ∀ k : ℕ, b + 1 / 2 ≠ -k) :
    PowerSeries.mk (ordinaryHypergeometricCoefficient a b c) ^ 2 = PowerSeries.mk fun n : ℕ =>
      (ascPochhammer K n).eval (2 * a) * (ascPochhammer K n).eval (2 * b) *
          (ascPochhammer K n).eval (c - 1 / 2) /
          ((ascPochhammer K n).eval c * (ascPochhammer K n).eval (2 * c - 1) * n !) *
        List.terminatingSum [-(n : K) / 2, (1 - n) / 2, a + b - c + 1 / 2, 1 / 2]
          [a + 1 / 2, b + 1 / 2, 3 / 2 - n - c] n := by
  have hc' (k : ℕ) : c ≠ -k := fun hk =>
    hc (2 * k + 1) (by push_cast; linear_combination 2 * hk)
  have hc₂ (k : ℕ) : c - 1 / 2 ≠ -k := fun hk =>
    hc (2 * k) (by push_cast; linear_combination 2 * hk)
  ext n
  have hC := ascPochhammer_eval_ne_zero hc' n
  have hD := ascPochhammer_eval_ne_zero hc n
  have hCD := mul_ne_zero hC hD
  have hcancel (u v t : K) : (ascPochhammer K n).eval c * (ascPochhammer K n).eval (2 * c - 1) *
      (u / ((ascPochhammer K n).eval c * (ascPochhammer K n).eval (2 * c - 1) * v) * t) =
        u / v * t := by
    rw [← mul_assoc, ← mul_div_assoc, mul_div_mul_left _ _ hCD]
  rw [PowerSeries.coeff_mk, ← mul_right_inj' hCD, ← squareSum_eq_mul_coeff a b hc',
    List.terminatingSum_def, mul_sum, mul_sum, squareSum]
  refine sum_congr rfl fun j _ => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rcases le_or_gt (2 * j) n with hj | hj
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [squareKernel_two_mul_add, hcancel, mul_terminatingSum_term_eq_squareTerm hc₂ ha hb rfl]
  · -- one of the first two upper parameters has a vanishing rising factorial
    have h := ascPochhammer_eval_two_mul (-(n : K) / 2) j
    have h₁ : 2 * (-(n : K) / 2) = -(n : K) := by ring
    have h₂ : -(n : K) / 2 + 1 / 2 = (1 - (n : K)) / 2 := by ring
    rw [h₁, h₂, ascPochhammer_eval_neg_natCast, Nat.choose_eq_zero_of_lt hj, Nat.cast_zero,
      mul_zero, eq_comm, mul_assoc, mul_eq_zero_iff_left (pow_ne_zero _ (by norm_num))] at h
    rw [squareKernel_eq_zero a b c hj, ← mul_assoc ((ascPochhammer K j).eval (-(n : K) / 2)), h]
    simp

section Analytic

variable {𝕂 𝔸 : Type*} [RCLike 𝕂] [NormedDivisionRing 𝔸] [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸]

/-- **The square of a Gauss function** (DLMF 16.12.3) on the open unit ball: if `2c - 1`, `a + 1/2`
and `b + 1/2` are not in `{0, -1, -2, …}`, then `₂F₁(a, b; c; x)²` is for `‖x‖ < 1` the sum of a
power series whose coefficients are terminating `₄F₃` sums at `1`. -/
theorem hasSum_ordinaryHypergeometric_sq_terminatingSum {a b c : 𝕂}
    (hc : ∀ k : ℕ, 2 * c - 1 ≠ -k) (ha : ∀ k : ℕ, a + 1 / 2 ≠ -k)
    (hb : ∀ k : ℕ, b + 1 / 2 ≠ -k) {x : 𝔸} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => ((ascPochhammer 𝕂 n).eval (2 * a) * (ascPochhammer 𝕂 n).eval (2 * b) *
          (ascPochhammer 𝕂 n).eval (c - 1 / 2) /
          ((ascPochhammer 𝕂 n).eval c * (ascPochhammer 𝕂 n).eval (2 * c - 1) * n !) *
        List.terminatingSum [-(n : 𝕂) / 2, (1 - n) / 2, a + b - c + 1 / 2, 1 / 2]
          [a + 1 / 2, b + 1 / 2, 3 / 2 - n - c] n) • x ^ n)
      (₂F₁ a b c x ^ 2) := by
  have hsq := mk_ordinaryHypergeometricCoefficient_sq_eq_mk_terminatingSum hc ha hb
  have hF : Summable fun n =>
      ‖PowerSeries.coeff n (PowerSeries.mk (ordinaryHypergeometricCoefficient a b c)) • x ^ n‖ := by
    simpa only [PowerSeries.coeff_mk] using
      summable_norm_ordinaryHypergeometricCoefficient_smul_pow a b c hx
  have hFx : HasSum (fun n =>
      PowerSeries.coeff n (PowerSeries.mk (ordinaryHypergeometricCoefficient a b c)) • x ^ n)
      (₂F₁ a b c x) := by
    simpa only [PowerSeries.coeff_mk] using hasSum_ordinaryHypergeometric a b c hx
  generalize PowerSeries.mk (ordinaryHypergeometricCoefficient a b c) = F at hsq hF hFx
  have hF₂ : Summable fun n => ‖PowerSeries.coeff n (F * F) • x ^ n‖ :=
    PowerSeries.summable_norm_coeff_mul_smul_pow hF hF
  have h := PowerSeries.hasSum_evalAt_of_summable_norm hF₂
  rw [PowerSeries.evalAt_mul_of_summable_norm hF hF,
    (PowerSeries.hasSum_evalAt_of_summable_norm hF).unique hFx, ← sq, ← sq] at h
  simpa only [hsq, PowerSeries.coeff_mk] using h

end Analytic

end TauCeti

namespace Complex

/-- **The square of a Gauss function** (DLMF 16.12.3): for `|z| < 1`,
`F(a, b; c; z)² = ∑ₖ (2a)ₖ (2b)ₖ (c - 1/2)ₖ / ((c)ₖ (2c - 1)ₖ k!) ·
₄F₃(-k/2, (1 - k)/2, a + b - c + 1/2, 1/2; a + 1/2, b + 1/2, 3/2 - k - c; 1) zᵏ`,
if `2c - 1`, `a + 1/2` and `b + 1/2` are not in `{0, -1, -2, …}`. Then `c` is not in that set
either. -/
theorem hasSum_gaussHypergeometric_sq {a b c : ℂ} (hc : ∀ k : ℕ, 2 * c - 1 ≠ -k)
    (ha : ∀ k : ℕ, a + 1 / 2 ≠ -k) (hb : ∀ k : ℕ, b + 1 / 2 ≠ -k) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => (ascPochhammer ℂ k).eval (2 * a) * (ascPochhammer ℂ k).eval (2 * b) *
          (ascPochhammer ℂ k).eval (c - 1 / 2) /
          ((ascPochhammer ℂ k).eval c * (ascPochhammer ℂ k).eval (2 * c - 1) * (k ! : ℂ)) *
        List.terminatingSum [-(k : ℂ) / 2, (1 - k) / 2, a + b - c + 1 / 2, 1 / 2]
          [a + 1 / 2, b + 1 / 2, 3 / 2 - k - c] k * z ^ k)
      (generalizedHypergeometric {a, b} {c} z ^ 2) := by
  have hc' (k : ℕ) : c ≠ -k := fun hk =>
    hc (2 * k + 1) (by push_cast; linear_combination 2 * hk)
  rw [generalizedHypergeometric_pair_singleton,
    gaussHypergeometric_eq_ordinaryHypergeometric a b hc' hz]
  simpa only [smul_eq_mul] using
    TauCeti.hasSum_ordinaryHypergeometric_sq_terminatingSum hc ha hb hz

end Complex

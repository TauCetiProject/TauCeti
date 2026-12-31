/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.Data.Nat.Cast.Field

/-!
# Clausen's formula

Clausen's formula expresses the square of a Gauss hypergeometric function whose lower parameter is
`a + b + 1/2` as a generalized hypergeometric function `₃F₂`:
`₂F₁(a, b; a + b + 1/2; x)² = ₃F₂(2a, 2b, a + b; 2a + 2b, a + b + 1/2; x)`
(Clausen 1828; DLMF 16.12.2). Comparing coefficients, it says that the Cauchy square of the
coefficients `(a)ₙ (b)ₙ / ((a + b + 1/2)ₙ n!)` of the left side is
`(2a)ₙ (2b)ₙ (a + b)ₙ / ((2a + 2b)ₙ (a + b + 1/2)ₙ n!)`.

The proof is the classical one through differential equations. Write `θ = X * d⁄dX` for the Euler
operator. When `c = a + b + 1/2`, the square `Y = u²` of every formal solution `u` of Gauss's
equation `θ (θ + c - 1) u = X (θ + a) (θ + b) u` satisfies the third-order equation
`θ (θ + c - 1) (θ + 2a + 2b - 1) Y = X (θ + 2a) (θ + 2b) (θ + a + b) Y`; this is a polynomial
identity in `u`, `θ u`, `θ² u` and `θ³ u` once the Gauss equation and its image under `θ` are
used to eliminate `θ² u` and `θ³ u`. The coefficients of this third-order equation satisfy a
first-order recurrence, which determines them from the constant coefficient as long as `2a + 2b`
is not a nonpositive integer. This identifies the square of the Gauss series with the `₃F₂`
series, and the Cauchy product formula turns the identity of formal power series into one of
functions on the open unit ball.

## Main results

* `TauCeti.sq_hypergeometricEquation_of_gaussEquation`: the square of a solution of Gauss's
  equation with `c = a + b + 1/2` solves the third-order `₃F₂` equation.
* `TauCeti.mk_ordinaryHypergeometricCoefficient_sq`: Clausen's formula for formal power series.
* `TauCeti.hasSum_ordinaryHypergeometric_sq`: Clausen's formula on the open unit ball of a complete
  normed algebra over `ℝ` or `ℂ`.
* `TauCeti.ordinaryHypergeometric_sq_eq_regularizedHGFun`: the same identity over `ℂ`, with the
  right side written through the regularized function `Complex.regularizedHGFun`.

## References

* T. Clausen, *Ueber die Fälle, wenn die Reihe von der Form … ein Quadrat von der Form … hat*,
  J. Reine Angew. Math. 3 (1828), 89–91.
* NIST Digital Library of Mathematical Functions, equation 16.12.2.
-/

public section

namespace TauCeti

open _root_.PowerSeries

/-- For any lower parameter, the square of a formal solution of Gauss's equation
satisfies a third-order equation quadratic in `X`, with Euler operator `θ = X * d⁄dX`.
The certificate follows B. Braams, lean-DLMF, GeneralizedHypergeometric/GeneralSquare.lean. -/
theorem symmetricSquareEquation_of_gaussEquation {K : Type*} [CommRing K] {a b c : K}
    {u : K⟦X⟧}
    (hu : X * d⁄dX (X * d⁄dX u) + C (c - 1) * (X * d⁄dX u) =
      X * (X * d⁄dX (X * d⁄dX u) + C (a + b) * (X * d⁄dX u) + C (a * b) * u)) :
    let θ := fun f : K⟦X⟧ => X * d⁄dX f
    θ (θ (θ (u ^ 2))) + C (3 * (c - 1)) * θ (θ (u ^ 2)) +
        C (2 * (c - 1) ^ 2) * θ (u ^ 2) -
      X * (C 2 * θ (θ (θ (u ^ 2))) + C (3 * (a + b + c - 1)) * θ (θ (u ^ 2)) +
        C (4 * a * b + 4 * a * c + 4 * b * c - 3 * a - 3 * b - c + 1) * θ (u ^ 2) +
        C (2 * a * b * (2 * c - 1)) * u ^ 2) +
      X * (X * (θ (θ (θ (u ^ 2))) + C (3 * (a + b)) * θ (θ (u ^ 2)) +
        C (2 * (a + b) ^ 2 + 4 * (a * b)) * θ (u ^ 2) +
        C (4 * (a * b) * (a + b)) * u ^ 2)) = 0 := by
  dsimp only
  -- The Euler operator `θ = X * d⁄dX`, as a derivation `D`
  obtain ⟨D, hD⟩ : ∃ D : Derivation K K⟦X⟧ K⟦X⟧, ∀ f, X * d⁄dX f = D f :=
    ⟨(X : K⟦X⟧) • d⁄dX, fun f => by rw [smul_apply, smul_eq_mul]⟩
  have hDC (k : K) : D (C k) = 0 := by rw [← hD, derivative_C, mul_zero]
  have hDX : D X = X := by rw [← hD, derivative_X, mul_one]
  simp only [hD] at hu ⊢
  have hu' := congrArg D hu
  simp only [map_add, Derivation.leibniz, smul_eq_mul, hDC, hDX, mul_zero, add_zero] at hu'
  have h1 : D (u ^ 2) = C 2 * (u * D u) := by
    rw [sq, Derivation.leibniz, smul_eq_mul, map_ofNat]; ring
  have h2 : D (D (u ^ 2)) = C 2 * (D u ^ 2 + u * D (D u)) := by
    rw [h1]; simp only [Derivation.leibniz, smul_eq_mul, hDC]; ring
  have h3 : D (D (D (u ^ 2))) = C 2 * (3 * D u * D (D u) + u * D (D (D u))) := by
    rw [h2, sq]; simp only [map_add, Derivation.leibniz, smul_eq_mul, hDC]; ring
  rw [h3, h2, h1]
  simp only [map_mul, map_sub, map_add, map_pow, map_ofNat, map_one] at hu hu' ⊢
  linear_combination (2 * (1 - X) * u) * hu' +
    (6 * (1 - X) * D u + (4 * (C c - 1 - X * (C a + C b)) + 2 * X) * u) * hu

variable {K : Type*} [Field K]

/-- **The symmetric square of Gauss's equation.** Let `θ = X * d⁄dX` and `c = a + b + 1/2`. If a
formal power series `u` satisfies Gauss's hypergeometric equation
`θ (θ + c - 1) u = X (θ + a) (θ + b) u`, then its square `Y = u²` satisfies the third-order
generalized hypergeometric equation
`θ (θ + c - 1) (θ + 2 (c - 1)) Y = X (θ + 2a) (θ + 2b) (θ + a + b) Y`, written here with the
operator products expanded. Here `2 (c - 1) = 2a + 2b - 1`. -/
theorem sq_hypergeometricEquation_of_gaussEquation {a b c : K} (habc : a + b + 1 / 2 = c)
    {u : K⟦X⟧}
    (hu : X * d⁄dX (X * d⁄dX u) + C (c - 1) * (X * d⁄dX u) =
      X * (X * d⁄dX (X * d⁄dX u) + C (a + b) * (X * d⁄dX u) + C (a * b) * u)) :
    X * d⁄dX (X * d⁄dX (X * d⁄dX (u ^ 2))) + C (3 * (c - 1)) * (X * d⁄dX (X * d⁄dX (u ^ 2))) +
        C (2 * (c - 1) ^ 2) * (X * d⁄dX (u ^ 2)) =
      X * (X * d⁄dX (X * d⁄dX (X * d⁄dX (u ^ 2))) +
        C (3 * (a + b)) * (X * d⁄dX (X * d⁄dX (u ^ 2))) +
        C (2 * (a + b) ^ 2 + 4 * (a * b)) * (X * d⁄dX (u ^ 2)) +
        C (4 * (a * b) * (a + b)) * u ^ 2) := by
  rcases eq_or_ne (2 : K) 0 with h | h
  · have hd : d⁄dX (u ^ 2) = 0 := by
      rw [sq, Derivation.leibniz, smul_eq_mul, ← two_mul, ← map_ofNat C 2, h, map_zero, zero_mul]
    simp [hd, show (4 : K) = 2 * 2 by norm_num, h]
  have hhalf : 2 * C (1 / 2 : K) = 1 := by
    rw [← map_ofNat C 2, ← map_mul, mul_one_div_cancel h, map_one]
  have hY := symmetricSquareEquation_of_gaussEquation hu
  have hunit : IsUnit (1 - X : K⟦X⟧) := isUnit_iff_constantCoeff.mpr (by simp)
  apply hunit.mul_right_inj.mp
  simp only [← habc, map_mul, map_sub, map_add, map_pow, map_ofNat, map_one] at hY ⊢
  linear_combination hY + (X * ((1 - C (1 / 2 : K)) * (X * d⁄dX (u ^ 2)) +
    2 * C a * C b * u ^ 2)) * hhalf

/-- **Clausen's formula**, as an identity of formal power series: if `2a + 2b` is not a nonpositive
integer, the square of the Gauss series `∑ (a)ₙ (b)ₙ / ((a + b + 1/2)ₙ n!) Xⁿ` is the series
`∑ (2a)ₙ (2b)ₙ (a + b)ₙ / ((2a + 2b)ₙ (a + b + 1/2)ₙ n!) Xⁿ`. -/
theorem mk_ordinaryHypergeometricCoefficient_sq [CharZero K] (a b : K)
    (hab : ∀ k : ℕ, (k : K) ≠ -(2 * a + 2 * b)) :
    mk (ordinaryHypergeometricCoefficient a b (a + b + 1 / 2)) ^ 2 =
      mk fun n ↦ (ascPochhammer K n).eval (2 * a) * (ascPochhammer K n).eval (2 * b) *
        (ascPochhammer K n).eval (a + b) / ((ascPochhammer K n).eval (2 * a + 2 * b) *
          (ascPochhammer K n).eval (a + b + 1 / 2) * n.factorial) := by
  have hc := natCast_ne_neg_add_add_half hab
  have hY := sq_hypergeometricEquation_of_gaussEquation rfl
    (mk_ordinaryHypergeometricCoefficient_gaussEquation_eulerOperator a b _ hc)
  -- The coefficients of the third-order equation give the recurrence
  -- `(m + 1) (a + b + 1/2 + m) (2a + 2b + m) yₘ₊₁ = (2a + m) (2b + m) (a + b + m) yₘ` for the
  -- coefficients `yₘ` of the square, which the right side also satisfies.
  generalize hF : mk (ordinaryHypergeometricCoefficient a b (a + b + 1 / 2)) = F at hY ⊢
  ext n
  induction n with
  | zero => simp [← hF, sq, ordinaryHypergeometricCoefficient]
  | succ m ih =>
    have key := congrArg (coeff (m + 1)) hY
    rw [coeff_succ_X_mul] at key
    simp only [map_add, add_mul, coeff_C_mul, coeff_X_mul_derivative, ih, coeff_mk] at key
    rw [coeff_mk] at ih ⊢
    have h1 : (m : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
    have h2 : 2 * a + 2 * b + m ≠ 0 := fun h ↦ hab m (by linear_combination h)
    have h3 : a + b + 1 / 2 + m ≠ 0 := fun h ↦ hc m (by linear_combination h)
    have hpd : (ascPochhammer K m).eval (2 * a + 2 * b) ≠ 0 := fun h ↦ by
      obtain ⟨k, -, hk⟩ := (ascPochhammer_eval_eq_zero_iff m _).1 h
      exact hab k hk
    have hpe : (ascPochhammer K m).eval (a + b + 1 / 2) ≠ 0 := fun h ↦ by
      obtain ⟨k, -, hk⟩ := (ascPochhammer_eval_eq_zero_iff m _).1 h
      exact hc k hk
    have hf : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
    simp only [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul] at key ⊢
    generalize Polynomial.eval (2 * a) (ascPochhammer K m) = pa at key ⊢
    generalize Polynomial.eval (2 * b) (ascPochhammer K m) = pb at key ⊢
    generalize Polynomial.eval (a + b) (ascPochhammer K m) = ps at key ⊢
    generalize Polynomial.eval (2 * a + 2 * b) (ascPochhammer K m) = pd at key hpd ⊢
    generalize Polynomial.eval (a + b + 1 / 2) (ascPochhammer K m) = pe at key hpe ⊢
    generalize (m.factorial : K) = f at key hf ⊢
    have hy : coeff (m + 1) (F ^ 2) = (2 * a + m) * (2 * b + m) * (a + b + m) *
        (pa * pb * ps / (pd * pe * f)) / ((m + 1) * (a + b + 1 / 2 + m) * (2 * a + 2 * b + m)) :=
      eq_div_of_mul_eq (mul_ne_zero (mul_ne_zero h1 h3) h2) <| by
        push_cast at key
        linear_combination key
    rw [hy]
    push_cast
    field_simp

section Analytic

variable {𝕂 𝔸 : Type*} [RCLike 𝕂] [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸]

/-- **Clausen's formula** on the open unit ball: if `2a + 2b` is not a nonpositive integer, then for
`‖x‖ < 1` the series `∑ (2a)ₙ (2b)ₙ (a + b)ₙ / ((2a + 2b)ₙ (a + b + 1/2)ₙ n!) xⁿ` sums to
`₂F₁(a, b; a + b + 1/2; x)²`. -/
theorem hasSum_ordinaryHypergeometric_sq (a b : 𝕂) (hab : ∀ k : ℕ, (k : 𝕂) ≠ -(2 * a + 2 * b))
    {x : 𝔸} (hx : ‖x‖ < 1) :
    HasSum (fun n ↦ ((ascPochhammer 𝕂 n).eval (2 * a) * (ascPochhammer 𝕂 n).eval (2 * b) *
        (ascPochhammer 𝕂 n).eval (a + b) / ((ascPochhammer 𝕂 n).eval (2 * a + 2 * b) *
          (ascPochhammer 𝕂 n).eval (a + b + 1 / 2) * n.factorial)) • x ^ n)
      (₂F₁ a b (a + b + 1 / 2) x ^ 2) := by
  exact hasSum_ordinaryHypergeometric_pow_of_mk_eq
    (mk_ordinaryHypergeometricCoefficient_sq a b hab) hx

/-- **Clausen's formula** in its classical form
`₂F₁(a, b; a + b + 1/2; z)² = ₃F₂(2a, 2b, a + b; 2a + 2b, a + b + 1/2; z)` on the open unit disc,
when `2a + 2b` is not a nonpositive integer. The `₃F₂` is written through the regularized function
`Complex.regularizedHGFun`, which divides it by `Γ(2a + 2b) Γ(a + b + 1/2)`. -/
theorem ordinaryHypergeometric_sq_eq_regularizedHGFun (a b : ℂ)
    (hab : ∀ k : ℕ, (k : ℂ) ≠ -(2 * a + 2 * b)) {z : ℂ} (hz : ‖z‖ < 1) :
    ₂F₁ a b (a + b + 1 / 2) z ^ 2 =
      Complex.Gamma (2 * a + 2 * b) * Complex.Gamma (a + b + 1 / 2) *
        Complex.regularizedHGFun {2 * a, 2 * b, a + b} {2 * a + 2 * b, a + b + 1 / 2} z := by
  have hd (m : ℕ) : 2 * a + 2 * b ≠ -m := fun h ↦ hab m (by rw [h, neg_neg])
  have he (m : ℕ) : a + b + 1 / 2 ≠ -m := fun h ↦
    natCast_ne_neg_add_add_half hab m (by rw [h, neg_neg])
  refine (hasSum_ordinaryHypergeometric_sq a b hab hz).unique ?_
  convert (Complex.hasSum_regularizedHGFun_of_card_eq_add_one
    (a := {2 * a, 2 * b, a + b}) (b := {2 * a + 2 * b, a + b + 1 / 2}) (by simp) hz).mul_left
    (Complex.Gamma (2 * a + 2 * b) * Complex.Gamma (a + b + 1 / 2)) using 2 with n
  simp only [Complex.regularizedHGFunCoeff, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton,
    Complex.Gamma_add_natCast_eq_ascPochhammer_eval_mul (hd ·),
    Complex.Gamma_add_natCast_eq_ascPochhammer_eval_mul (he ·), smul_eq_mul]
  have hΓd := Complex.Gamma_ne_zero hd
  have hΓe := Complex.Gamma_ne_zero he
  generalize Complex.Gamma (2 * a + 2 * b) = g₁ at hΓd ⊢
  generalize Complex.Gamma (a + b + 1 / 2) = g₂ at hΓe ⊢
  field_simp

end Analytic

end TauCeti

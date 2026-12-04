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
import TauCeti.RingTheory.PowerSeries.EvalAt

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
  normed division algebra over `ℝ` or `ℂ`.
* `TauCeti.ordinaryHypergeometric_sq_eq_regularizedHGFun`: the same identity over `ℂ`, with the
  right side written through the regularized function `Complex.regularizedHGFun`.

## References

* T. Clausen, *Ueber die Fälle, wenn die Reihe von der Form … ein Quadrat von der Form … hat*,
  J. Reine Angew. Math. 3 (1828), 89–91.
* NIST Digital Library of Mathematical Functions, equation 16.12.2.
-/

public section

namespace TauCeti

open PowerSeries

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
  have hD (f g : K⟦X⟧) : X * d⁄dX (f * g) = X * d⁄dX f * g + f * (X * d⁄dX g) :=
    X_mul_derivative_mul f g
  have hadd (f g : K⟦X⟧) : X * d⁄dX (f + g) = X * d⁄dX f + X * d⁄dX g := by
    rw [map_add, mul_add]
  have hC (k : K) (f : K⟦X⟧) : X * d⁄dX (C k * f) = C k * (X * d⁄dX f) := by
    rw [hD, derivative_C, mul_zero, zero_mul, zero_add]
  have hX (f : K⟦X⟧) : X * d⁄dX (X * f) = X * f + X * (X * d⁄dX f) := by
    rw [hD, derivative_X, mul_one]
  -- The Euler operator applied to the equation of `u`. The rewrites carry explicit arguments so
  -- that they do not fire inside the nested Euler operators.
  have hu' : X * d⁄dX (X * d⁄dX (X * d⁄dX u)) + C (c - 1) * (X * d⁄dX (X * d⁄dX u)) =
      X * (X * d⁄dX (X * d⁄dX u) + C (a + b) * (X * d⁄dX u) + C (a * b) * u) +
        X * (X * d⁄dX (X * d⁄dX (X * d⁄dX u)) + C (a + b) * (X * d⁄dX (X * d⁄dX u)) +
          C (a * b) * (X * d⁄dX u)) := by
    have h := congrArg (fun f ↦ X * d⁄dX f) hu
    rw [hX (X * d⁄dX (X * d⁄dX u) + C (a + b) * (X * d⁄dX u) + C (a * b) * u),
      hadd (X * d⁄dX (X * d⁄dX u) + C (a + b) * (X * d⁄dX u)),
      hadd (X * d⁄dX (X * d⁄dX u)), hadd (X * d⁄dX (X * d⁄dX u)), hC (a + b), hC (a * b),
      hC (c - 1)] at h
    exact h
  have h1 : X * d⁄dX (u ^ 2) = C 2 * (u * (X * d⁄dX u)) := by
    rw [pow_two, hD, map_ofNat]; ring
  have h2 : X * d⁄dX (X * d⁄dX (u ^ 2)) =
      C 2 * ((X * d⁄dX u) ^ 2 + u * (X * d⁄dX (X * d⁄dX u))) := by
    rw [h1, hC, hD, pow_two]
  have h3 : X * d⁄dX (X * d⁄dX (X * d⁄dX (u ^ 2))) =
      C 2 * (3 * (X * d⁄dX u) * (X * d⁄dX (X * d⁄dX u)) +
        u * (X * d⁄dX (X * d⁄dX (X * d⁄dX u)))) := by
    rw [h2, hC, hadd, pow_two, hD (X * d⁄dX u), hD u]; ring
  -- After expressing `θ (u²)`, `θ² (u²)` and `θ³ (u²)` through `u` and its Euler derivatives, the
  -- claim is a polynomial identity in `u`, `θ u`, `θ² u` and `θ³ u` modulo the two equations.
  rw [h3, h2, h1]
  generalize X * d⁄dX (X * d⁄dX (X * d⁄dX u)) = w' at hu' ⊢
  generalize X * d⁄dX (X * d⁄dX u) = w at hu hu' ⊢
  generalize X * d⁄dX u = v at hu hu' ⊢
  have hc : C c = C a + C b + C (1 / 2) := by rw [← habc, map_add, map_add]
  -- `4 * (1 / 2) = 2` in every field, including those of characteristic two
  have hhalf : C (1 / 2 : K) * 4 = 2 := by
    rw [← map_ofNat C 4, ← map_mul, ← map_ofNat C 2]
    congr 1
    rcases eq_or_ne (2 : K) 0 with h2 | h2
    · simp [show (4 : K) = 2 * 2 by norm_num, h2]
    · field_simp; norm_num
  simp only [map_mul, map_sub, map_add, map_pow, map_ofNat, map_one, hc] at hu hu' ⊢
  linear_combination (2 * u) * hu' + (6 * v + 4 * (C a + C b + C (1 / 2) - 1) * u) * hu +
    (X * ((C a + C b) * u * v + u * w + C a * C b * u ^ 2)) * hhalf

/-- If `2a + 2b` is not a nonpositive integer, neither is `a + b + 1/2`: an equation
`k = -(a + b + 1/2)` would give `2k + 1 = -(2a + 2b)`. -/
private theorem natCast_ne_neg_add_add_half [CharZero K] {a b : K}
    (hab : ∀ k : ℕ, (k : K) ≠ -(2 * a + 2 * b)) (k : ℕ) : (k : K) ≠ -(a + b + 1 / 2) := fun h ↦
  hab (2 * k + 1) (by push_cast; linear_combination 2 * h)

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

variable {𝕂 𝔸 : Type*} [RCLike 𝕂] [NormedDivisionRing 𝔸] [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸]

/-- **Clausen's formula** on the open unit ball: if `2a + 2b` is not a nonpositive integer, then for
`‖x‖ < 1` the series `∑ (2a)ₙ (2b)ₙ (a + b)ₙ / ((2a + 2b)ₙ (a + b + 1/2)ₙ n!) xⁿ` sums to
`₂F₁(a, b; a + b + 1/2; x)²`. -/
theorem hasSum_ordinaryHypergeometric_sq (a b : 𝕂) (hab : ∀ k : ℕ, (k : 𝕂) ≠ -(2 * a + 2 * b))
    {x : 𝔸} (hx : ‖x‖ < 1) :
    HasSum (fun n ↦ ((ascPochhammer 𝕂 n).eval (2 * a) * (ascPochhammer 𝕂 n).eval (2 * b) *
        (ascPochhammer 𝕂 n).eval (a + b) / ((ascPochhammer 𝕂 n).eval (2 * a + 2 * b) *
          (ascPochhammer 𝕂 n).eval (a + b + 1 / 2) * n.factorial)) • x ^ n)
      (₂F₁ a b (a + b + 1 / 2) x ^ 2) := by
  set F : 𝕂⟦X⟧ := mk (ordinaryHypergeometricCoefficient a b (a + b + 1 / 2)) with hFdef
  have hF : Summable fun n ↦ ‖coeff n F • x ^ n‖ := by
    simpa only [hFdef, coeff_mk] using
      summable_norm_ordinaryHypergeometricCoefficient_smul_pow a b (a + b + 1 / 2) hx
  have hFx : F.evalAt x = ₂F₁ a b (a + b + 1 / 2) x :=
    (hasSum_evalAt_of_summable_norm hF).unique <| by
      simpa only [hFdef, coeff_mk] using hasSum_ordinaryHypergeometric a b (a + b + 1 / 2) hx
  -- the terms of the Cauchy square of the series at `x`
  have hterm (n : ℕ) : coeff n (F ^ 2) • x ^ n =
      ∑ p ∈ Finset.antidiagonal n, (coeff p.1 F • x ^ p.1) * (coeff p.2 F • x ^ p.2) := by
    rw [sq, coeff_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hp, pow_add, smul_mul_smul_comm]
  have hF2 : Summable fun n ↦ ‖coeff n (F ^ 2) • x ^ n‖ := by
    simpa only [hterm] using summable_norm_sum_mul_antidiagonal_of_summable_norm hF hF
  have h := hasSum_evalAt_of_summable_norm hF2
  rw [sq, evalAt_mul_of_summable_norm hF hF, hFx, ← sq, hFdef,
    mk_ordinaryHypergeometricCoefficient_sq a b hab] at h
  simpa only [coeff_mk, sq] using h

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

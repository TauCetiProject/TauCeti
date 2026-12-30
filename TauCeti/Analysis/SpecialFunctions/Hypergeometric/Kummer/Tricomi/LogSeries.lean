/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Parameters
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Transformation
import TauCeti.Data.Nat.Cast.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The logarithmic series of Tricomi's function at integer `b`

At a positive integer second parameter `b = n + 1` Tricomi's function has a logarithmic branch
point at the origin (DLMF 13.2.9): for `a` not a nonpositive integer and `z ≠ 0`,

`U(a, n + 1, z) = (-1)ⁿ⁺¹ / Γ(a - n) ∑ₖ (a)ₖ zᵏ / (k! (n + k)!) (log z + ψ(a + k) - ψ(k + 1)`
`  - ψ(n + k + 1)) + (1 / Γ(a)) ∑_{k < n} k! (2 - a + k)_{n - 1 - k} / (n - 1 - k)! z^{-(k + 1)}`,

where `ψ` is the digamma function. If `a` is one of `1, …, n`, then `1 / Γ(a - n) = 0` and only the
finite sum remains.

The value of `U` at integer `b` is a parameter derivative of Tricomi's bracket
(`Complex.kummerULog_intCast`), and the series is found by differentiating the two Kummer series of
the bracket term by term. The computation needs no restriction on `a`: with the derivative of the
entire function `1 / Γ` in place of `ψ(a + k)`, the expansion holds for every complex `a`, also
where `U` is a polynomial. That form, on the logarithmic plane, is the main theorem
`Complex.hasSum_kummerULog_natCast_add_one`; the others are deduced from it.

For `b = 1 - n ≤ 0` Kummer's second transformation reduces `U` to the case treated here
(DLMF 13.2.11).

## Main results

* `Complex.hasSum_kummerULog_natCast_add_one`: the expansion for all `a` and `w`, with `(1 / Γ)'`.
* `Complex.hasSum_kummerULog_natCast_add_one_digamma`: the expansion with the digamma function.
* `Complex.kummerULog_natCast_add_one`, `Complex.kummerU_natCast_add_one`: DLMF 13.2.9, on the
  logarithmic plane and on the principal branch.
* `Complex.kummerU_one_right`: the case `b = 1`, without a finite sum.
* `Complex.kummerU_one_sub_natCast`: the case `b = 1 - n`, through DLMF 13.2.11.

## References

* NIST Digital Library of Mathematical Functions, 13.2.9 and 13.2.11,
  <https://dlmf.nist.gov/13.2>.
* N. N. Lebedev, *Special Functions and Their Applications*, Dover, 1972, (9.10.6), p. 264.
* R. Beals and R. Wong, *Special Functions: A Graduate Text*, Cambridge University Press, 2010,
  (6.3.3), p. 197.

The method, termwise differentiation of the two series of the bracket, follows
`DLMF/Confluent/ParameterDerivatives.lean` and
`DLMF/Confluent/BasicProperties/IntegerParametersAndLimits.lean` of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>).
-/

public section

noncomputable section

open Finset
open scoped Nat Real

namespace Complex

/-! ### Derivatives of the terms -/

/-- The derivative of `1 / Γ` at `β`, computed from `1 / Γ(y) = (y)ₘ (1 / Γ(y + m))`. -/
private theorem deriv_inv_Gamma_eq_ascPochhammer (β : ℂ) (m : ℕ) :
    deriv (fun y : ℂ => (Gamma y)⁻¹) β =
      (Polynomial.derivative (ascPochhammer ℂ m)).eval β * (Gamma (β + m))⁻¹ +
        (ascPochhammer ℂ m).eval β * deriv (fun y : ℂ => (Gamma y)⁻¹) (β + m) := by
  have h : (fun y : ℂ => (Gamma y)⁻¹) =
      fun y => (ascPochhammer ℂ m).eval y * (Gamma (y + m))⁻¹ :=
    funext fun y => inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add y m
  have hd := (Polynomial.hasDerivAt (ascPochhammer ℂ m) β).fun_mul
    ((differentiable_one_div_Gamma (β + m)).hasDerivAt.comp_add_const β m)
  exact (congrArg (deriv · β) h).trans hd.deriv

/-- The terms of the first series of the bracket, differentiated in `b` at `b = n + 1`. -/
private theorem deriv_coeff_right (a z : ℂ) (n k : ℕ) :
    deriv (fun b : ℂ => regularizedHGFunCoeff {a} {b} k * z ^ k) (n + 1) =
      -((ascPochhammer ℂ k).eval a / (k ! * (n + k)!) * z ^ k * digamma (n + k + 1)) := by
  have hne : ∀ m : ℕ, (n + 1 + k : ℂ) ≠ -(m : ℂ) :=
    ne_neg_natCast_of_re_pos (by simp only [add_re, natCast_re, one_re]; positivity)
  have hd := (((differentiable_one_div_Gamma (n + 1 + k)).hasDerivAt.comp_add_const
    (n + 1 : ℂ) k).const_mul ((ascPochhammer ℂ k).eval a / k !)).mul_const (z ^ k)
  have he : (fun b : ℂ => regularizedHGFunCoeff {a} {b} k * z ^ k) =
      fun b => (ascPochhammer ℂ k).eval a / k ! * (Gamma (b + k))⁻¹ * z ^ k := by
    funext b
    simp only [regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton]
    ring
  rw [he, hd.deriv, deriv_inv_Gamma hne, show (n + 1 + k : ℂ) = ((n + k : ℕ) : ℂ) + 1 by
    push_cast; ring, Gamma_nat_eq_factorial]
  push_cast
  ring

/-- The terms of the second series of the bracket, differentiated in `b`. -/
private theorem deriv_coeff_shifted (a z b : ℂ) (j : ℕ) :
    deriv (fun b : ℂ => regularizedHGFunCoeff {a - b + 1} {2 - b} j * z ^ j) b =
      -((Polynomial.derivative (ascPochhammer ℂ j)).eval (a - b + 1) * (Gamma (2 - b + j))⁻¹ +
        (ascPochhammer ℂ j).eval (a - b + 1) * deriv (fun y : ℂ => (Gamma y)⁻¹) (2 - b + j)) /
          j ! * z ^ j := by
  have h₁ : HasDerivAt (fun b : ℂ => a - b + 1) (-1) b :=
    ((hasDerivAt_id b).const_sub a).add_const 1
  have h₂ : HasDerivAt (fun b : ℂ => 2 - b + j) (-1) b :=
    ((hasDerivAt_id b).const_sub 2).add_const (j : ℂ)
  have hd := (((Polynomial.hasDerivAt (ascPochhammer ℂ j) (a - b + 1)).comp b h₁).fun_mul
    ((differentiable_one_div_Gamma (2 - b + j)).hasDerivAt.comp b h₂)).mul_const (z ^ j / j !)
  have he : (fun b : ℂ => regularizedHGFunCoeff {a - b + 1} {2 - b} j * z ^ j) =
      fun b => (ascPochhammer ℂ j).eval (a - b + 1) * (Gamma (2 - b + j))⁻¹ * (z ^ j / j !) := by
    funext b
    simp only [regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton]
    ring
  rw [he]
  refine hd.deriv.trans ?_
  simp only [Function.comp_apply]
  ring

/-- The terms of the second series of the bracket, with the factor `e^{(1 - b) w}`, sum to its
derivative at `b = n + 1`. -/
private theorem hasSum_deriv_shifted (a w : ℂ) (n : ℕ) :
    HasSum (fun j => exp (-(n * w)) * exp w ^ j / j ! *
        ((ascPochhammer ℂ j).eval (a - n) * (Gamma (1 - n + j))⁻¹ * w +
          (Polynomial.derivative (ascPochhammer ℂ j)).eval (a - n) * (Gamma (1 - n + j))⁻¹ +
          (ascPochhammer ℂ j).eval (a - n) * deriv (fun y : ℂ => (Gamma y)⁻¹) (1 - n + j)))
      (-deriv (fun b : ℂ => exp ((1 - b) * w) *
        regularizedHGFun {a - b + 1} {2 - b} (exp w)) (n + 1)) := by
  have hM : Differentiable ℂ fun b : ℂ => regularizedHGFun {a - b + 1} {2 - b} (exp w) := by
    fun_prop
  have hE : HasDerivAt (fun b : ℂ => exp ((1 - b) * w)) (exp (-(n * w)) * -w) (n + 1) := by
    have h := (((hasDerivAt_id' (n + 1 : ℂ)).const_sub 1).mul_const w).cexp
    rwa [show (1 - (n + 1 : ℂ)) * w = -(n * w) by ring, neg_one_mul] at h
  have h₁ : (a - (n + 1) + 1 : ℂ) = a - n := by ring
  have h₂ : (2 - (n + 1) : ℂ) = 1 - n := by ring
  have h₃ : (1 - (n + 1 : ℂ)) * w = -(n * w) := by ring
  have hS := hasSum_deriv_regularizedHGFun_singleton (f := fun b => a - b + 1)
    (g := fun b => 2 - b) (h := fun _ => exp w) (w₀ := n + 1) (by fun_prop) (by fun_prop)
    (by fun_prop)
  have hS₀ := hasSum_regularizedHGFun (a := {a - n}) (b := {(1 - n : ℂ)}) (by simp) (exp w)
  rw [(hE.fun_mul (hM _).hasDerivAt).deriv, h₁, h₂, h₃]
  convert ((hS₀.mul_left (exp (-(n * w)) * -w)).add (hS.mul_left (exp (-(n * w))))).neg
    using 2 with j
  rw [deriv_coeff_shifted, h₁, h₂]
  simp only [regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton]
  ring

/-- The first `n` terms of the shifted series: `1 / Γ` vanishes at `1 - n + j`, and only its
derivative there, a signed factorial, contributes. The index is reversed, `j = n - 1 - k`. -/
private theorem shifted_term_of_lt (a w : ℂ) {n k : ℕ} (hk : k < n) :
    exp (-(n * w)) * exp w ^ (n - 1 - k) / (n - 1 - k)! *
        ((ascPochhammer ℂ (n - 1 - k)).eval (a - n) * (Gamma (1 - n + (n - 1 - k : ℕ)))⁻¹ * w +
          (Polynomial.derivative (ascPochhammer ℂ (n - 1 - k))).eval (a - n) *
            (Gamma (1 - n + (n - 1 - k : ℕ)))⁻¹ +
          (ascPochhammer ℂ (n - 1 - k)).eval (a - n) *
            deriv (fun y : ℂ => (Gamma y)⁻¹) (1 - n + (n - 1 - k : ℕ))) =
      (-1) ^ (n + 1) * (k ! * (ascPochhammer ℂ (n - 1 - k)).eval (2 - a + k) / (n - 1 - k)! *
        (exp w ^ (k + 1))⁻¹) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + k + 1 := ⟨n - 1 - k, by omega⟩
  have hj : j + k + 1 - 1 - k = j := by omega
  have h₁ : (1 - ((j + k + 1 : ℕ) : ℂ) + j : ℂ) = -(k : ℂ) := by push_cast; ring
  have h₂ : (2 - a + k : ℂ) = -(a - (j + k + 1 : ℕ)) - j + 1 := by push_cast; ring
  have h₃ : exp (-(((j + k + 1 : ℕ) : ℂ) * w)) = (exp w ^ (j + k + 1))⁻¹ := by
    rw [exp_neg, exp_natCast_mul]
  have hs : ((-1 : ℂ) ^ (j + k + 1 + 1)) * (-1) ^ j = (-1) ^ k := by
    rw [← pow_add, show j + k + 1 + 1 + j = 2 * (j + 1) + k by ring, pow_add, pow_mul]
    simp
  rw [hj, h₁, h₂, h₃, (hasDerivAt_inv_Gamma_neg_nat k).deriv, Gamma_neg_nat_eq_zero, inv_zero,
    TauCeti.ascPochhammer_eval_neg_sub_add_one, ← hs]
  have he := exp_ne_zero w
  field_simp
  ring

/-- The terms of index `n + k` of the shifted series, multiplied by `1 / Γ(a)`, combine with the
terms of index `k` of the first series; the derivative of the Pochhammer symbol cancels. -/
private theorem term_add_shifted_term (a w : ℂ) (n k : ℕ) :
    -((ascPochhammer ℂ k).eval a / (k ! * (n + k)!) * exp w ^ k * digamma (n + k + 1)) *
          (Gamma (a - n))⁻¹ -
        regularizedHGFunCoeff {a} {(n + 1 : ℂ)} k * exp w ^ k *
          deriv (fun y : ℂ => (Gamma y)⁻¹) (a - n) +
      (Gamma a)⁻¹ * (exp (-(n * w)) * exp w ^ (k + n) / (k + n)! *
        ((ascPochhammer ℂ (k + n)).eval (a - n) * (Gamma (1 - n + (k + n : ℕ)))⁻¹ * w +
          (Polynomial.derivative (ascPochhammer ℂ (k + n))).eval (a - n) *
            (Gamma (1 - n + (k + n : ℕ)))⁻¹ +
          (ascPochhammer ℂ (k + n)).eval (a - n) *
            deriv (fun y : ℂ => (Gamma y)⁻¹) (1 - n + (k + n : ℕ)))) =
      (ascPochhammer ℂ k).eval a / (k ! * (n + k)!) * exp w ^ k *
        ((Gamma (a - n))⁻¹ * (w - digamma (k + 1) - digamma (n + k + 1)) -
          (ascPochhammer ℂ (n + k)).eval (a - n) *
            deriv (fun y : ℂ => (Gamma y)⁻¹) (a + k)) := by
  have hne : ∀ m : ℕ, (k + 1 : ℂ) ≠ -(m : ℂ) :=
    ne_neg_natCast_of_re_pos (by simp only [add_re, natCast_re, one_re]; positivity)
  have h₁ : (1 - n + (k + n : ℕ) : ℂ) = k + 1 := by push_cast; ring
  have h₂ : (a - n + (n + k : ℕ) : ℂ) = a + k := by push_cast; ring
  have h₃ : (n + 1 + k : ℂ) = ((n + k : ℕ) : ℂ) + 1 := by push_cast; ring
  have h₄ : exp (-(n * w)) * exp w ^ (k + n) = exp w ^ k := by
    rw [exp_neg, exp_natCast_mul, pow_add]
    field_simp [exp_ne_zero w]
  rw [h₁, h₄, add_comm k n, deriv_inv_Gamma hne, Gamma_nat_eq_factorial,
    deriv_inv_Gamma_eq_ascPochhammer (a - n) (n + k),
    inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (a - n) (n + k), h₂,
    inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add a k]
  simp only [regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton, h₃,
    Gamma_nat_eq_factorial]
  field_simp
  ring

/-! ### The expansion at `b = n + 1` -/

/-- **The logarithmic series of Tricomi's function**, for every complex `a` and on the whole
logarithmic plane. The series of
`(a)ₖ e^{kw} / (k! (n + k)!) ((w - ψ(k + 1) - ψ(n + k + 1)) / Γ(a - n) - (a - n)ₙ₊ₖ (1/Γ)'(a + k))`
sums to `(-1)ⁿ⁺¹` times the difference of `U(a, n + 1, e^w)` and the finite sum
`(1 / Γ(a)) ∑_{k < n} k! (2 - a + k)_{n - 1 - k} / (n - 1 - k)! e^{-(k + 1) w}`. If `a` is not a
nonpositive integer then `(a - n)ₙ₊ₖ (1/Γ)'(a + k) = -ψ(a + k) / Γ(a - n)`; see
`Complex.hasSum_kummerULog_natCast_add_one_digamma`. -/
theorem hasSum_kummerULog_natCast_add_one (a w : ℂ) (n : ℕ) :
    HasSum (fun k : ℕ => (ascPochhammer ℂ k).eval a / (k ! * (n + k)!) * exp w ^ k *
        ((Gamma (a - n))⁻¹ * (w - digamma (k + 1) - digamma (n + k + 1)) -
          (ascPochhammer ℂ (n + k)).eval (a - n) * deriv (fun y : ℂ => (Gamma y)⁻¹) (a + k)))
      ((-1) ^ (n + 1) * (kummerULog a (n + 1) w - (Gamma a)⁻¹ * ∑ k ∈ range n,
        k ! * (ascPochhammer ℂ (n - 1 - k)).eval (2 - a + k) / (n - 1 - k)! *
          (exp w ^ (k + 1))⁻¹)) := by
  have hβ : (a - (n + 1) + 1 : ℂ) = a - n := by ring
  -- The two pieces of the derivative of the bracket, as sums of series.
  have hP := hasSum_deriv_regularizedHGFun_singleton (f := fun _ => a) (g := fun b => b)
    (h := fun _ => exp w) (w₀ := n + 1) (by fun_prop) (by fun_prop) (by fun_prop)
  simp only [deriv_coeff_right] at hP
  have hP₀ := hasSum_regularizedHGFun (a := {a}) (b := {(n + 1 : ℂ)}) (by simp) (exp w)
  have hQ := (hasSum_nat_add_iff' n).2 (hasSum_deriv_shifted a w n)
  rw [← sum_range_reflect, sum_congr rfl fun k hk => shifted_term_of_lt a w (mem_range.1 hk),
    ← mul_sum] at hQ
  -- The derivative of the bracket.
  have hM : HasDerivAt (fun b : ℂ => regularizedHGFun {a} {b} (exp w)) _ (n + 1) :=
    (differentiable_regularizedHGFun_singleton_right a (exp w) _).hasDerivAt
  have hG : HasDerivAt (fun b : ℂ => (Gamma (a - b + 1))⁻¹)
      (deriv (fun y : ℂ => (Gamma y)⁻¹) (a - n) * -1) (n + 1) := by
    have h₁ := (differentiable_one_div_Gamma (a - n)).hasDerivAt
    rw [← hβ] at h₁
    have h₂ := h₁.comp (n + 1 : ℂ) (((hasDerivAt_id' _).const_sub a).add_const 1)
    rw [hβ] at h₂
    exact h₂
  have hN : HasDerivAt (fun b : ℂ => exp ((1 - b) * w) *
      regularizedHGFun {a - b + 1} {2 - b} (exp w)) _ (n + 1) :=
    DifferentiableAt.hasDerivAt (by fun_prop)
  have hB := (hM.fun_mul hG).fun_sub (hN.mul_const (Gamma a)⁻¹)
  have hU := kummerULog_intCast a w (n + 1)
  simp only [kummerUBracket_def, div_eq_mul_inv] at hU
  push_cast at hU
  rw [hB.deriv, hβ] at hU
  have hsq : ((-1 : ℂ) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by simp [← mul_pow]
  have hz : ((-1 : ℂ) ^ ((n : ℤ) + 1)) = (-1) ^ (n + 1) := by
    exact_mod_cast zpow_natCast (-1 : ℂ) (n + 1)
  rw [hz] at hU
  have h := ((hP.mul_right (Gamma (a - n))⁻¹).sub (hP₀.mul_right
    (deriv (fun y : ℂ => (Gamma y)⁻¹) (a - n)))).add (hQ.mul_left (Gamma a)⁻¹)
  simp only [term_add_shifted_term] at h
  convert h using 1
  rw [hU]
  linear_combination (deriv (fun b : ℂ => regularizedHGFun {a} {b} (exp w)) (n + 1) *
    (Gamma (a - n))⁻¹ - regularizedHGFun {a} {(n + 1 : ℂ)} (exp w) *
      deriv (fun y : ℂ => (Gamma y)⁻¹) (a - n) -
    deriv (fun b : ℂ => exp ((1 - b) * w) * regularizedHGFun {a - b + 1} {2 - b} (exp w)) (n + 1) *
      (Gamma a)⁻¹) * hsq

/-- **The logarithmic series of Tricomi's function** with the digamma function, for `a` not a
nonpositive integer: the series of
`(1 / Γ(a - n)) (a)ₖ e^{kw} / (k! (n + k)!) (w + ψ(a + k) - ψ(k + 1) - ψ(n + k + 1))`
sums to `(-1)ⁿ⁺¹` times the difference of `U(a, n + 1, e^w)` and the finite sum
`(1 / Γ(a)) ∑_{k < n} k! (2 - a + k)_{n - 1 - k} / (n - 1 - k)! e^{-(k + 1) w}`. -/
theorem hasSum_kummerULog_natCast_add_one_digamma {a : ℂ} (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) (w : ℂ)
    (n : ℕ) :
    HasSum (fun k : ℕ => (Gamma (a - n))⁻¹ * ((ascPochhammer ℂ k).eval a / (k ! * (n + k)!) *
        exp w ^ k * (w + digamma (a + k) - digamma (k + 1) - digamma (n + k + 1))))
      ((-1) ^ (n + 1) * (kummerULog a (n + 1) w - (Gamma a)⁻¹ * ∑ k ∈ range n,
        k ! * (ascPochhammer ℂ (n - 1 - k)).eval (2 - a + k) / (n - 1 - k)! *
          (exp w ^ (k + 1))⁻¹)) := by
  refine (hasSum_kummerULog_natCast_add_one a w n).congr_fun fun k => ?_
  have h := inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (a - n) (n + k)
  rw [show (a - n + (n + k : ℕ) : ℂ) = a + k by push_cast; ring] at h
  rw [deriv_inv_Gamma (TauCeti.add_natCast_ne_neg_natCast ha k)]
  linear_combination (ascPochhammer ℂ k).eval a / (k ! * (n + k)!) * exp w ^ k *
    digamma (a + k) * h

/-- **DLMF 13.2.9 on the logarithmic plane**: the expansion of `U(a, n + 1, e^w)` for `a` not a
nonpositive integer. If `a - n` is a nonpositive integer, that is `a ∈ {1, …, n}`, then
`1 / Γ(a - n) = 0` and only the finite sum remains. -/
theorem kummerULog_natCast_add_one {a : ℂ} (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) (w : ℂ) (n : ℕ) :
    kummerULog a (n + 1) w =
      (-1) ^ (n + 1) * (Gamma (a - n))⁻¹ *
          ∑' k : ℕ, (ascPochhammer ℂ k).eval a / (k ! * (n + k)!) * exp w ^ k *
            (w + digamma (a + k) - digamma (k + 1) - digamma (n + k + 1)) +
        (Gamma a)⁻¹ * ∑ k ∈ range n,
          k ! * (ascPochhammer ℂ (n - 1 - k)).eval (2 - a + k) / (n - 1 - k)! *
            (exp w ^ (k + 1))⁻¹ := by
  have hsq : ((-1 : ℂ) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by simp [← mul_pow]
  rw [mul_assoc, ← tsum_mul_left, (hasSum_kummerULog_natCast_add_one_digamma ha w n).tsum_eq,
    ← mul_assoc, hsq]
  ring

/-- **The logarithmic series of Tricomi's function** (DLMF 13.2.9): for `a` not a nonpositive
integer and `z ≠ 0`,
`U(a, n + 1, z) = (-1)ⁿ⁺¹ / Γ(a - n) ∑ₖ (a)ₖ zᵏ / (k! (n + k)!) (log z + ψ(a + k) - ψ(k + 1)`
`- ψ(n + k + 1)) + (1 / Γ(a)) ∑_{k < n} k! (2 - a + k)_{n - 1 - k} / (n - 1 - k)! z^{-(k + 1)}`. -/
theorem kummerU_natCast_add_one {a : ℂ} (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) (n : ℕ) {z : ℂ}
    (hz : z ≠ 0) :
    kummerU a (n + 1) z =
      (-1) ^ (n + 1) * (Gamma (a - n))⁻¹ *
          ∑' k : ℕ, (ascPochhammer ℂ k).eval a / (k ! * (n + k)!) * z ^ k *
            (log z + digamma (a + k) - digamma (k + 1) - digamma (n + k + 1)) +
        (Gamma a)⁻¹ * ∑ k ∈ range n,
          k ! * (ascPochhammer ℂ (n - 1 - k)).eval (2 - a + k) / (n - 1 - k)! *
            (z ^ (k + 1))⁻¹ := by
  simpa only [exp_log hz, ← kummerU_def] using kummerULog_natCast_add_one ha (log z) n

/-- The logarithmic series at `b = 1`, where there is no finite sum: for `a` not a nonpositive
integer and `z ≠ 0`,
`U(a, 1, z) = -(1 / Γ(a)) ∑ₖ (a)ₖ zᵏ / (k!)² (log z + ψ(a + k) - 2 ψ(k + 1))`. -/
theorem kummerU_one_right {a : ℂ} (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) {z : ℂ} (hz : z ≠ 0) :
    kummerU a 1 z = -(Gamma a)⁻¹ * ∑' k : ℕ, (ascPochhammer ℂ k).eval a / (k ! : ℂ) ^ 2 * z ^ k *
      (log z + digamma (a + k) - 2 * digamma (k + 1)) := by
  have h := kummerU_natCast_add_one ha 0 hz
  simp only [Nat.cast_zero, zero_add, sub_zero, range_zero, sum_empty, mul_zero, add_zero,
    pow_one, neg_one_mul] at h
  rw [h]
  congr 1
  exact tsum_congr fun k => by ring

/-- **The logarithmic series at `b = 1 - n`**, for `a + n` not a nonpositive integer and `z ≠ 0`:
`z⁻ⁿ U(a, 1 - n, z) = U(a + n, n + 1, z)` (DLMF 13.2.11), expanded by DLMF 13.2.9. -/
theorem kummerU_one_sub_natCast {a : ℂ} {n : ℕ} (ha : ∀ m : ℕ, a + n ≠ -(m : ℂ)) {z : ℂ}
    (hz : z ≠ 0) :
    kummerU a (1 - n) z =
      z ^ n * ((-1) ^ (n + 1) * (Gamma a)⁻¹ *
          ∑' k : ℕ, (ascPochhammer ℂ k).eval (a + n) / (k ! * (n + k)!) * z ^ k *
            (log z + digamma (a + n + k) - digamma (k + 1) - digamma (n + k + 1)) +
        (Gamma (a + n))⁻¹ * ∑ k ∈ range n,
          k ! * (ascPochhammer ℂ (n - 1 - k)).eval (2 - (a + n) + k) / (n - 1 - k)! *
            (z ^ (k + 1))⁻¹) := by
  have h := kummerU_natCast_add_one ha n hz
  rw [add_sub_cancel_right] at h
  rw [← h, kummerU_def, kummerULog_eq_exp_mul_kummerULog_sub_add_one_two_sub, ← kummerU_def,
    show (1 - (1 - n) : ℂ) * log z = n * log z by ring, exp_natCast_mul, exp_log hz,
    show (a - (1 - n) + 1 : ℂ) = a + n by ring, show (2 - (1 - n) : ℂ) = n + 1 by ring]

end Complex

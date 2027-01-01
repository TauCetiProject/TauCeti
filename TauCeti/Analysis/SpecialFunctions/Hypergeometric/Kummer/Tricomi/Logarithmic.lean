/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Parameters
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Transformation
import TauCeti.Data.Nat.Cast.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The logarithmic series of Tricomi's function at integer `b`

At `b = n + 1` with `n` a natural number, the two solutions `𝐌(a, b, z)` and
`z^{1 - b} 𝐌(a - b + 1, 2 - b, z)` of Kummer's equation are proportional, and the expansion of
Tricomi's function `U(a, b, z)` at the origin acquires a logarithm (DLMF 13.2.9): if `a` is not a
nonpositive integer,

`U(a, n + 1, z) = (-1)ⁿ⁺¹ / (n! Γ(a - n)) ∑ₖ (a)ₖ / ((n + 1)ₖ k!) zᵏ
    (log z + ψ(a + k) - ψ(1 + k) - ψ(n + k + 1))
  + 1 / Γ(a) ∑_{1 ≤ k ≤ n} (k - 1)! (1 - a + k)ₙ₋ₖ / (n - k)! z⁻ᵏ`.

At a nonpositive integer `a` the function is a polynomial instead, given by
`Complex.kummerU_neg_nat`. The expansion nevertheless holds for every complex `a` once the quotient
`ψ(a + k) / Γ(a - n)` is replaced by `-(a - n)ₙ₊ₖ (1 / Γ)'(a + k)`, which is entire in `a` and equal
to it where `ψ(a + k)` is defined. That form is proved first, and DLMF 13.2.9 is deduced from it.

For `b = 1 - n` Kummer's second transformation gives `U(a, 1 - n, z) = zⁿ U(a + n, n + 1, z)`
(DLMF 13.2.11), and hence the expansion at every integer `b ≤ 1`.

By definition `U(a, n + 1, z)` is `(-1)ⁿ⁺¹` times the derivative at `b = n + 1` of the bracket
`𝐌(a, b, z) / Γ(a - b + 1) - z^{1 - b} 𝐌(a - b + 1, 2 - b, z) / Γ(a)`. Both series may be
differentiated term by term in `b`. The derivative of `z^{1 - b}` gives the logarithm, and those of
the reciprocal Gamma functions give the digamma values. The first `n` coefficients of
`𝐌(a - b + 1, 2 - b, ·)` vanish at `b = n + 1`, but their derivatives do not: they give the finite
sum.

## Main results

* `Complex.hasSum_kummerULog_natCast_add_one_deriv_inv_Gamma`: the expansion for every complex `a`
  and `w`, with the derivative of `1 / Γ` in place of `ψ(a + k)`.
* `Complex.hasSum_kummerULog_natCast_add_one`: DLMF 13.2.9 on the logarithmic plane, for every `w`.
* `Complex.hasSum_kummerU_natCast_add_one`: DLMF 13.2.9 on the principal branch, for `z ≠ 0`.
* `Complex.hasSum_kummerU_one_right`: the case `b = 1`, where there is no finite sum.
* `Complex.hasSum_kummerULog_one_sub_natCast`, `Complex.hasSum_kummerU_one_sub_natCast`: the
  expansion at `b = 1 - n`, on the logarithmic plane and on the principal branch.

## References

* NIST Digital Library of Mathematical Functions, 13.2.9 and 13.2.11, <https://dlmf.nist.gov/13.2>.
* N. N. Lebedev, *Special Functions and Their Applications*, Dover, 1972, §9.10.

The expansion for every `a` and the case `b = 1 - n` follow the treatment of integer `b` in
`DLMF/Confluent/ParameterDerivatives.lean` and
`DLMF/Confluent/BasicProperties/IntegerParametersAndLimits.lean` of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>).
-/

public section

open Finset
open scoped Nat

namespace Complex

/-- The derivative in `b` at `n + 1` of the coefficient `(a)ₖ / (k! Γ(b + k))` of `𝐌(a, b, ·)`. -/
private theorem deriv_regularizedHGFunCoeff_natCast_add_one (a : ℂ) (n k : ℕ) :
    deriv (fun b => regularizedHGFunCoeff {a} {b} k) (n + 1) =
      -((ascPochhammer ℂ k).eval a / (k ! * (n + k)!) * digamma (n + k + 1)) := by
  have hs : ∀ m : ℕ, (n : ℂ) + 1 + k ≠ -m := by
    simpa using TauCeti.natCast_ne_neg_natCast (R := ℂ) (n := n + 1 + k) (by omega)
  have h := ((hasDerivAt_inv_Gamma hs).comp_add_const (n + 1 : ℂ) k).const_mul
    ((ascPochhammer ℂ k).eval a / k !)
  have he : (fun b : ℂ => regularizedHGFunCoeff {a} {b} k) =
      fun b => (ascPochhammer ℂ k).eval a / k ! * (Gamma (b + k))⁻¹ := by
    funext b
    rw [regularizedHGFunCoeff_singleton, ← div_div, div_eq_mul_inv]
  have hk : (n : ℂ) + 1 + k = ((n + k : ℕ) : ℂ) + 1 := by push_cast; ring
  rw [he, h.deriv, hk, Gamma_nat_eq_factorial]
  push_cast
  field_simp

/-- The derivative in `b` at `n + 1` of the coefficient of index `k < n` of
`𝐌(a - b + 1, 2 - b, ·)`. The coefficient itself vanishes there, through the pole of
`Γ(2 - b + k)`. -/
private theorem deriv_regularizedHGFunCoeff_two_sub_of_lt (a : ℂ) {n k : ℕ} (hk : k < n) :
    deriv (fun b : ℂ => regularizedHGFunCoeff {a - b + 1} {2 - b} k) (n + 1) =
      -((-1) ^ (n - 1 - k) * (n - 1 - k)! * (ascPochhammer ℂ k).eval (a - n) / k !) := by
  have he : (fun b : ℂ => regularizedHGFunCoeff {a - b + 1} {2 - b} k) =
      fun b => (ascPochhammer ℂ k).eval (a - b + 1) / k ! * (Gamma (2 - b + k))⁻¹ := by
    funext b
    rw [regularizedHGFunCoeff_singleton, ← div_div, div_eq_mul_inv]
  have hpt : (2 : ℂ) - (n + 1) + k = -((n - 1 - k : ℕ) : ℂ) := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast
    ring
  have h₁ : HasDerivAt (fun b : ℂ => (Gamma (2 - b + k))⁻¹)
      ((-1) ^ (n - 1 - k) * (n - 1 - k)! * -1) (n + 1) := by
    exact (hasDerivAt_inv_Gamma_neg_nat (n - 1 - k)).comp_of_eq (n + 1 : ℂ)
      (((hasDerivAt_id' (n + 1 : ℂ)).const_sub 2).add_const (k : ℂ)) hpt.symm
  have h₂ : DifferentiableAt ℂ (fun b : ℂ => (ascPochhammer ℂ k).eval (a - b + 1) / k !)
      (n + 1) := by fun_prop
  rw [he, (h₂.hasDerivAt.fun_mul h₁).deriv, hpt, Gamma_neg_nat_eq_zero, inv_zero, mul_zero,
    zero_add, show a - (n + 1) + 1 = a - n by ring]
  ring

/-- The derivative in `b` at `n + 1` of the coefficient of index `n + j` of
`𝐌(a - b + 1, 2 - b, ·)`, multiplied by `1 / Γ(a + j)`. The derivatives of `1 / Γ` are left as they
are, because `a - n` and `a + j` may be poles of `Γ`; the one of `1 / Γ(a - b + 1)` cancels against
the one from the other term of the bracket. -/
private theorem deriv_regularizedHGFunCoeff_two_sub_add (a : ℂ) (n j : ℕ) :
    deriv (fun b : ℂ => regularizedHGFunCoeff {a - b + 1} {2 - b} (n + j)) (n + 1) *
        (Gamma (a + j))⁻¹ =
      ((n + j)! * j ! : ℂ)⁻¹ *
        (deriv (fun b : ℂ => (Gamma (a - b + 1))⁻¹) (n + 1) +
          (ascPochhammer ℂ (n + j)).eval (a - n) * deriv (fun s : ℂ => (Gamma s)⁻¹) (a + j) +
          digamma (1 + j) * (Gamma (a - n))⁻¹) := by
  have he : (fun b : ℂ => regularizedHGFunCoeff {a - b + 1} {2 - b} (n + j)) =
      fun b => (ascPochhammer ℂ (n + j)).eval (a - b + 1) *
        (((n + j)! : ℂ)⁻¹ * (Gamma (2 - b + (n + j : ℕ)))⁻¹) := by
    funext b
    rw [regularizedHGFunCoeff_singleton, div_eq_mul_inv, mul_inv]
  have hj : ∀ m : ℕ, (1 : ℂ) + j ≠ -m := by
    simpa using TauCeti.natCast_ne_neg_natCast (R := ℂ) (n := 1 + j) (by omega)
  have hpt : (2 : ℂ) - (n + 1) + (n + j : ℕ) = 1 + j := by push_cast; ring
  have hpt' : a - (n + 1) + 1 + (n + j : ℕ) = a + j := by push_cast; ring
  -- the reciprocal Gamma factors
  have h₁ : HasDerivAt (fun b : ℂ => (Gamma (2 - b + (n + j : ℕ)))⁻¹)
      (-digamma (1 + j) * (Gamma (1 + j))⁻¹ * -1) (n + 1) := by
    exact (hasDerivAt_inv_Gamma hj).comp_of_eq (n + 1 : ℂ)
      (((hasDerivAt_id' (n + 1 : ℂ)).const_sub 2).add_const _) hpt.symm
  have h₂ : HasDerivAt (fun b : ℂ => (Gamma (a - b + 1 + (n + j : ℕ)))⁻¹)
      (deriv (fun s : ℂ => (Gamma s)⁻¹) (a + j) * -1) (n + 1) := by
    exact (differentiable_one_div_Gamma (a + j)).hasDerivAt.comp_of_eq (n + 1 : ℂ)
      ((((hasDerivAt_id' (n + 1 : ℂ)).const_sub a).add_const 1).add_const _) hpt'.symm
  have h₃ : DifferentiableAt ℂ (fun b : ℂ => (ascPochhammer ℂ (n + j)).eval (a - b + 1))
      (n + 1) := by fun_prop
  -- `1/Γ(a - b + 1) = (a - b + 1)ₙ₊ⱼ / Γ(a - b + 1 + n + j)`, differentiated at `b = n + 1`
  have hP := (h₃.hasDerivAt.fun_mul h₂).deriv
  have hg : (fun b : ℂ => (ascPochhammer ℂ (n + j)).eval (a - b + 1) *
      (Gamma (a - b + 1 + (n + j : ℕ)))⁻¹) = fun b => (Gamma (a - b + 1))⁻¹ :=
    funext fun b => (inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add _ _).symm
  have hv := inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (a - (n + 1) + 1) (n + j)
  have hΓj : Gamma (1 + j) = j ! := by rw [add_comm, Gamma_nat_eq_factorial]
  rw [hg] at hP
  rw [hpt'] at hP hv
  rw [he, (h₃.hasDerivAt.fun_mul (h₁.const_mul ((n + j)! : ℂ)⁻¹)).deriv, hP, hpt, hΓj,
    show a - n = a - (n + 1) + 1 by ring, hv]
  ring

/-- The `m`-th term of the finite sum in DLMF 13.2.9 is the contribution of the coefficient of index
`n - m` of `𝐌(a - b + 1, 2 - b, ·)`. -/
private theorem neg_one_pow_mul_exp_mul_eq_div_exp_pow (a w : ℂ) {n m : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) :
    (-1) ^ n * (exp (-(n * w)) * (-((-1) ^ (n - 1 - (n - m)) * (n - 1 - (n - m))! *
        (ascPochhammer ℂ (n - m)).eval (a - n) / (n - m)!) * exp w ^ (n - m))) =
      (m - 1)! * (ascPochhammer ℂ (n - m)).eval (1 - a + m) / (n - m)! / exp w ^ m := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hp := TauCeti.ascPochhammer_eval_neg_sub_add_one (a - (p + 1 + i : ℕ)) i
  rw [show -(a - (p + 1 + i : ℕ)) - i + 1 = 1 - a + (p + 1 : ℕ) by push_cast; ring] at hp
  have he : exp (-((p + 1 + i : ℕ) * w)) = (exp w ^ (p + 1 + i))⁻¹ := by
    rw [exp_neg, exp_natCast_mul]
  have hs : (-1 : ℂ) ^ p * (-1) ^ p = 1 := by rw [← mul_pow]; simp
  rw [Nat.add_sub_cancel_left, show p + 1 + i - 1 - i = p by omega, Nat.add_sub_cancel, hp, he]
  field_simp
  linear_combination ((-1) ^ i * (ascPochhammer ℂ i).eval (a - (p + 1 + i : ℕ)) *
    exp w ^ (p + 1 + i)) * hs

/-- The product rule for the bracket of `U` at `b = n + 1`. -/
private theorem deriv_kummerUBracket_natCast_add_one (a w : ℂ) (n : ℕ) :
    deriv (fun b => kummerUBracket a b w) (n + 1) =
      deriv (fun b => regularizedHGFun {a} {b} (exp w)) (n + 1) * (Gamma (a - n))⁻¹ +
          regularizedHGFun {a} {(n : ℂ) + 1} (exp w) *
            deriv (fun b : ℂ => (Gamma (a - b + 1))⁻¹) (n + 1) +
        exp (-(n * w)) * (Gamma a)⁻¹ *
          (w * regularizedHGFun {a - (n + 1) + 1} {2 - ((n : ℂ) + 1)} (exp w) -
            deriv (fun b => regularizedHGFun {a - b + 1} {2 - b} (exp w)) (n + 1)) := by
  have hdA : DifferentiableAt ℂ (fun b : ℂ => regularizedHGFun {a} {b} (exp w)) (n + 1) :=
    differentiable_regularizedHGFun_singleton_right a (exp w) _
  have hdB : DifferentiableAt ℂ (fun b : ℂ => regularizedHGFun {a - b + 1} {2 - b} (exp w))
      (n + 1) := DifferentiableAt.regularizedHGFun_singleton (by fun_prop) (by fun_prop)
        (by fun_prop)
  have hdg : DifferentiableAt ℂ (fun b : ℂ => (Gamma (a - b + 1))⁻¹) (n + 1) :=
    (differentiable_one_div_Gamma.comp (by fun_prop : Differentiable ℂ fun b : ℂ => a - b + 1)) _
  have hdE : HasDerivAt (fun b : ℂ => exp ((1 - b) * w))
      (exp ((1 - (n + 1)) * w) * (-1 * w)) (n + 1) :=
    (((hasDerivAt_id' ((n : ℂ) + 1)).const_sub 1).mul_const w).cexp
  have hF := ((hdA.hasDerivAt.fun_mul hdg.hasDerivAt).fun_sub
    ((hdE.fun_mul hdB.hasDerivAt).mul_const (Gamma a)⁻¹)).deriv
  have hfun : (fun b => kummerUBracket a b w) = fun b =>
      regularizedHGFun {a} {b} (exp w) * (Gamma (a - b + 1))⁻¹ -
        exp ((1 - b) * w) * regularizedHGFun {a - b + 1} {2 - b} (exp w) * (Gamma a)⁻¹ := by
    simp only [kummerUBracket_def, div_eq_mul_inv]
  have hn : a - n = a - (n + 1) + 1 := by ring
  have hE : -((n : ℂ) * w) = (1 - (n + 1)) * w := by ring
  rw [hfun, hF, hn, hE]
  ring

/-- The `k`-th logarithmic term collects the `k`-th terms of the first half of the bracket and the
`(k + n)`-th terms of the second half. -/
private theorem logarithmic_term_eq (a : ℂ) (n k : ℕ) (w : ℂ) :
    (ascPochhammer ℂ k).eval a / (k ! * (n + k)!) * exp w ^ k *
        ((Gamma (a - n))⁻¹ * (w - digamma (1 + k) - digamma (n + k + 1)) -
          (ascPochhammer ℂ (n + k)).eval (a - n) * deriv (fun s : ℂ => (Gamma s)⁻¹) (a + k)) =
      deriv (fun b => regularizedHGFunCoeff {a} {b} k) (n + 1) * exp w ^ k * (Gamma (a - n))⁻¹ +
          regularizedHGFunCoeff {a} {(n : ℂ) + 1} k * exp w ^ k *
            deriv (fun b : ℂ => (Gamma (a - b + 1))⁻¹) (n + 1) +
        exp (-(n * w)) * (Gamma a)⁻¹ *
          (w * (regularizedHGFunCoeff {a - (n + 1) + 1} {2 - ((n : ℂ) + 1)} (k + n) *
              exp w ^ (k + n)) -
            deriv (fun b : ℂ => regularizedHGFunCoeff {a - b + 1} {2 - b} (k + n)) (n + 1) *
              exp w ^ (k + n)) := by
  have hB := deriv_regularizedHGFunCoeff_two_sub_add a n k
  have hG := inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add a k
  have hP := inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (a - n) (n + k)
  rw [show a - n + (n + k : ℕ) = a + k by push_cast; ring] at hP
  have hE : exp (-(n * w)) * exp w ^ (n + k) = exp w ^ k := by
    rw [exp_neg, exp_natCast_mul, pow_add, inv_mul_cancel_left₀ (pow_ne_zero n (exp_ne_zero w))]
  have hk₁ : (n : ℂ) + 1 + k = ((n + k : ℕ) : ℂ) + 1 := by push_cast; ring
  have hk₂ : (2 : ℂ) - (n + 1) + (n + k : ℕ) = k + 1 := by push_cast; ring
  have hC : regularizedHGFunCoeff {a - (n + 1) + 1} {2 - ((n : ℂ) + 1)} (n + k) =
      (ascPochhammer ℂ (n + k)).eval (a - n) * ((n + k)! * k ! : ℂ)⁻¹ := by
    rw [regularizedHGFunCoeff_singleton, hk₂, Gamma_nat_eq_factorial, div_eq_mul_inv,
      show a - (n + 1) + 1 = a - n by ring]
  have hA : regularizedHGFunCoeff {a} {(n : ℂ) + 1} k =
      (ascPochhammer ℂ k).eval a * ((n + k)! * k ! : ℂ)⁻¹ := by
    rw [regularizedHGFunCoeff_singleton, hk₁, Gamma_nat_eq_factorial, div_eq_mul_inv,
      mul_comm (k ! : ℂ)]
  rw [add_comm k n, deriv_regularizedHGFunCoeff_natCast_add_one, hA, hC, hG]
  generalize deriv (fun b : ℂ => regularizedHGFunCoeff {a - b + 1} {2 - b} (n + k)) (n + 1) = d
    at hB ⊢
  linear_combination (ascPochhammer ℂ k).eval a * ((n + k)! * k ! : ℂ)⁻¹ * exp w ^ k * w * hP +
    (ascPochhammer ℂ k).eval a * exp w ^ k * hB +
    (ascPochhammer ℂ k).eval a * (Gamma (a + k))⁻¹ *
      (d - w * (ascPochhammer ℂ (n + k)).eval (a - n) * ((n + k)! * k ! : ℂ)⁻¹) * hE

/-- The logarithmic series of the `b`-derivative of the bracket of `U` at `b = n + 1`. -/
private theorem hasSum_deriv_kummerUBracket_natCast_add_one (a : ℂ) (n : ℕ) (w : ℂ) :
    HasSum (fun k : ℕ => (ascPochhammer ℂ k).eval a / (k ! * (n + k)!) * exp w ^ k *
        ((Gamma (a - n))⁻¹ * (w - digamma (1 + k) - digamma (n + k + 1)) -
          (ascPochhammer ℂ (n + k)).eval (a - n) * deriv (fun s : ℂ => (Gamma s)⁻¹) (a + k)))
      (deriv (fun b => kummerUBracket a b w) (n + 1) + (Gamma a)⁻¹ *
        ∑ k ∈ range n, exp (-(n * w)) *
          (deriv (fun b : ℂ => regularizedHGFunCoeff {a - b + 1} {2 - b} k) (n + 1) *
            exp w ^ k)) := by
  have hA := hasSum_regularizedHGFun (a := {a}) (b := {(n : ℂ) + 1}) (by simp) (exp w)
  have hA' := hasSum_deriv_regularizedHGFun_singleton_parameters (f := fun _ => a) (g := fun b => b)
    (x := (n : ℂ) + 1) analyticAt_const analyticAt_id (exp w)
  have hB := hasSum_regularizedHGFun (a := {a - (n + 1) + 1}) (b := {2 - ((n : ℂ) + 1)})
    (by simp) (exp w)
  have hB' := hasSum_deriv_regularizedHGFun_singleton_parameters (f := fun b => a - b + 1)
    (g := fun b => 2 - b) (x := (n : ℂ) + 1) (by fun_prop) (by fun_prop) (exp w)
  rw [← hasSum_nat_add_iff' n] at hB hB'
  -- the first `n` coefficients of `𝐌(a - n, 1 - n, ·)` vanish, but not their derivatives in `b`
  have hzero : ∑ k ∈ range n, regularizedHGFunCoeff {a - (n + 1) + 1} {2 - ((n : ℂ) + 1)} k *
      exp w ^ k = 0 := sum_eq_zero fun k hk => by
    rw [regularizedHGFunCoeff_eq_zero_right _ _ k (n - 1 - k) (by
      rw [Multiset.mem_singleton, Nat.sub_sub, Nat.cast_sub (by have := mem_range.1 hk; omega)]
      push_cast
      ring), zero_mul]
  rw [hzero, sub_zero] at hB
  convert ((hA'.mul_right (Gamma (a - n))⁻¹).add (hA.mul_right
    (deriv (fun b : ℂ => (Gamma (a - b + 1))⁻¹) (n + 1)))).add
    (((hB.mul_left w).sub hB').mul_left (exp (-(n * w)) * (Gamma a)⁻¹)) using 1
  · exact funext fun k => logarithmic_term_eq a n k w
  · rw [deriv_kummerUBracket_natCast_add_one, ← mul_sum]
    ring

/-- **The logarithmic series of Tricomi's function for every `a`**, on the logarithmic plane: for
all complex `a` and `w` and every natural `n`,

`U(a, n + 1, e^w) = (-1)ⁿ⁺¹ / n! ∑ₖ (a)ₖ / ((n + 1)ₖ k!) e^{kw}
    ((w - ψ(1 + k) - ψ(n + k + 1)) / Γ(a - n) - (a - n)ₙ₊ₖ (1 / Γ)'(a + k))
  + 1 / Γ(a) ∑_{1 ≤ k ≤ n} (k - 1)! (1 - a + k)ₙ₋ₖ / (n - k)! e^{-kw}`,

stated as the convergence of the infinite series to `U` minus the finite sum. If `a` is not a
nonpositive integer, then `(a - n)ₙ₊ₖ (1 / Γ)'(a + k) = -ψ(a + k) / Γ(a - n)`, and this is
`Complex.hasSum_kummerULog_natCast_add_one`. -/
theorem hasSum_kummerULog_natCast_add_one_deriv_inv_Gamma (a : ℂ) (n : ℕ) (w : ℂ) :
    HasSum (fun k : ℕ => (-1) ^ (n + 1) / n ! *
        ((ascPochhammer ℂ k).eval a / ((ascPochhammer ℂ k).eval ((n : ℂ) + 1) * k !) *
          exp w ^ k * ((Gamma (a - n))⁻¹ * (w - digamma (1 + k) - digamma (n + k + 1)) -
            (ascPochhammer ℂ (n + k)).eval (a - n) * deriv (fun s : ℂ => (Gamma s)⁻¹) (a + k))))
      (kummerULog a (n + 1) w - (Gamma a)⁻¹ * ∑ k ∈ Icc 1 n,
        (k - 1)! * (ascPochhammer ℂ (n - k)).eval (1 - a + k) / (n - k)! / exp w ^ k) := by
  have hU : kummerULog a (n + 1) w =
      (-1) ^ (n + 1) * deriv (fun b => kummerUBracket a b w) (n + 1) := by
    have h := kummerULog_intCast a w (n + 1 : ℕ)
    rw [zpow_natCast] at h
    push_cast at h
    exact h
  convert (hasSum_deriv_kummerUBracket_natCast_add_one a n w).mul_left ((-1) ^ (n + 1)) using 1
  · funext k
    have hf : ((n + k)! : ℂ) = n ! * (ascPochhammer ℂ k).eval ((n : ℂ) + 1) :=
      (factorial_mul_ascPochhammer ℂ n k).symm
    rw [hf]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · -- reverse the finite sum
    have hsum : ∑ k ∈ Icc 1 n, ((k - 1)! : ℂ) *
        (ascPochhammer ℂ (n - k)).eval (1 - a + k) / (n - k)! / exp w ^ k =
        ∑ k ∈ range n, (-1) ^ n * (exp (-(n * w)) *
          (deriv (fun b : ℂ => regularizedHGFunCoeff {a - b + 1} {2 - b} k) (n + 1) *
            exp w ^ k)) := by
      refine sum_nbij' (n - ·) (n - ·) (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_)
        (fun k hk => ?_) (fun k hk => ?_)
      all_goals simp only [mem_Icc, mem_range] at hk ⊢
      any_goals omega
      rw [deriv_regularizedHGFunCoeff_two_sub_of_lt a (by omega),
        neg_one_pow_mul_exp_mul_eq_div_exp_pow a w hk.1 hk.2]
    rw [hU, hsum, mul_add, ← mul_sum]
    ring

/-- **DLMF 13.2.9** on the logarithmic plane: if `a` is not a nonpositive integer, then for every
natural `n` and every complex `w`,

`U(a, n + 1, e^w) = (-1)ⁿ⁺¹ / (n! Γ(a - n)) ∑ₖ (a)ₖ / ((n + 1)ₖ k!) e^{kw}
    (w + ψ(a + k) - ψ(1 + k) - ψ(n + k + 1))
  + 1 / Γ(a) ∑_{1 ≤ k ≤ n} (k - 1)! (1 - a + k)ₙ₋ₖ / (n - k)! e^{-kw}`,

stated as the convergence of the infinite series to `U` minus the finite sum. At `a ∈ {1, …, n}` the
factor `1 / Γ(a - n)` is zero and only the finite sum is left. -/
theorem hasSum_kummerULog_natCast_add_one {a : ℂ} (ha : ∀ m : ℕ, a ≠ -m) (n : ℕ) (w : ℂ) :
    HasSum (fun k : ℕ => (-1) ^ (n + 1) / (n ! * Gamma (a - n)) *
        ((ascPochhammer ℂ k).eval a / ((ascPochhammer ℂ k).eval ((n : ℂ) + 1) * k !) *
          exp w ^ k * (w + digamma (a + k) - digamma (1 + k) - digamma (n + k + 1))))
      (kummerULog a (n + 1) w - (Gamma a)⁻¹ * ∑ k ∈ Icc 1 n,
        (k - 1)! * (ascPochhammer ℂ (n - k)).eval (1 - a + k) / (n - k)! / exp w ^ k) := by
  refine (hasSum_kummerULog_natCast_add_one_deriv_inv_Gamma a n w).congr_fun fun k => ?_
  have h := inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (a - n) (n + k)
  rw [show a - n + (n + k : ℕ) = a + k by push_cast; ring] at h
  rw [(hasDerivAt_inv_Gamma (TauCeti.add_natCast_ne_neg_natCast ha k)).deriv, ← div_div,
    div_eq_mul_inv _ (Gamma (a - n))]
  linear_combination (-1) ^ (n + 1) / n ! *
    ((ascPochhammer ℂ k).eval a / ((ascPochhammer ℂ k).eval ((n : ℂ) + 1) * k !) *
      exp w ^ k * digamma (a + k)) * h

/-- **DLMF 13.2.9**: if `a` is not a nonpositive integer, then for every natural `n` and `z ≠ 0`,

`U(a, n + 1, z) = (-1)ⁿ⁺¹ / (n! Γ(a - n)) ∑ₖ (a)ₖ / ((n + 1)ₖ k!) zᵏ
    (log z + ψ(a + k) - ψ(1 + k) - ψ(n + k + 1))
  + 1 / Γ(a) ∑_{1 ≤ k ≤ n} (k - 1)! (1 - a + k)ₙ₋ₖ / (n - k)! z⁻ᵏ`.

The hypothesis on `a` is needed: `U(0, 1, z) = 1`, while the right side vanishes at `a = n = 0`. At
`z = 0` the principal branch takes the junk value `U(a, n + 1, 1)`. -/
theorem hasSum_kummerU_natCast_add_one {a : ℂ} (ha : ∀ m : ℕ, a ≠ -m) (n : ℕ) {z : ℂ}
    (hz : z ≠ 0) :
    HasSum (fun k : ℕ => (-1) ^ (n + 1) / (n ! * Gamma (a - n)) *
        ((ascPochhammer ℂ k).eval a / ((ascPochhammer ℂ k).eval ((n : ℂ) + 1) * k !) *
          z ^ k * (log z + digamma (a + k) - digamma (1 + k) - digamma (n + k + 1))))
      (kummerU a (n + 1) z - (Gamma a)⁻¹ * ∑ k ∈ Icc 1 n,
        (k - 1)! * (ascPochhammer ℂ (n - k)).eval (1 - a + k) / (n - k)! / z ^ k) := by
  simpa only [exp_log hz, ← kummerU_def] using hasSum_kummerULog_natCast_add_one ha n (log z)

/-- **The logarithmic series at `b = 1`**, where there is no finite sum: if `a` is not a nonpositive
integer, then for `z ≠ 0`,
`U(a, 1, z) = -1 / Γ(a) ∑ₖ (a)ₖ / (k!)² zᵏ (log z + ψ(a + k) - 2 ψ(1 + k))`. -/
theorem hasSum_kummerU_one_right {a : ℂ} (ha : ∀ m : ℕ, a ≠ -m) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => -(Gamma a)⁻¹ * ((ascPochhammer ℂ k).eval a / (k ! : ℂ) ^ 2 * z ^ k *
        (log z + digamma (a + k) - 2 * digamma (1 + k))))
      (kummerU a 1 z) := by
  have h := hasSum_kummerU_natCast_add_one ha 0 hz
  simp only [Nat.cast_zero, zero_add, sub_zero, Icc_eq_empty_of_lt one_pos, sum_empty, mul_zero,
    ascPochhammer_eval_one] at h
  refine h.congr_fun fun k => ?_
  rw [add_comm (k : ℂ) 1]
  simp only [Nat.factorial_zero, Nat.cast_one, pow_one]
  ring

/-- **The logarithmic series at `b = 1 - n`** on the logarithmic plane: if `a + n` is not a
nonpositive integer, then for every complex `w`, `U(a, 1 - n, e^w) = e^{nw} U(a + n, n + 1, e^w)`
(DLMF 13.2.11) has the expansion of `Complex.hasSum_kummerULog_natCast_add_one`, multiplied by
`e^{nw}`. See `Complex.hasSum_kummerU_one_sub_natCast` for the formula. -/
theorem hasSum_kummerULog_one_sub_natCast {a : ℂ} {n : ℕ} (ha : ∀ m : ℕ, a + n ≠ -m) (w : ℂ) :
    HasSum (fun k : ℕ => exp w ^ n * ((-1) ^ (n + 1) / (n ! * Gamma a) *
        ((ascPochhammer ℂ k).eval (a + n) / ((ascPochhammer ℂ k).eval ((n : ℂ) + 1) * k !) *
          exp w ^ k * (w + digamma (a + n + k) - digamma (1 + k) - digamma (n + k + 1)))))
      (kummerULog a (1 - n) w - exp w ^ n * ((Gamma (a + n))⁻¹ * ∑ k ∈ Icc 1 n,
        (k - 1)! * (ascPochhammer ℂ (n - k)).eval (1 - (a + n) + k) / (n - k)! / exp w ^ k)) := by
  have h := (hasSum_kummerULog_natCast_add_one ha n w).mul_left (exp w ^ n)
  have hU : kummerULog a (1 - n) w = exp w ^ n * kummerULog (a + n) (n + 1) w := by
    rw [kummerULog_eq_exp_mul_kummerULog_sub_add_one_two_sub, sub_sub_cancel, exp_natCast_mul]
    congr 2 <;> ring
  rwa [add_sub_cancel_right, mul_sub, ← hU] at h

/-- **The logarithmic series at `b = 1 - n`**: if `a + n` is not a nonpositive integer, then for
`z ≠ 0`, `U(a, 1 - n, z) = zⁿ U(a + n, n + 1, z)` (DLMF 13.2.11), that is

`U(a, 1 - n, z) = zⁿ ((-1)ⁿ⁺¹ / (n! Γ(a)) ∑ₖ (a + n)ₖ / ((n + 1)ₖ k!) zᵏ
    (log z + ψ(a + n + k) - ψ(1 + k) - ψ(n + k + 1))
  + 1 / Γ(a + n) ∑_{1 ≤ k ≤ n} (k - 1)! (1 - a - n + k)ₙ₋ₖ / (n - k)! z⁻ᵏ)`.

The hypothesis on `a + n` is needed: `U(0, 1, z) = 1`, while the right side vanishes at
`a = n = 0`. -/
theorem hasSum_kummerU_one_sub_natCast {a : ℂ} {n : ℕ} (ha : ∀ m : ℕ, a + n ≠ -m) {z : ℂ}
    (hz : z ≠ 0) :
    HasSum (fun k : ℕ => z ^ n * ((-1) ^ (n + 1) / (n ! * Gamma a) *
        ((ascPochhammer ℂ k).eval (a + n) / ((ascPochhammer ℂ k).eval ((n : ℂ) + 1) * k !) *
          z ^ k * (log z + digamma (a + n + k) - digamma (1 + k) - digamma (n + k + 1)))))
      (kummerU a (1 - n) z - z ^ n * ((Gamma (a + n))⁻¹ * ∑ k ∈ Icc 1 n,
        (k - 1)! * (ascPochhammer ℂ (n - k)).eval (1 - (a + n) + k) / (n - k)! / z ^ k)) := by
  simpa only [exp_log hz, ← kummerU_def] using hasSum_kummerULog_one_sub_natCast ha (log z)

end Complex

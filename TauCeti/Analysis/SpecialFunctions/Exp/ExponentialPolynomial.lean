/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Analysis.Calculus.LocalExtr.Rolle
import TauCeti.LinearAlgebra.Vandermonde

/-!
# Zeros of exponential polynomials

A real *exponential polynomial* is a function `f(x) = ∑ₖ pₖ(x) exp(γₖ x)` with real polynomials
`pₖ` and real exponents `γₖ`, indexed by a finite set. If the index set is nonempty, the
exponents are pairwise distinct and the `pₖ` are nonzero, then `f` has fewer than
`∑ₖ (deg pₖ + 1)` real zeros (`TauCeti.card_lt_of_sum_eval_mul_exp_eq_zero`); in particular its
zero set is finite. Nonemptiness is needed: the empty sum vanishes everywhere.
For a single term this is the bound on the number of roots of a polynomial.

This zero estimate is used in Schneider's proof of the Gelfond–Schneider theorem for real
numbers: an auxiliary function `∑ᵢⱼ aᵢⱼ zⁱ exp(j z log α)` cannot vanish at more real points
than the number of its coefficients.

Over the complex numbers, an *exponential sum* `E(z) = ∑ᵢ cᵢ exp(ρᵢ z)` with constant
coefficients has derivatives `E⁽ᵏ⁾(z) = ∑ᵢ cᵢ ρᵢᵏ exp(ρᵢ z)`. If the frequencies `ρᵢ` are pairwise
distinct and the coefficients are not all zero, then at every point `z₀` one of the first `N`
derivatives is nonzero, `N` being the number of terms, because the Vandermonde matrix of the
`ρᵢ` is invertible. So `E` vanishes to order less than `N` everywhere; in particular `E` is not
identically zero. This bounds the order of the first nonvanishing derivative of Gelfond's
auxiliary function `∑ₐ,ᵦ ηₐᵦ exp((a + bβ) λ z)` in his proof of the Gelfond–Schneider theorem.

## Main results

* `Finset.hasDerivAt_sum_eval_mul_exp`: the derivative of `∑ₖ pₖ(x) exp(γₖ x)` is again an
  exponential polynomial, `∑ₖ (pₖ' + γₖ pₖ)(x) exp(γₖ x)`.
* `Finset.sum_mul_exp_sub_mul`, `Finset.sum_mul_cexp_sub_mul`: shifting every exponent of a real
  or complex sum `∑ₖ aₖ exp(γₖ x)` by `-c` multiplies it by `exp(-c x)`.
* `TauCeti.card_lt_of_sum_eval_mul_exp_eq_zero`: for a nonempty finite index set, pairwise
  distinct exponents `γₖ` and nonzero `pₖ`, a finite set of zeros of `∑ₖ pₖ(x) exp(γₖ x)` has
  fewer than `∑ₖ (deg pₖ + 1)` points.
* `TauCeti.finite_setOf_sum_eval_mul_exp_eq_zero`: under the same hypotheses, the zero set of
  such a function is finite.
* `Finset.iteratedDeriv_sum_mul_cexp`: the iterated derivatives of a complex exponential sum.
* `TauCeti.exists_lt_card_iteratedDeriv_sum_mul_cexp_ne_zero`: with pairwise distinct frequencies
  and coefficients not all zero, one of the first `N` derivatives of `∑ᵢ cᵢ exp(ρᵢ z)` is nonzero
  at every point.
* `TauCeti.analyticOrderAt_sum_mul_cexp_lt_card`: under the same hypotheses, the order of
  vanishing of `∑ᵢ cᵢ exp(ρᵢ z)` at every point is less than the number `N` of terms.
* `Finset.iteratedDeriv_sum_eval_mul_cexp`: the `n`-th derivative of a complex exponential
  polynomial `∑ₖ pₖ(z) exp(γₖ z)` applies `r ↦ r' + γₖ r` `n` times to each `pₖ`.
* `TauCeti.eq_zero_of_sum_eval_mul_cexp_eq_zero_of_injOn`,
  `TauCeti.eq_zero_of_sum_eval_mul_cexp_eq_zero`: complex exponential polynomials with pairwise
  distinct frequencies are linearly independent over `ℂ[X]`.

## References

* J.-H. Evertse, *Diophantine Approximation*, lecture notes (2019), ch. 4, §4.4, Lemma 4.23.
* M. Karatarakis and F. Wiedijk, *A formalization of the Gelfond–Schneider theorem*,
  arXiv:2603.24823 (2026), §3.
* M. Karatarakis, formalization of Baker's theorem (`mkaratarakis/mathlib4`, branch `baker`,
  commit `1d51891b5b`, `Mathlib/NumberTheory/Transcendental/Baker/ExpIndep.lean`, Apache 2.0).
-/

public section

open Finset Polynomial

namespace Finset

/-- The derivative of `∑ₖ pₖ(x) exp(γₖ x)` is `∑ₖ (pₖ' + γₖ pₖ)(x) exp(γₖ x)`. -/
theorem hasDerivAt_sum_eval_mul_exp {ι : Type*} (s : Finset ι) (γ : ι → ℝ)
    (p : ι → ℝ[X]) (x : ℝ) :
    HasDerivAt (fun x ↦ ∑ i ∈ s, (p i).eval x * Real.exp (γ i * x))
      (∑ i ∈ s, (derivative (p i) + C (γ i) * p i).eval x * Real.exp (γ i * x)) x := by
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  refine (((p i).hasDerivAt x).fun_mul ((hasDerivAt_id' x).const_mul (γ i)).exp).congr_deriv ?_
  simp only [eval_add, eval_mul, eval_C, mul_one]
  ring

/-- Shifting every exponent of `∑ₖ aₖ exp(γₖ x)` by `-c` multiplies it by `exp(-c x)`. -/
theorem sum_mul_exp_sub_mul {ι : Type*} (s : Finset ι) (γ a : ι → ℝ) (c x : ℝ) :
    ∑ i ∈ s, a i * Real.exp ((γ i - c) * x) =
      Real.exp (-(c * x)) * ∑ i ∈ s, a i * Real.exp (γ i * x) := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

end Finset

namespace TauCeti

/-- **Zero estimate for real exponential polynomials** (Evertse, Lemma 4.23). Let `s` be a
nonempty finite index set, `γ` exponents that are pairwise distinct on `s`, and `p` nonzero real
polynomials. Then every finite set `Z` of zeros of `x ↦ ∑ₖ pₖ(x) exp(γₖ x)` has fewer than
`∑ₖ (deg pₖ + 1)` points. -/
theorem card_lt_of_sum_eval_mul_exp_eq_zero {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {γ : ι → ℝ} (hγ : Set.InjOn γ s) {p : ι → ℝ[X]} (hp : ∀ i ∈ s, p i ≠ 0) {Z : Finset ℝ}
    (hZ : ∀ x ∈ Z, ∑ i ∈ s, (p i).eval x * Real.exp (γ i * x) = 0) :
    #Z < ∑ i ∈ s, ((p i).natDegree + 1) := by
  classical
  -- Induction on the number of terms. Multiplying by `exp(-γₐ x)` does not change the zeros and
  -- makes the exponent of `pₐ` equal to `0`. Differentiating `deg pₐ + 1` times removes this
  -- term, while every other term `q(x) exp(δ x)` with `δ ≠ 0` becomes
  -- `((d/dx + δ) ^ (deg pₐ + 1) q)(x) exp(δ x)`, whose polynomial has the same degree as `q`.
  -- By Rolle's theorem each differentiation loses at most one zero.
  induction hs using Finset.Nonempty.cons_induction generalizing γ p Z with
  | singleton a =>
    -- A single term `p(x) exp(γ x)` vanishes exactly at the roots of `p`.
    rw [sum_singleton, Nat.lt_succ_iff]
    refine card_le_degree_of_subset_roots fun x hx ↦
      (mem_roots (hp a (mem_singleton_self a))).2 ?_
    simpa [Real.exp_ne_zero] using hZ x hx
  | cons a t hat _ ih =>
    simp only [Finset.mem_cons, forall_eq_or_imp] at hp
    have hγ' : Set.InjOn γ t := hγ.mono (by simp)
    -- Shift the exponents by `-γ a` and differentiate `N = deg p_a + 1` times.
    set δ : ι → ℝ := fun i ↦ γ i - γ a
    set D : ℝ → ℝ[X] → ℝ[X] := fun d r ↦ derivative r + C d * r
    set N := (p a).natDegree + 1
    set F : ℕ → ℝ → ℝ := fun n x ↦
      ∑ i ∈ cons a t hat, ((D (δ i))^[n] (p i)).eval x * Real.exp (δ i * x)
    have hF : ∀ n < N, ∀ x, HasDerivAt (F n) (F (n + 1) x) x := fun n _ x ↦ by
      simpa only [F, Function.iterate_succ_apply'] using
        (cons a t hat).hasDerivAt_sum_eval_mul_exp δ (fun i ↦ (D (δ i))^[n] (p i)) x
    have hF₀ : ∀ x ∈ Z, F 0 x = 0 := fun x hx ↦ by
      have h := sum_mul_exp_sub_mul (cons a t hat) γ (fun i ↦ (p i).eval x) (γ a) x
      rw [hZ x hx, mul_zero] at h
      simpa only [F, δ, Function.iterate_zero_apply] using h
    obtain ⟨Z', -, hZ', hcard⟩ := exists_card_le_card_add_of_hasDerivAt (t := Set.univ)
      (fun x _ ↦ (hF 0 (Nat.succ_pos _) x).continuousAt.continuousWithinAt)
      (fun n hn x _ ↦ hF n hn x) (fun x _ ↦ Set.mem_univ x) hF₀
    -- The term of index `a` has exponent `0`, so it disappears after `N` differentiations.
    have hδ : ∀ i ∈ t, δ i ≠ 0 := fun i hi h ↦
      hat (hγ (by simp [hi]) (by simp) (sub_eq_zero.1 h) ▸ hi)
    have hDa : (D (δ a))^[N] (p a) = 0 := by
      simp only [D, δ, sub_self, map_zero, zero_mul, add_zero]
      exact iterate_derivative_eq_zero (Nat.lt_succ_self _)
    have hFN : ∀ x, F N x = ∑ i ∈ t, ((D (δ i))^[N] (p i)).eval x * Real.exp (δ i * x) :=
      fun x ↦ by simp only [F, sum_cons, hDa, eval_zero, zero_mul, zero_add]
    have hlt := ih (γ := δ) (fun i hi j hj h ↦ hγ' hi hj (sub_left_inj.1 h))
      (p := fun i ↦ (D (δ i))^[N] (p i))
      (fun i hi ↦ (iterate_derivative_add_C_mul_eq_zero_iff (hδ i hi) N).not.2 (hp.2 i hi))
      (fun x hx ↦ (hFN x).symm.trans (hZ' x hx))
    rw [sum_congr rfl fun i hi ↦ by
      rw [natDegree_iterate_derivative_add_C_mul (hδ i hi) N]] at hlt
    rw [sum_cons]
    omega

/-- The zero set of a real exponential polynomial `x ↦ ∑ₖ pₖ(x) exp(γₖ x)`, with nonzero
polynomials `pₖ` and exponents `γₖ` pairwise distinct on a nonempty finite index set, is
finite. -/
theorem finite_setOf_sum_eval_mul_exp_eq_zero {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {γ : ι → ℝ} (hγ : Set.InjOn γ s) {p : ι → ℝ[X]} (hp : ∀ i ∈ s, p i ≠ 0) :
    {x : ℝ | ∑ i ∈ s, (p i).eval x * Real.exp (γ i * x) = 0}.Finite := by
  by_contra h
  obtain ⟨Z, hZ, hcard⟩ := Set.Infinite.exists_subset_card_eq h (∑ i ∈ s, ((p i).natDegree + 1))
  exact (card_lt_of_sum_eval_mul_exp_eq_zero hs hγ hp fun x hx ↦ hZ hx).ne hcard

end TauCeti

/-! ### Complex exponential sums -/

namespace Finset

/-- The `k`-th derivative of the exponential sum `∑ᵢ cᵢ exp(ρᵢ z)` is `∑ᵢ cᵢ ρᵢᵏ exp(ρᵢ z)`. -/
@[simp]
theorem iteratedDeriv_sum_mul_cexp {ι : Type*} (s : Finset ι) (c ρ : ι → ℂ) (k : ℕ) :
    iteratedDeriv k (fun z ↦ ∑ i ∈ s, c i * Complex.exp (ρ i * z)) =
      fun z ↦ ∑ i ∈ s, c i * ρ i ^ k * Complex.exp (ρ i * z) := by
  funext z
  rw [iteratedDeriv_fun_sum fun i _ ↦ by fun_prop]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul, mul_assoc]

end Finset

namespace TauCeti

/-- Let the frequencies `ρ` be pairwise distinct on a finite set `s` of indices, and let the
coefficients `c` be nonzero somewhere on `s`. Then at every point `z₀` one of the first `#s`
derivatives of `z ↦ ∑ i ∈ s, c i * exp (ρ i * z)` is nonzero. -/
theorem exists_lt_card_iteratedDeriv_sum_mul_cexp_ne_zero {ι : Type*} {s : Finset ι}
    {ρ : ι → ℂ} (hρ : Set.InjOn ρ s) {c : ι → ℂ} (hc : ∃ i ∈ s, c i ≠ 0) (z₀ : ℂ) :
    ∃ k < #s, iteratedDeriv k (fun z ↦ ∑ i ∈ s, c i * Complex.exp (ρ i * z)) z₀ ≠ 0 := by
  obtain ⟨i, hi, hci⟩ := hc
  obtain ⟨k, hk, hne⟩ := exists_lt_card_sum_mul_pow_ne_zero (w := fun i ↦ c i *
    Complex.exp (ρ i * z₀)) hρ ⟨i, hi, mul_ne_zero hci (Complex.exp_ne_zero _)⟩
  refine ⟨k, hk, ?_⟩
  rw [s.iteratedDeriv_sum_mul_cexp]
  convert hne using 2 with i
  ring

/-- Let the frequencies `ρ` be pairwise distinct on a finite set `s` of indices, and let the
coefficients `c` be nonzero somewhere on `s`. Then the exponential sum
`z ↦ ∑ i ∈ s, c i * exp (ρ i * z)` vanishes to order less than `#s` at every point. In particular
it is not identically zero. -/
theorem analyticOrderAt_sum_mul_cexp_lt_card {ι : Type*} {s : Finset ι} {ρ : ι → ℂ}
    (hρ : Set.InjOn ρ s) {c : ι → ℂ} (hc : ∃ i ∈ s, c i ≠ 0) (z₀ : ℂ) :
    analyticOrderAt (fun z ↦ ∑ i ∈ s, c i * Complex.exp (ρ i * z)) z₀ < #s := by
  obtain ⟨k, hk, hne⟩ := exists_lt_card_iteratedDeriv_sum_mul_cexp_ne_zero hρ hc z₀
  by_contra! h
  have hE : AnalyticAt ℂ (fun z ↦ ∑ i ∈ s, c i * Complex.exp (ρ i * z)) z₀ := by fun_prop
  exact hne ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hE).1 h k hk)

end TauCeti

/-! ### Complex exponential polynomials -/

namespace Finset

/-- The derivative of `∑ₖ pₖ(z) exp(γₖ z)` is `∑ₖ (pₖ' + γₖ pₖ)(z) exp(γₖ z)`. -/
theorem hasDerivAt_sum_eval_mul_cexp {ι : Type*} (s : Finset ι) (γ : ι → ℂ)
    (p : ι → ℂ[X]) (z : ℂ) :
    HasDerivAt (fun z ↦ ∑ i ∈ s, (p i).eval z * Complex.exp (γ i * z))
      (∑ i ∈ s, (derivative (p i) + C (γ i) * p i).eval z * Complex.exp (γ i * z)) z := by
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  refine (((p i).hasDerivAt z).fun_mul ((hasDerivAt_id' z).const_mul (γ i)).cexp).congr_deriv ?_
  simp only [eval_add, eval_mul, eval_C, mul_one]
  ring

/-- Shifting every exponent of `∑ₖ aₖ exp(γₖ z)` by `-c` multiplies it by `exp(-c z)`. -/
theorem sum_mul_cexp_sub_mul {ι : Type*} (s : Finset ι) (γ a : ι → ℂ) (c z : ℂ) :
    ∑ i ∈ s, a i * Complex.exp ((γ i - c) * z) =
      Complex.exp (-(c * z)) * ∑ i ∈ s, a i * Complex.exp (γ i * z) := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

/-- Iterated differentiation of `∑ₖ pₖ(z) exp(γₖ z)` applies `r ↦ r' + γₖ r` to each coefficient
polynomial `pₖ`. -/
@[simp]
theorem iteratedDeriv_sum_eval_mul_cexp {ι : Type*} (s : Finset ι) (γ : ι → ℂ)
    (p : ι → ℂ[X]) (n : ℕ) :
    iteratedDeriv n (fun z ↦ ∑ i ∈ s, (p i).eval z * Complex.exp (γ i * z)) =
      fun z ↦ ∑ i ∈ s,
        ((fun r ↦ derivative r + C (γ i) * r)^[n] (p i)).eval z * Complex.exp (γ i * z) := by
  induction n with
  | zero => ext z; simp
  | succ n ih =>
    funext z
    rw [iteratedDeriv_succ, ih, (s.hasDerivAt_sum_eval_mul_cexp γ _ z).deriv]
    simp only [Function.iterate_succ_apply']

end Finset

namespace TauCeti

/-- **Linear independence of univariate complex exponential polynomials** for frequencies
injective on `s`: if `∑ i ∈ s, (p i)(z) exp(γ i * z) = 0` for every `z : ℂ`, then every
coefficient polynomial `p i` on `s` is zero. -/
theorem eq_zero_of_sum_eval_mul_cexp_eq_zero_of_injOn {ι : Type*} {s : Finset ι}
    {γ : ι → ℂ} (hγ : Set.InjOn γ s) {p : ι → ℂ[X]}
    (h : ∀ z : ℂ, ∑ i ∈ s, (p i).eval z * Complex.exp (γ i * z) = 0) :
    ∀ i ∈ s, p i = 0 := by
  -- Shift the exponents by `-γ a` and differentiate `deg(p a) + 1` times to annihilate the `a`
  -- term while keeping the `q ↦ q' + (γ i - γ a) q` operator injective on the remaining terms.
  induction s using Finset.cons_induction generalizing γ p with
  | empty => simp
  | cons a t hat ih =>
    set δ : ι → ℂ := fun i ↦ γ i - γ a
    set D : ℂ → ℂ[X] → ℂ[X] := fun d r ↦ derivative r + C d * r
    set N := (p a).natDegree + 1
    have hshift :
        (fun z ↦ ∑ i ∈ cons a t hat, (p i).eval z * Complex.exp (δ i * z)) = fun _ ↦ 0 := by
      funext z
      have hz := sum_mul_cexp_sub_mul (cons a t hat) γ (fun i ↦ (p i).eval z) (γ a) z
      rw [h z, mul_zero] at hz
      simpa only [δ] using hz
    have hN : ∀ z : ℂ, ∑ i ∈ t, ((D (δ i))^[N] (p i)).eval z * Complex.exp (δ i * z) = 0 := by
      intro z
      have hderiv := congrFun ((cons a t hat).iteratedDeriv_sum_eval_mul_cexp δ p N) z
      rw [hshift, iteratedDeriv_const, sum_cons] at hderiv
      have hDa : (D (δ a))^[N] (p a) = 0 := by
        simp only [D, δ, sub_self, map_zero, zero_mul, add_zero]
        exact iterate_derivative_eq_zero (Nat.lt_succ_self _)
      simpa only [D, hDa, eval_zero, zero_mul, zero_add, ite_self] using hderiv.symm
    have hγ' : Set.InjOn δ t := fun i hi j hj hij ↦
      hγ (mem_cons_of_mem hi) (mem_cons_of_mem hj) (sub_left_inj.1 hij)
    have ht : ∀ i ∈ t, p i = 0 := fun i hi ↦ by
      have hδ : δ i ≠ 0 := fun h0 ↦
        hat (hγ (mem_cons_of_mem hi) (mem_cons_self a t) (sub_eq_zero.1 h0) ▸ hi)
      exact (iterate_derivative_add_C_mul_eq_zero_iff hδ N).1 (ih hγ' hN i hi)
    have hpa : p a = 0 := by
      apply (p a).eq_zero_of_infinite_isRoot
      refine Set.infinite_univ.mono fun z _ ↦ ?_
      have hz := h z
      rw [sum_cons, sum_eq_zero fun i hi ↦ by simp [ht i hi], add_zero,
        mul_eq_zero, or_iff_left (Complex.exp_ne_zero _)] at hz
      exact hz
    exact (forall_mem_cons _ _).2 ⟨hpa, ht⟩

/-- **Linear independence of univariate complex exponential polynomials**: if
`∑ c ∈ s, (p c)(z) exp(c z) = 0` for every `z : ℂ`, then `p c = 0` for all `c ∈ s`. -/
theorem eq_zero_of_sum_eval_mul_cexp_eq_zero {s : Finset ℂ} {p : ℂ → ℂ[X]}
    (h : ∀ z : ℂ, ∑ c ∈ s, (p c).eval z * Complex.exp (c * z) = 0) :
    ∀ c ∈ s, p c = 0 :=
  eq_zero_of_sum_eval_mul_cexp_eq_zero_of_injOn (fun _ _ _ _ ↦ id) h

/-- A complex exponential polynomial with pairwise distinct frequencies on `s` vanishes everywhere
if and only if all of its coefficient polynomials on `s` vanish. -/
theorem sum_eval_mul_cexp_eq_zero_iff_of_injOn {ι : Type*} {s : Finset ι} {γ : ι → ℂ}
    (hγ : Set.InjOn γ s) {p : ι → ℂ[X]} :
    (∀ z : ℂ, ∑ i ∈ s, (p i).eval z * Complex.exp (γ i * z) = 0) ↔
      ∀ i ∈ s, p i = 0 :=
  ⟨eq_zero_of_sum_eval_mul_cexp_eq_zero_of_injOn hγ, fun hp z ↦
    sum_eq_zero fun i hi ↦ by simp [hp i hi]⟩

/-- A complex exponential polynomial indexed by a finite set of frequencies vanishes everywhere
if and only if all of its coefficient polynomials vanish. -/
theorem sum_eval_mul_cexp_eq_zero_iff {s : Finset ℂ} {p : ℂ → ℂ[X]} :
    (∀ z : ℂ, ∑ c ∈ s, (p c).eval z * Complex.exp (c * z) = 0) ↔
      ∀ c ∈ s, p c = 0 :=
  sum_eval_mul_cexp_eq_zero_iff_of_injOn (fun _ _ _ _ ↦ id)

/-- Uniqueness of polynomial coefficients in a univariate complex exponential polynomial expansion
with pairwise distinct frequencies on `s`. -/
theorem sum_eval_mul_cexp_eq_iff_of_injOn {ι : Type*} {s : Finset ι} {γ : ι → ℂ}
    (hγ : Set.InjOn γ s) {p q : ι → ℂ[X]} :
    (∀ z : ℂ, ∑ i ∈ s, (p i).eval z * Complex.exp (γ i * z) =
      ∑ i ∈ s, (q i).eval z * Complex.exp (γ i * z)) ↔ ∀ i ∈ s, p i = q i := by
  constructor
  · intro h
    have hz : ∀ z : ℂ, ∑ i ∈ s, (p i - q i).eval z * Complex.exp (γ i * z) = 0 := fun z ↦ by
      simp only [eval_sub, sub_mul, sum_sub_distrib, h z, sub_self]
    exact fun i hi ↦ sub_eq_zero.1 (eq_zero_of_sum_eval_mul_cexp_eq_zero_of_injOn hγ hz i hi)
  · exact fun h z ↦ sum_congr rfl fun i hi ↦ by rw [h i hi]

/-- Uniqueness of polynomial coefficients in a univariate complex exponential polynomial
expansion. -/
theorem sum_eval_mul_cexp_eq_iff {s : Finset ℂ} {p q : ℂ → ℂ[X]} :
    (∀ z : ℂ, ∑ c ∈ s, (p c).eval z * Complex.exp (c * z) =
      ∑ c ∈ s, (q c).eval z * Complex.exp (c * z)) ↔ ∀ c ∈ s, p c = q c :=
  sum_eval_mul_cexp_eq_iff_of_injOn (fun _ _ _ _ ↦ id)

end TauCeti

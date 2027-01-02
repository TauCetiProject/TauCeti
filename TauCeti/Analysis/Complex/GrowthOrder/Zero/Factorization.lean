/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.GrowthOrder
public import TauCeti.Analysis.Complex.GrowthOrder.Exponential
public import TauCeti.Analysis.Analytic.ExtractZeros

import Mathlib.Analysis.Polynomial.Basic

/-!
# Removing a zero without increasing the order of growth

An entire function that is not identically zero factors as `(z - c)^m * g(z)`, where
`m = analyticOrderNatAt f c` and `g` is entire and nonzero at `c`. The cofactor has the
same upper bound `TauCeti.OrderLE` on its growth. This holds at every complex center and
for every real order, including the native convention for constants at negative order.

This is the origin-zero removal step preceding Hadamard factorization. Analytic extraction
uses the finite-zero factorization API; away from a sufficiently large disk the cofactor
is bounded in norm by the original function. The origin factor also occurs in Matteo Cipollina's
PNT+ Hadamard denominator.

Removing finitely many zeros in turn gives the finite-zero case of Hadamard factorization: an
entire function of order at most `ρ` with only finitely many zeros is `P(z) exp(Q(z))` for
polynomials `P` and `Q` with `Q` of natural degree at most `⌊ρ⌋₊`
(`TauCeti.OrderLE.exists_eq_polynomial_eval_mul_cexp_of_finite_zeros`). When `Q` has natural
degree at most one, `P(z) exp(Q(z))` is `O(exp (c ‖z‖))` at infinity for some real `c`
(`TauCeti.exists_isBigO_polynomial_eval_mul_cexp_of_natDegree_le_one`).

Below order two, failure of every exponential growth bound forces infinitely many
zeros. The factorial criterion along the even integers is one application. The argument
extracts the infinitude proof in
`TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.InfinitelyManyZeros`.

## References

* K. S. Kedlaya, [*Notes on analytic number theory*](https://kskedlaya.org/papers/ant-ptx.pdf),
  Theorem 8.7 proof (p.49) and Exercise 8.4.10 (p.52), for the Hadamard growth estimates.
* A. Kupers, *Lectures on complex analysis*, §14.1, the finite-order Hadamard context.
* [PNT+ Hadamard factorization](https://github.com/TauCetiProject/PrimeNumberTheoremAnd/blob/58bf81d2ac766ad4a1f64583fc5ca6403a22f2fb/PrimeNumberTheoremAnd/Mathlib/Analysis/Complex/HadamardFactorization.lean#L219).
-/

public section

open Complex Filter Asymptotics Bornology Topology

namespace TauCeti

/-- If an entire function is not identically zero and has growth bounded by `OrderLE f ρ`,
then removing its full zero at any center gives an entire cofactor nonzero there,
with the same upper bound `OrderLE g ρ`. -/
theorem OrderLE.exists_eq_sub_pow_mul {f : ℂ → ℂ} {ρ : ℝ}
    (h : OrderLE f ρ) (hf : Differentiable ℂ f) (hnot : ∃ z, f z ≠ 0) (c : ℂ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g c ≠ 0 ∧ OrderLE g ρ ∧
      ∀ z, f z = (z - c) ^ analyticOrderNatAt f c * g z := by
  have ha : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.analyticAt z
  obtain ⟨w, hw⟩ := hnot
  have hfinite : analyticOrderAt f c ≠ ⊤ := ha.analyticOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (Set.mem_univ w) (Set.mem_univ c)
    (by simp [analyticOrderAt_eq_zero.mpr (.inr hw)])
  let m := analyticOrderNatAt f c
  obtain ⟨g, hg, hfg⟩ := ha.exists_eq_prod_pow_smul {c} (fun _ ↦ m)
    (by simpa [m] using (Nat.cast_analyticOrderNatAt hfinite).le)
  have hfg' (z : ℂ) : f z = (z - c) ^ m * g z := by simpa using hfg z
  have hga : AnalyticAt ℂ g c := hg c (Set.mem_univ c)
  have heq : f = (· - c) ^ m * g := by
    funext z
    simpa only [Pi.mul_apply, Pi.pow_apply] using hfg' z
  have horder : (m : ℕ∞) + analyticOrderAt g c = m := by
    calc
      _ = analyticOrderAt ((· - c) ^ m * g) c := by
        rw [analyticOrderAt_mul (by fun_prop) hga, analyticOrderAt_centeredMonomial]
      _ = analyticOrderAt f c := by rw [← heq]
      _ = (m : ℕ∞) := by simpa [m] using (Nat.cast_analyticOrderNatAt hfinite).symm
  have hg0 : g c ≠ 0 := hga.analyticOrderAt_eq_zero.mp
    (ENat.add_right_injective_of_ne_top (ENat.natCast_ne_top m)
      (horder.trans (add_zero _).symm))
  have hdom : ∀ᶠ z in cobounded ℂ, ‖g z‖ ≤ ‖f z‖ := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually
      (eventually_ge_atTop (‖c‖ + 1))] with z hz
    have hz' : 1 ≤ ‖z - c‖ := by linarith [norm_sub_norm_le z c]
    have hp : 1 ≤ ‖z - c‖ ^ m := one_le_pow₀ hz'
    rw [hfg', norm_mul, norm_pow]
    nlinarith [norm_nonneg (g z)]
  exact ⟨g, differentiableOn_univ.mp hg.differentiableOn, hg0,
    (IsBigO.of_bound' hdom).orderLE h, hfg'⟩

/-- An entire function of order at most `ρ` with finitely many zeros is a polynomial times the
exponential of a polynomial of natural degree at most `⌊ρ⌋₊`. -/
theorem OrderLE.exists_eq_polynomial_eval_mul_cexp_of_finite_zeros {f : ℂ → ℂ} {ρ : ℝ}
    (h : OrderLE f ρ) (hf : Differentiable ℂ f) (hfin : {z | f z = 0}.Finite) :
    ∃ P Q : Polynomial ℂ, Q.natDegree ≤ ⌊ρ⌋₊ ∧ ∀ z, f z = P.eval z * exp (Q.eval z) := by
  have hnot : ∃ z, f z ≠ 0 := by
    by_contra! H
    exact Set.infinite_univ (hfin.subset fun z _ ↦ H z)
  -- Remove the zeros at the centers of `s` one at a time, keeping the order bound.
  have hrem (s : Finset ℂ) : ∃ (P : Polynomial ℂ) (g : ℂ → ℂ), Differentiable ℂ g ∧
      OrderLE g ρ ∧ (∀ c ∈ s, g c ≠ 0) ∧ ∀ z, f z = P.eval z * g z := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, f, hf, h, by simp, by simp⟩
    | insert c s _ ih =>
      obtain ⟨P, g, hg, hgρ, hgs, hfg⟩ := ih
      obtain ⟨k, hk, hkc, hkρ, hgk⟩ := hgρ.exists_eq_sub_pow_mul hg
        (hnot.imp fun z hz h0 ↦ hz (by rw [hfg z, h0, mul_zero])) c
      refine ⟨P * (Polynomial.X - Polynomial.C c) ^ analyticOrderNatAt g c, k, hk, hkρ,
        fun c' hc' ↦ ?_, fun z ↦ by simp [hfg z, hgk z, mul_assoc]⟩
      rcases Finset.mem_insert.mp hc' with rfl | hc'
      · exact hkc
      · exact fun h0 ↦ hgs c' hc' (by rw [hgk c', h0, mul_zero])
  obtain ⟨P, g, hg, hgρ, hgs, hfg⟩ := hrem hfin.toFinset
  obtain ⟨Q, hQ, hgQ⟩ := hgρ.exists_eq_cexp_polynomial_eval_of_forall_ne_zero hg
    fun z hz ↦ hgs z (hfin.mem_toFinset.mpr (by simp [hfg z, hz])) hz
  exact ⟨P, Q, hQ, fun z ↦ by rw [hfg z, hgQ z]⟩

/-- A polynomial times the exponential of a polynomial of natural degree at most one grows at
most exponentially: it is `O(exp (c ‖z‖))` at infinity for some real `c`. -/
theorem exists_isBigO_polynomial_eval_mul_cexp_of_natDegree_le_one {P Q : Polynomial ℂ}
    (hQ : Q.natDegree ≤ 1) :
    ∃ c : ℝ, (fun z ↦ P.eval z * exp (Q.eval z)) =O[cobounded ℂ]
      fun z ↦ Real.exp (c * ‖z‖) := by
  refine ⟨P.natDegree + ‖Q.coeff 1‖, ?_⟩
  -- The polynomial factor is `O(‖z‖ ^ d)`, and `‖z‖ ^ d ≤ exp (d ‖z‖)`.
  have hP : P.eval =O[cobounded ℂ] fun z ↦ Real.exp (P.natDegree * ‖z‖) :=
    P.isBigO_cobounded_pow_natDegree.trans <| IsBigO.of_bound 1 <| .of_forall fun z ↦ by
      rw [norm_pow, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (norm_nonneg z) (by linarith [Real.add_one_le_exp ‖z‖]) _
  -- The exponential factor is `exp (Re (a + b z)) ≤ exp ‖a‖ exp (‖b‖ ‖z‖)`.
  have hQab (z : ℂ) : Q.eval z = Q.coeff 1 * z + Q.coeff 0 := by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hQ]
    simp
  have hE : (fun z ↦ exp (Q.eval z)) =O[cobounded ℂ] fun z ↦ Real.exp (‖Q.coeff 1‖ * ‖z‖) :=
    IsBigO.of_bound (Real.exp ‖Q.coeff 0‖) <| .of_forall fun z ↦ by
      rw [norm_exp, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp,
        hQab]
      refine (re_le_norm _).trans ((norm_add_le _ _).trans ?_)
      rw [norm_mul, add_comm]
  refine (hP.mul hE).congr_right fun z ↦ ?_
  rw [← Real.exp_add, add_mul]

/-- An entire function of order strictly below two which exceeds every exponential
growth bound has infinitely many zeros. -/
theorem OrderLE.infinite_setOf_eq_zero_of_not_isBigO_exp_mul_norm {f : ℂ → ℂ} {ρ : ℝ}
    (ho : OrderLE f ρ) (hρ : ρ < 2) (hf : Differentiable ℂ f)
    (hl : ∀ c : ℝ, ¬ f =O[cobounded ℂ] fun z ↦ Real.exp (c * ‖z‖)) :
    {z | f z = 0}.Infinite := by
  intro hfin
  obtain ⟨P, Q, hQ, he⟩ := ho.exists_eq_polynomial_eval_mul_cexp_of_finite_zeros hf hfin
  have hdeg : Q.natDegree ≤ 1 := by
    have : ⌊ρ⌋₊ < 2 := (Nat.floor_lt' (by decide)).mpr (by simpa using hρ)
    omega
  obtain ⟨c, hc⟩ :=
    exists_isBigO_polynomial_eval_mul_cexp_of_natDegree_le_one (P := P) hdeg
  rw [← funext he] at hc
  exact hl c hc

/-- An entire function of order strictly below two with at least factorial growth
up to a geometric factor along the even integers has infinitely many zeros.
Finitely many zeros would force the exponential factor to be at most linear
in its exponent. -/
theorem OrderLE.infinite_setOf_eq_zero_of_factorial_le {f : ℂ → ℂ} {ρ K : ℝ}
    (ho : OrderLE f ρ) (hρ : ρ < 2) (hf : Differentiable ℂ f)
    (hl : ∀ n : ℕ, 1 ≤ n → (n.factorial : ℝ) ≤ K ^ (n + 1) * ‖f (2 * n + 2)‖) :
    {z | f z = 0}.Infinite := by
  apply ho.infinite_setOf_eq_zero_of_not_isBigO_exp_mul_norm hρ hf
  intro c hc
  have hnorm (n : ℕ) : ‖(2 * n + 2 : ℂ)‖ = 2 * n + 2 := by
    simpa using norm_natCast (α := ℂ) (2 * n + 2)
  have hs : Tendsto (fun n : ℕ ↦ (2 * n + 2 : ℂ)) atTop (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simp_rw [hnorm]
    exact tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  refine not_isBigO_exp_mul_norm_of_factorial_le hs (fun n ↦ (hnorm n).le)
    (abs_nonneg K) (abs_nonneg K) (fun n hn ↦ ?_) c hc
  refine (hl n hn).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [← pow_succ', ← abs_pow]
  exact le_abs_self _

end TauCeti

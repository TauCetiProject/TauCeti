/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Ring.Identities
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.Polynomial.Eval.OneSided
import TauCeti.Analysis.Polynomial.RealRoots.Quadratic
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Topology.Algebra.Polynomial.Order

/-!
# Nonnegative real polynomials in one variable and binary forms are sums of two squares

A real polynomial `p` that is nonnegative on `ℝ` is a sum of two squares `a ^ 2 + b ^ 2` of real
polynomials with `2 * natDegree a ≤ natDegree p` and `2 * natDegree b ≤ natDegree p`
(`Polynomial.exists_eq_sq_add_sq_of_nonneg`). This is Hilbert's positive case of polynomials in
one variable.

The same holds for binary forms: a real form of degree `2 * d` in two variables that is
nonnegative on `ℝ²` is a sum of the squares of two real forms of degree `d`
(`MvPolynomial.IsHomogeneous.exists_eq_sq_add_sq_of_nonneg`). Setting the second variable to `1`
gives a nonnegative polynomial in one variable of degree at most `2 * d`, and Mathlib's
`Polynomial.homogenize` returns its two squares to forms of degree `d`. Together with the case of
one variable, this is Hilbert's positive case of nonnegative forms in two variables.

## Main results

* `Polynomial.exists_eq_sq_add_sq_of_nonneg`: a nonnegative real polynomial is a sum of two squares
  of polynomials of at most half its degree.
* `MvPolynomial.IsHomogeneous.exists_eq_sq_add_sq_of_nonneg`: a nonnegative real binary form of
  degree `2 * d` is a sum of the squares of two real binary forms of degree `d`.

## References

* B. Reznick, *Some concrete aspects of Hilbert's 17th problem*, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §3a.
-/

public section

open Set

namespace Polynomial

/-- **Nonnegative polynomials in one variable are sums of two squares.** A real polynomial `p`
that is nonnegative on `ℝ` is `a ^ 2 + b ^ 2` for real polynomials `a` and `b` of at most half
the degree of `p` (Reznick 2000, §3a). -/
theorem exists_eq_sq_add_sq_of_nonneg {p : ℝ[X]} (hp : ∀ x : ℝ, 0 ≤ p.eval x) :
    ∃ a b : ℝ[X], p = a ^ 2 + b ^ 2 ∧
      2 * a.natDegree ≤ p.natDegree ∧ 2 * b.natDegree ≤ p.natDegree := by
  suffices h : ∃ a b : ℝ[X], p = a ^ 2 + b ^ 2 by
    obtain ⟨a, b, rfl⟩ := h
    rw [natDegree_sq_add_sq]
    exact ⟨a, b, rfl, Nat.mul_le_mul_left 2 (le_max_left _ _),
      Nat.mul_le_mul_left 2 (le_max_right _ _)⟩
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  rcases eq_or_ne p 0 with rfl | hp0
  · exact ⟨0, 0, by simp⟩
  by_cases hroot : ∃ r, p.IsRoot r
  · -- At a real root `r`, `p = (X - C r) ^ 2 * s` with `s` nonnegative.
    obtain ⟨r, hr⟩ := hroot
    obtain ⟨s, rfl⟩ := sq_dvd_of_forall_eval_nonneg_of_isRoot hp hr
    have hs0 : s ≠ 0 := right_ne_zero_of_mul hp0
    have hpos : Dense {x | 0 < ((X - C r) ^ 2).eval x} :=
      (dense_compl_singleton r).mono fun x hx ↦ by
        have hxr : x - r ≠ 0 := sub_ne_zero.2 (mem_compl_singleton_iff.1 hx)
        rw [mem_ofPred_eq, eval_pow, eval_sub, eval_X, eval_C]
        positivity
    have hlt : s.natDegree < n := by
      rw [← hn, natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero r)) hs0, natDegree_pow,
        natDegree_X_sub_C]
      omega
    obtain ⟨a, b, rfl⟩ := ih _ hlt
      (eval_nonneg_of_eval_mul_nonneg (fun x ↦ by simpa only [eval_mul] using hp x) hpos) rfl
    exact ⟨(X - C r) * a, (X - C r) * b, by rw [mul_add, mul_pow, mul_pow]⟩
  push Not at hroot
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · -- A nonnegative constant is the square of its square root.
    have hc : 0 ≤ p.coeff 0 := by
      rw [coeff_zero_eq_eval_zero]
      exact hp 0
    refine ⟨C √(p.coeff 0), 0, ?_⟩
    rw [← C_pow, Real.sq_sqrt hc, zero_pow two_ne_zero, add_zero]
    exact eq_C_of_natDegree_eq_zero (hn.trans h0)
  -- Otherwise `p = ((X - C u) ^ 2 + C v ^ 2) * s` with `v ≠ 0`, and the quadratic factor is
  -- positive everywhere.
  obtain ⟨u, v, hv, s, rfl⟩ := exists_sq_add_C_sq_dvd_of_forall_not_isRoot hroot (hn ▸ hpos)
  have hs0 : s ≠ 0 := right_ne_zero_of_mul hp0
  have hqpos (x : ℝ) : 0 < ((X - C u) ^ 2 + C v ^ 2).eval x := by
    simp only [eval_add, eval_pow, eval_sub, eval_X, eval_C]
    positivity
  have hq0 : (X - C u) ^ 2 + C v ^ 2 ≠ 0 := fun h ↦ (hqpos 0).ne' (by rw [h, eval_zero])
  have hlt : s.natDegree < n := by
    rw [← hn, natDegree_mul hq0 hs0, natDegree_add_eq_left_of_natDegree_lt] <;>
      simp only [natDegree_pow, natDegree_X_sub_C, natDegree_C] <;> omega
  have hsnn := eval_nonneg_of_eval_mul_nonneg (fun x ↦ by simpa only [eval_mul] using hp x)
    (dense_univ.mono fun x _ ↦ mem_ofPred.2 (hqpos x))
  obtain ⟨a, b, rfl⟩ := ih _ hlt hsnn rfl
  exact ⟨_, _, sq_add_sq_mul_sq_add_sq⟩

end Polynomial

namespace MvPolynomial

/-- **Nonnegative binary forms are sums of two squares.** A real form `f` of degree `2 * d` in two
variables that is nonnegative on `ℝ²` is `a ^ 2 + b ^ 2` for real forms `a` and `b` of degree `d`
(Hilbert 1888; Reznick 2000, §3a). -/
theorem IsHomogeneous.exists_eq_sq_add_sq_of_nonneg {f : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hf : f.IsHomogeneous (2 * d)) (hnn : ∀ x, 0 ≤ eval x f) :
    ∃ a b : MvPolynomial (Fin 2) ℝ, a.IsHomogeneous d ∧ b.IsHomogeneous d ∧ f = a ^ 2 + b ^ 2 := by
  set p : Polynomial ℝ := MvPolynomial.aeval ![Polynomial.X, 1] f with hp
  have hfp : p.homogenize (2 * d) = f := Polynomial.homogenize_eq_of_isHomogeneous hf hp.symm
  have hdeg : p.natDegree ≤ 2 * d := by
    simpa using MvPolynomial.aeval_natDegree_le f hf.totalDegree_le ![Polynomial.X, 1] (n := 1)
      (fun i ↦ by fin_cases i <;> simp)
  have hpnn (t : ℝ) : 0 ≤ p.eval t := by
    simpa [← hfp, Polynomial.eval_homogenize hdeg] using hnn ![t, 1]
  obtain ⟨a, b, hab, ha, hb⟩ := Polynomial.exists_eq_sq_add_sq_of_nonneg hpnn
  refine ⟨a.homogenize d, b.homogenize d, Polynomial.isHomogeneous_homogenize _,
    Polynomial.isHomogeneous_homogenize _, ?_⟩
  simp only [← hfp, hab, Polynomial.homogenize_add, sq]
  rw [two_mul, Polynomial.homogenize_mul _ _ (by omega) (by omega),
    Polynomial.homogenize_mul _ _ (by omega) (by omega)]

end MvPolynomial

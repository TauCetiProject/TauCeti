/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Niven
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.FieldTheory.Minpoly.AddInv
import TauCeti.NumberTheory.WeilPolynomial.Cyclotomic
import TauCeti.NumberTheory.WeilPolynomial.RealWeil.Basic

/-!
# Kronecker's theorem for `2 cos(rπ)`

The numbers `2 cos(rπ)` with `r` rational are exactly the algebraic integers `β ∈ ℂ` all of whose
conjugates, the complex roots of `minpoly ℤ β`, are real numbers in `[-2, 2]`.

## Main statements

* `IsIntegral.exists_eq_two_mul_cos_of_forall_aroots`: if `β ∈ ℂ` is integral over `ℤ` and every
  complex root of `minpoly ℤ β` is a real number in `[-2, 2]`, then `β = 2 cos(rπ)` for some
  `r ∈ ℚ`. It rests on the Weil lift `TauCeti.weilLift` of `minpoly ℤ β`, a Weil `1`-polynomial
  and so a product of cyclotomic polynomials.
* `TauCeti.forall_aroots_minpoly_add_inv_of_pow_eq_one`: for a root of unity `ζ ∈ ℂ`, every
  conjugate of `ζ + ζ⁻¹` is a real number in `[-2, 2]`. Each conjugate is `ω + ω⁻¹ = 2 Re ω` for
  a conjugate `ω` of `ζ`, again a root of unity (`TauCeti.exists_mem_aroots_minpoly_eq_add_inv`).
* `Rat.forall_aroots_minpoly_two_mul_cos`: the converse of Kronecker's theorem, every conjugate
  of `2 cos(rπ) = e^{iπr} + e^{-iπr}`, `r ∈ ℚ`, is a real number in `[-2, 2]`.
* `TauCeti.exists_eq_two_mul_cos_iff`: the two directions together.

## References

* V. V. Prasolov, *Polynomials*, Algorithms and Computation in Mathematics 11, Springer, 2004,
  Example, p. 174, and Theorem 4.5.4(b), p. 175.
-/

public section

namespace IsIntegral

open Polynomial TauCeti

/-- **Kronecker's theorem for `2 cos(rπ)`** (Prasolov, Theorem 4.5.4(b), p. 175): an
algebraic integer `β ∈ ℂ` whose conjugates are all real and lie in `[-2, 2]` is `2 cos(rπ)` for
some `r ∈ ℚ`. -/
theorem exists_eq_two_mul_cos_of_forall_aroots {β : ℂ} (hβ : IsIntegral ℤ β)
    (h : ∀ z ∈ (minpoly ℤ β).aroots ℂ, z.im = 0 ∧ |z.re| ≤ 2) :
    ∃ r : ℚ, β = ((2 * Real.cos (r * Real.pi) : ℝ) : ℂ) := by
  have hW : IsWeilPolynomial 1 (weilLift 1 (minpoly ℤ β).natDegree (minpoly ℤ β)) := by
    simpa using isWeilPolynomial_weilLift (q := 1) (minpoly.monic hβ) (by simpa using h)
  -- a root `z` of `z ^ 2 - β z + 1`, so that `z * (β - z) = 1`
  obtain ⟨z, hz⟩ := exists_quadratic_eq_zero (a := (1 : ℂ)) (b := -β) (c := 1) one_ne_zero
    (IsAlgClosed.isSquare _)
  have hzβ : z * (β - z) = 1 := by linear_combination -hz
  -- `z` is a root of the Weil lift, hence of a cyclotomic polynomial `cyclotomic n ℤ`
  have hroot : aeval z (weilLift 1 (minpoly ℤ β).natDegree (minpoly ℤ β)) = 0 := by
    rw [aeval_weilLift le_rfl (y := β - z) (by rw [hzβ, map_one]), add_sub_cancel,
      minpoly.aeval, mul_zero]
  obtain ⟨s, hs, hP⟩ := hW.exists_eq_prod_cyclotomic
  rw [hP, map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map] at hroot
  obtain ⟨n, hn, hzn⟩ := Multiset.mem_map.1 hroot
  have hn0 : n ≠ 0 := (hs n hn).ne'
  have : NeZero n := ⟨hn0⟩
  have hprim : IsPrimitiveRoot z n := by
    rwa [Function.comp_apply, aeval_def, eval₂_eq_eval_map, map_cyclotomic, ← IsRoot.def,
      isRoot_cyclotomic_iff] at hzn
  -- `z = exp(2πik/n)` and `β = z + z⁻¹ = 2 cos(2πk/n)`
  obtain ⟨k, -, -, hk⟩ := (Complex.isPrimitiveRoot_iff z n hn0).1 hprim
  have hβz : β = z + z⁻¹ := by rw [← eq_inv_of_mul_eq_one_right hzβ, add_sub_cancel]
  -- `z = exp(θ i)` with `θ = (2k/n) π`, so `β = z + z⁻¹ = exp(θ i) + exp(-θ i) = 2 cos θ`
  have hexp : Complex.exp ((((2 * k / n : ℚ) : ℝ) * Real.pi : ℝ) * Complex.I) = z := by
    rw [← hk]
    congr 1
    push_cast
    ring
  refine ⟨2 * k / n, ?_⟩
  rw [hβz, ← hexp, ← Complex.exp_neg, ← neg_mul, ← Complex.two_cos, ← Complex.ofReal_cos]
  norm_cast

end IsIntegral

namespace TauCeti

open Polynomial

/-- For a root of unity `ζ ∈ ℂ`, every conjugate of `ζ + ζ⁻¹`, that is every complex root of its
minimal polynomial over `ℤ`, is a real number in `[-2, 2]`. -/
theorem forall_aroots_minpoly_add_inv_of_pow_eq_one {ζ : ℂ} {n : ℕ} (h : ζ ^ n = 1)
    (hn : n ≠ 0) : ∀ z ∈ (minpoly ℤ (ζ + ζ⁻¹)).aroots ℂ, z.im = 0 ∧ |z.re| ≤ 2 := by
  intro z hz
  have hint : IsIntegral ℤ (ζ + ζ⁻¹) := minpoly.ne_zero_iff.1 (mem_aroots.1 hz).1
  rw [← aroots_map ℂ ℚ, ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint] at hz
  -- `z = ω + ω⁻¹` for a conjugate `ω` of `ζ`
  obtain ⟨ω, hω, rfl⟩ := exists_mem_aroots_minpoly_eq_add_inv hz
  -- `ζ` is a Weil number of weight `0`, so its conjugate `ω` has `‖ω‖ = 1` and `ω⁻¹ = conj ω`
  have hω1 : ‖ω‖ = 1 := by
    simpa using (isWeilNumber_of_pow_eq_one one_lt_two hn h).norm_eq_of_mem_aroots hω
  rw [Complex.inv_eq_conj hω1, Complex.add_conj, Complex.ofReal_im, Complex.ofReal_re, abs_mul,
    abs_two]
  exact ⟨rfl, by linarith [hω1 ▸ Complex.abs_re_le_norm ω]⟩

end TauCeti

namespace Rat

open Real

/-- **The conjugates of `2 cos(rπ)`** (Prasolov, Example, p. 174): for `r ∈ ℚ`, every conjugate
of `2 cos(rπ)`, that is every complex root of its minimal polynomial over `ℤ`, is real and lies in
`[-2, 2]`. This is the converse of
`IsIntegral.exists_eq_two_mul_cos_of_forall_aroots`. -/
theorem forall_aroots_minpoly_two_mul_cos (r : ℚ) :
    ∀ z ∈ (minpoly ℤ ((2 * Real.cos (r * Real.pi) : ℝ) : ℂ)).aroots ℂ,
      z.im = 0 ∧ |z.re| ≤ 2 := by
  -- `2 cos(rπ) = ζ + ζ⁻¹` for the root of unity `ζ = e^{iπr}`, with `ζ ^ (2 * r.den) = 1`
  have h : ((2 * Real.cos (r * Real.pi) : ℝ) : ℂ) =
      Complex.exp (r * π * Complex.I) + (Complex.exp (r * π * Complex.I))⁻¹ := by
    rw [← Complex.exp_neg, ← neg_mul]
    push_cast
    exact Complex.two_cos _
  rw [h]
  exact TauCeti.forall_aroots_minpoly_add_inv_of_pow_eq_one
    (Complex.exp_rat_mul_pi_mul_I_pow_two_mul_den r) (Nat.mul_ne_zero two_ne_zero r.den_ne_zero)

end Rat

/-- **The numbers `2 cos(rπ)`** (Prasolov, Example, p. 174, and Theorem 4.5.4(b), p. 175): a
complex number is `2 cos(rπ)` for some `r ∈ ℚ` if and only if it is an algebraic integer all of
whose conjugates are real and lie in `[-2, 2]`. -/
theorem TauCeti.exists_eq_two_mul_cos_iff {β : ℂ} :
    (∃ r : ℚ, β = ((2 * Real.cos (r * Real.pi) : ℝ) : ℂ)) ↔
      IsIntegral ℤ β ∧ ∀ z ∈ (minpoly ℤ β).aroots ℂ, z.im = 0 ∧ |z.re| ≤ 2 := by
  refine ⟨?_, fun h ↦ h.1.exists_eq_two_mul_cos_of_forall_aroots h.2⟩
  rintro ⟨r, rfl⟩
  exact ⟨by simpa using Complex.isIntegral_two_mul_cos_rat_mul_pi r,
    r.forall_aroots_minpoly_two_mul_cos⟩

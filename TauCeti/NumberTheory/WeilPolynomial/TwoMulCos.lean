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
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.NumberTheory.WeilPolynomial.Cyclotomic
import TauCeti.NumberTheory.WeilPolynomial.RealWeil

/-!
# Kronecker's theorem for `2 cos(rπ)`

An algebraic integer `β ∈ ℂ` all of whose conjugates are real numbers in `[-2, 2]` is
`2 cos(rπ)` for a rational number `r`.

## Main statements

* `IsIntegral.exists_eq_two_mul_cos_of_forall_aroots`: if `β ∈ ℂ` is integral over `ℤ` and every
  complex root of `minpoly ℤ β` is a real number in `[-2, 2]`, then `β = 2 cos(rπ)` for some
  `r ∈ ℚ`. It rests on the Weil lift `TauCeti.weilLift` of `minpoly ℤ β`, a Weil `1`-polynomial
  and so a product of cyclotomic polynomials.

## References

* V. V. Prasolov, *Polynomials*, Algorithms and Computation in Mathematics 11, Springer, 2004,
  Theorem 4.5.4(b), p. 175.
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

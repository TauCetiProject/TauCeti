/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Squarefree.Basic

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.FieldTheory.Separable
import TauCeti.Algebra.Squarefree

/-! # Simple roots of squarefree polynomials

A squarefree polynomial has nonzero derivative at every root in its coefficient ring.
This supplies the pointwise simple-root premise of `TauCeti.Sturm.IsAlternating.sum_sign`,
which requires `p.derivative.eval r ≠ 0` at each root `r` in the interval.
A squarefree polynomial of positive degree is also not of the form `C c * h ^ ℓ` with `ℓ > 1`,
the nondegeneracy hypothesis of Stepanov's bound for `y ^ d = f(x)`.

The file also records that a nonempty product `∏_{a ∈ T} (X - a)` of distinct monic linear factors
over an integral domain is not a constant times an `n`-th power for `n ≥ 2`
(`Polynomial.not_exists_C_mul_pow_prod_X_sub_C`), and that `-(X ^ 2 + 1)` is squarefree over a
field of characteristic other than two, the polynomial of the conic `x ^ 2 + y ^ 2 + 1 = 0` in the
form `y ^ 2 = f(x)`.
-/

public section

open Polynomial

namespace Squarefree

/-- A squarefree polynomial has nonzero derivative at every root in its coefficient ring. -/
theorem eval_derivative_ne_zero {R : Type*} [CommRing R] [Nontrivial R]
    {p : R[X]} (hp : Squarefree p) {x : R} (hx : p.eval x = 0) :
    p.derivative.eval x ≠ 0 := by
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hx
  intro h
  have hq : q.eval x = 0 := by
    simpa using h
  obtain ⟨s, hs⟩ := dvd_iff_isRoot.mpr hq
  exact not_isUnit_X_sub_C x (hp (X - C x) ⟨s, by rw [hs, mul_assoc]⟩)

/-- A squarefree polynomial of positive degree is not a constant multiple `C c * h ^ ℓ` of a proper
power, `ℓ > 1`: such an `h` would divide it twice, so it would be a unit. -/
theorem ne_C_mul_pow {R : Type*} [CommSemiring R] [NoZeroDivisors R] {f : R[X]}
    (hf : Squarefree f) (hdeg : 0 < f.natDegree) (c : R) (h : R[X]) {ℓ : ℕ} (hℓ : 1 < ℓ) :
    f ≠ C c * h ^ ℓ := by
  rintro rfl
  have hh : IsUnit h := hf h (dvd_mul_of_dvd_right ((sq h).symm ▸ pow_dvd_pow h hℓ) _)
  have := (natDegree_C_mul_le c (h ^ ℓ)).trans
    (natDegree_pow_le.trans (by rw [natDegree_eq_zero_of_isUnit hh, mul_zero]))
  omega

end Squarefree

namespace Polynomial

/-- A nonempty product of distinct monic linear factors `∏_{a ∈ T} (X - a)` over an integral domain
is not a constant times an `n`-th power for any `n ≥ 2`. -/
theorem not_exists_C_mul_pow_prod_X_sub_C {R : Type*} [CommRing R] [IsDomain R] {T : Finset R}
    (hT : T.Nonempty) {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ c : R, ∃ h : R[X], ∏ a ∈ T, (X - C a) = C c * h ^ n := by
  classical
  rintro ⟨c, h, hEq⟩
  have hne : (∏ a ∈ T, (X - C a) : R[X]) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ X_sub_C_ne_zero a
  have hc : c ≠ 0 := by
    rintro rfl
    exact hne (by simpa only [map_zero, zero_mul] using hEq)
  have hroots : T.val = n • h.roots := by
    rw [← roots_prod_X_sub_C T, hEq, roots_C_mul _ hc, roots_pow]
  obtain ⟨a, ha⟩ := hT
  have hcount := congrArg (Multiset.count a) hroots
  rw [Multiset.count_eq_one_of_mem T.nodup ha, Multiset.count_nsmul] at hcount
  have hle : n ≤ 1 := Nat.le_of_dvd Nat.one_pos ⟨h.roots.count a, hcount⟩
  omega

end Polynomial

namespace TauCeti.Polynomial

/-- `-(X ^ 2 + 1)` is squarefree over a field in which `2 ≠ 0`: `X ^ 2 + 1 = X ^ 2 - C (-1)` is
separable there. -/
theorem squarefree_neg_X_sq_add_one {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    Squarefree (-(X ^ 2 + 1) : k[X]) := by
  have h : (X ^ 2 + 1 : k[X]) = X ^ 2 - C (-1) := by rw [C_neg, C_1, sub_neg_eq_add]
  rw [h]
  exact (separable_X_pow_sub_C (-1) (by exact_mod_cast h2)
    (neg_ne_zero.mpr one_ne_zero)).squarefree.neg

end TauCeti.Polynomial

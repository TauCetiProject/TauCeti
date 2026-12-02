/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.Stepanov.TraceAuxiliary
public import Mathlib.Algebra.Polynomial.HasseDeriv
import TauCeti.Algebra.Polynomial.Expand

/-!
# Low-degree interpolation conditions for trace-zero values

For positive derivative order `ℓ`, only the Frobenius powers up to `ℓ` contribute to
the Hasse derivatives of a trace polynomial. At a zero of that polynomial, the term of
order zero can be dropped when differentiating its powers. The resulting operator on the
auxiliary coefficients is linear and has degree cost at most `ℓ deg f`.
-/

public section

open Finset
open scoped Polynomial

namespace Polynomial

/-- A positive Hasse derivative of the relative trace polynomial has degree at most the
order of differentiation times the original degree, independently of the extension degree. -/
theorem natDegree_hasseDeriv_frobeniusTracePoly_le {R : Type*} [CommRing R] [IsDomain R]
    (p : ℕ) [ExpChar R p] (a n : ℕ) (f : R[X]) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (hasseDeriv ℓ (frobeniusTracePoly (p ^ a) n f)).natDegree ≤ ℓ * f.natDegree := by
  rw [frobeniusTracePoly_eq_sum, map_sum]
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [← pow_mul]
  by_cases h : p ^ (a * i) ∣ ℓ
  · exact (natDegree_hasseDeriv_le ..).trans ((Nat.sub_le _ _).trans
      ((natDegree_pow_le).trans (Nat.mul_le_mul_right _ (Nat.le_of_dvd hℓ h))))
  · rw [hasseDeriv_pow_expChar_pow_eq_zero h, natDegree_zero]
    exact Nat.zero_le _

variable {R : Type*} [CommSemiring R]

/-- The Hasse derivative of `S^i B` on the zero set of `S`, written as a polynomial linear
in `B` and using only positive-order derivatives of every factor of `S`. -/
noncomputable def rootHasseDeriv (S : R[X]) : ℕ → ℕ → R[X] →ₗ[R] R[X]
  | 0, ℓ => hasseDeriv ℓ
  | i + 1, ℓ =>
    ∑ u ∈ (antidiagonal ℓ).filter (fun u ↦ 0 < u.1),
      LinearMap.mulLeft R (hasseDeriv u.1 S) ∘ₗ rootHasseDeriv S i u.2

/-- On the roots of `S`, the reduced operator gives the actual Hasse derivative. -/
theorem eval_rootHasseDeriv {S : R[X]} {x : R} (hx : S.eval x = 0) (i ℓ : ℕ) (B : R[X]) :
    (rootHasseDeriv S i ℓ B).eval x = (hasseDeriv ℓ (S ^ i * B)).eval x := by
  induction i generalizing ℓ with
  | zero => simp [rootHasseDeriv]
  | succ i ih =>
    rw [pow_succ', mul_assoc, hasseDeriv_mul, eval_finsetSum]
    simp only [rootHasseDeriv, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, eval_finsetSum, eval_mul, ih]
    apply sum_subset (filter_subset _ _)
    intro u hu hzero
    have h : u.1 = 0 := by simpa [hu] using hzero
    simp [h, hx]

/-- The degree of the reduced operator is controlled by the positive-order derivatives of
`S`. In particular, relative trace polynomials have a bound independent of the extension. -/
theorem natDegree_rootHasseDeriv_le (S : R[X]) {m : ℕ}
    (hS : ∀ j, 0 < j → (hasseDeriv j S).natDegree ≤ j * m) (i ℓ : ℕ) (B : R[X]) :
    (rootHasseDeriv S i ℓ B).natDegree ≤ ℓ * m + B.natDegree := by
  induction i generalizing ℓ with
  | zero =>
    exact (natDegree_hasseDeriv_le B ℓ).trans ((Nat.sub_le _ _).trans (Nat.le_add_left _ _))
  | succ i ih =>
    simp only [rootHasseDeriv, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    apply natDegree_sum_le_of_forall_le
    intro u hu
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hu
    have he := mem_antidiagonal.mp h₁
    calc
      _ ≤ u.1 * m + (u.2 * m + B.natDegree) :=
        natDegree_mul_le.trans (Nat.add_le_add (hS u.1 h₂) (ih u.2))
      _ = ℓ * m + B.natDegree := by rw [← add_assoc, ← Nat.add_mul, he]

end Polynomial

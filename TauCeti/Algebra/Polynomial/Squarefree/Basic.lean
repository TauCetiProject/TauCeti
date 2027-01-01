/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.FieldTheory.Separable

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.FieldTheory.KummerPolynomial
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.Squarefree

/-! # Simple roots of squarefree polynomials

A squarefree polynomial has nonzero derivative at every root in its coefficient ring.
This supplies the pointwise simple-root premise of `TauCeti.Sturm.IsAlternating.sum_sign`,
which requires `p.derivative.eval r ≠ 0` at each root `r` in the interval.
A squarefree polynomial of positive degree is also not of the form `C c * h ^ ℓ` with `ℓ > 1`,
the nondegeneracy hypothesis of Stepanov's bound for `y ^ d = f(x)`. Over a field, two squarefree
polynomials have a square product exactly when one is a square constant times the other
(`Squarefree.isSquare_mul_iff_exists_eq_C_sq_mul`); this is the uniqueness, up to a nonzero square
constant, of the squarefree `f` with `y² = f` in a given quadratic extension of `k(x)`.

The file also records that `-(X ^ 2 + 1)` is squarefree over a field of characteristic other than
two, the polynomial of the conic `x ^ 2 + y ^ 2 + 1 = 0` in the form `y ^ 2 = f(x)`.

If the characteristic is zero or exceeds the degree of a polynomial, it is separable
whenever it is irreducible or squarefree. The irreducible case is adapted from B. Braams,
`lean-POLY` (<https://github.com/bjbraams/lean-POLY>), `POLY/Squarefree/Decomposition.lean`,
`POLY.Polynomial.separable_of_irreducible_of_dvd`.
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

/-- **Squarefree polynomials in one square class.** Over a field, two squarefree polynomials have a
square product exactly when one is a nonzero square constant times the other: if `f g = s²`, then
`f ∣ g` and `f ∣ s`, so `g = f w²`, and `w` is a unit because `g` is squarefree. -/
theorem isSquare_mul_iff_exists_eq_C_sq_mul {K : Type*} [Field K] {f g : K[X]}
    (hf : Squarefree f) (hg : Squarefree g) :
    IsSquare (f * g) ↔ ∃ u : Kˣ, g = C ((u : K) ^ 2) * f := by
  refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ ↦ ⟨C (u : K) * f, by rw [hu, C_pow]; ring⟩⟩
  obtain ⟨h', rfl⟩ := hf.dvd_of_isSquare_mul h
  obtain ⟨s, hs⟩ := h
  obtain ⟨w, rfl⟩ : f ∣ s := (hf.dvd_pow_iff_dvd two_ne_zero).mp ⟨f * h', by rw [sq, ← hs]⟩
  obtain rfl : h' = w * w :=
    mul_left_cancel₀ (mul_ne_zero hf.ne_zero hf.ne_zero) (by linear_combination hs)
  obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp (hg w ⟨f, by ring⟩)
  exact ⟨hc.unit, by rw [IsUnit.unit_spec, C_pow]; ring⟩

end Squarefree

section

variable {F : Type*} [Field F] {p : F[X]}

/-- An irreducible polynomial is separable in characteristic zero or above its degree. -/
theorem Irreducible.separable_of_natDegree_lt_ringChar (hp : Irreducible p)
    (hchar : ringChar F = 0 ∨ p.natDegree < ringChar F) : p.Separable :=
  hp.separable_of_natCast_natDegree_ne_zero <| TauCeti.natCast_ne_zero_of_le_of_ringChar hchar
    hp.natDegree_pos.ne' le_rfl

/-- A squarefree polynomial is separable in characteristic zero or above its degree. -/
theorem Squarefree.separable_of_natDegree_lt_ringChar (hp : Squarefree p)
    (hchar : ringChar F = 0 ∨ p.natDegree < ringChar F) : p.Separable := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hp.ne_zero rfl).elim
  | unit u hu => exact separable_one.of_dvd hu.dvd
  | mul r q _ hq ih =>
    have bound {s : F[X]} (hs : s ∣ q * r) :=
      hchar.imp_right (lt_of_le_of_lt (natDegree_le_of_dvd hs hp.ne_zero))
    obtain ⟨hqr, _, hr⟩ := squarefree_mul_iff.mp hp
    exact (hq.separable_of_natDegree_lt_ringChar (bound (dvd_mul_right q r))).mul
      (ih hr (bound (dvd_mul_left r q))) hqr.isCoprime

end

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

namespace Polynomial

/-- If `a` is nonzero and not a `p`-th power for a prime `p`, then `1 - a X ^ p` is squarefree. -/
theorem squarefree_one_sub_C_mul_X_pow_of_prime {k : Type*} [Field k] {p : ℕ}
    (hp : p.Prime) {a : k} (ha : ∀ b : k, b ^ p ≠ a) :
    Squarefree (1 - C a * X ^ p : k[X]) := by
  have ha0 : a ≠ 0 := fun h0 ↦ ha 0 (by rw [h0, zero_pow hp.ne_zero])
  -- `1 - a X ^ p` is associated to `X ^ p - a⁻¹`, which is irreducible.
  have hirr : Irreducible (X ^ p - C a⁻¹ : k[X]) := by
    refine irreducible_X_pow_sub_C_of_prime hp fun b hb ↦ ha b⁻¹ ?_
    rw [inv_pow, hb, inv_inv]
  have hu : IsUnit (C (-a)) := isUnit_C.mpr (IsUnit.mk0 _ (neg_ne_zero.mpr ha0))
  have he : (1 - C a * X ^ p : k[X]) = C (-a) * (X ^ p - C a⁻¹) := by
    rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ ha0, C_neg, C_neg, C_1]
    ring
  rw [he]
  exact ((irreducible_isUnit_mul hu).mpr hirr).squarefree

end Polynomial

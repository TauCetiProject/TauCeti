/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Algebra.Polynomial.Semiconj

/-!
# The Sylvester equation and reordering two linear factors

For elements `x` and `y` of an algebra `A` over a commutative ring `R`, the *Sylvester operator*
is the `R`-linear map `a ↦ y * a - a * x`, that is `LinearMap.mulLeft R y - LinearMap.mulRight R x`.
Its classical invertibility criterion is spectral separation: if a polynomial `p` kills `x` and
`p(y)` is a unit, the operator is bijective. For square matrices one takes `p` to be the
characteristic polynomial of `x`; then `p(y)` is a unit exactly when the characteristic
polynomials of `x` and `y` are coprime. The proof works in `Module.End R A`, where left
multiplication by `y` and right multiplication by `x` commute. Since `p(L) - p(R')` is divisible
by `L - R'` for commuting `L` and `R'`, the operator times a cofactor is left multiplication by
`p(y)`, which gives surjectivity. If `y * a = a * x` then `p(y) * a = a * p(x) = 0`, which gives
injectivity.

The Sylvester equation governs the reordering of two monic linear factors in the polynomial ring
`A[X]` over a noncommutative ring `A`. If `y * Λ - Λ * x = 1` with `Λ` a unit, then
`(X - x) (X - y) = (X - s) (X - t)` for `s = x + Λ⁻¹ = Λ⁻¹ y Λ` and `t = y - Λ⁻¹ = Λ x Λ⁻¹`.
So `s` is conjugate to `y` and `t` to `x`: the two factors exchange their spectra. Two
factorizations `(X - s) (X - t) = (X - s') (X - t')` agree once `a ↦ s * a - a * t'` is injective,
and conversely, under the same kind of injectivity, any reordering forces `Λ` to be a unit with
inverse `s - x`. Exchanging the factors once more, with `-Λ` in place of `Λ`, returns `x` and `y`.

## Main results

* `LinearMap.aeval_mulLeft`, `LinearMap.aeval_mulRight`: polynomial evaluation commutes with left
  and right multiplication.
* `LinearMap.mulLeft_sub_mulRight_injective`,
  `LinearMap.mulLeft_sub_mulRight_surjective`, `LinearMap.isUnit_mulLeft_sub_mulRight`: if
  `p(x) = 0` and `p(y)` is left regular, respectively a unit, the Sylvester operator is injective,
  respectively surjective and invertible.
* `TauCeti.existsUnique_mul_sub_mul_eq`: under the same hypotheses `y * a - a * x = z` has a
  unique solution for every `z`.
* `Polynomial.X_sub_C_mul_X_sub_C_eq_iff`: two products of monic linear factors agree if and only
  if their sums and products of constant terms agree.
* `Polynomial.X_sub_C_mul_X_sub_C_eq_add_inv`: the reordering identity, with
  `Units.inv_mul_mul_eq_add_inv` and `Units.mul_mul_inv_eq_sub_inv` identifying the new factors as
  conjugates, and `Units.mul_neg_sub_neg_mul_eq_one` for the reverse reordering.
* `Polynomial.eq_and_eq_of_X_sub_C_mul_X_sub_C_eq`: uniqueness of the reordered factors.
* `Polynomial.mul_sub_eq_one_and_sub_mul_eq_one_of_X_sub_C_mul_X_sub_C_eq`: a reordering
  determines the inverse of `Λ`.

## References

* J. J. Sylvester, *Sur l'équation en matrices `px = xq`*, C. R. Acad. Sci. Paris **99** (1884).
* R. Bhatia, P. Rosenthal, *How and why to solve the operator equation `AX - XB = Y`*,
  Bull. London Math. Soc. **29** (1997), 1–21.
* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*, Ann. of
  Math. **160** (2004), Lemmas 3.2–3.4, for the reordering of linear factors of matrix
  polynomials.
-/

public section

open Polynomial

namespace LinearMap

section Semiring

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Evaluating a polynomial at left multiplication by `y` is left multiplication by its value
at `y`. -/
theorem aeval_mulLeft (y : A) (p : R[X]) : aeval (mulLeft R y) p = mulLeft R (aeval y p) :=
  aeval_algHom_apply (Algebra.lmul R A) y p

/-- Evaluating a polynomial at right multiplication by `x` is right multiplication by its value
at `x`. -/
theorem aeval_mulRight (x : A) (p : R[X]) : aeval (mulRight R x) p = mulRight R (aeval x p) := by
  ext a
  simp [aeval_eq_sum_range, pow_mulRight, Finset.mul_sum]

end Semiring

section Ring

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {x y : A} {p : R[X]}

/-- If `p(x) = 0` and `p(y)` is left regular, then `a ↦ y * a - a * x` is injective. -/
theorem mulLeft_sub_mulRight_injective (hx : aeval x p = 0) (hy : IsLeftRegular (aeval y p)) :
    Function.Injective (mulLeft R y - mulRight R x) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦ hy ?_
  rw [LinearMap.sub_apply, mulLeft_apply, mulRight_apply, sub_eq_zero] at ha
  have hsc : SemiconjBy a x y := ha.symm
  have := (hsc.smeval_right p).eq
  simp only [← aeval_eq_smeval, hx, mul_zero] at this
  simpa using this.symm

/-- If `p(x) = 0` and `p(y)` is a unit, then `a ↦ y * a - a * x` is surjective. -/
theorem mulLeft_sub_mulRight_surjective (hx : aeval x p = 0) (hy : IsUnit (aeval y p)) :
    Function.Surjective (mulLeft R y - mulRight R x) := by
  -- `p(L) - p(R')` is divisible by `L - R'`, and `p(R') = 0`.
  have h0 : aeval (mulRight R x) p = 0 := by rw [aeval_mulRight, hx, mulRight_zero_eq_zero]
  have hdvd : mulLeft R y - mulRight R x ∣ mulLeft R (aeval y p) := by
    rw [← aeval_mulLeft, ← sub_zero (aeval (mulLeft R y) p), ← h0, aeval_eq_sum_range,
      aeval_eq_sum_range, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ ↦ ?_
    obtain ⟨c, hc⟩ := (commute_mulLeft_right (R := R) y x).sub_dvd_pow_sub_pow i
    exact ⟨p.coeff i • c, by rw [← smul_sub, hc, mul_smul_comm]⟩
  obtain ⟨G, hG⟩ := hdvd
  intro z
  refine ⟨G (↑hy.unit⁻¹ * z), ?_⟩
  rw [← mul_apply_eq_comp, ← hG, mulLeft_apply, ← mul_assoc, IsUnit.mul_val_inv, one_mul]

/-- **Sylvester's theorem.** If `p(x) = 0` and `p(y)` is a unit, then the Sylvester operator
`a ↦ y * a - a * x` is invertible. -/
theorem isUnit_mulLeft_sub_mulRight (hx : aeval x p = 0) (hy : IsUnit (aeval y p)) :
    IsUnit (mulLeft R y - mulRight R x) :=
  (Module.End.isUnit_iff _).2
    ⟨mulLeft_sub_mulRight_injective hx hy.isRegular.left, mulLeft_sub_mulRight_surjective hx hy⟩

end Ring

end LinearMap

namespace TauCeti

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {x y : A} {p : R[X]}

/-- If `p(x) = 0` and `p(y)` is a unit, then the Sylvester equation `y * a - a * x = z` has a
unique solution `a` for every `z`. -/
theorem existsUnique_mul_sub_mul_eq (hx : aeval x p = 0) (hy : IsUnit (aeval y p)) (z : A) :
    ∃! a, y * a - a * x = z := by
  obtain ⟨a, ha⟩ := LinearMap.mulLeft_sub_mulRight_surjective hx hy z
  rw [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at ha
  refine ⟨a, ha, fun b hb ↦ LinearMap.mulLeft_sub_mulRight_injective hx hy.isRegular.left ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, ha, hb]

end TauCeti

namespace Units

variable {A : Type*} [Ring A]

/-- If `y * Λ - Λ * x = 1` for a unit `Λ`, then `Λ⁻¹ * y * Λ = x + Λ⁻¹`: the left factor
`X - (x + Λ⁻¹)` of the reordering in
`Polynomial.X_sub_C_mul_X_sub_C_eq_add_inv` is conjugate to `X - y`. -/
theorem inv_mul_mul_eq_add_inv (Λ : Aˣ) {x y : A} (h : y * Λ - Λ * x = 1) :
    ↑Λ⁻¹ * y * Λ = x + ↑Λ⁻¹ := by
  rw [mul_assoc, sub_eq_iff_eq_add.1 h, mul_add, mul_one, inv_mul_cancel_left, add_comm]

/-- If `y * Λ - Λ * x = 1` for a unit `Λ`, then `Λ * x * Λ⁻¹ = y - Λ⁻¹`: the right factor
`X - (y - Λ⁻¹)` of the reordering in
`Polynomial.X_sub_C_mul_X_sub_C_eq_add_inv` is conjugate to `X - x`. -/
theorem mul_mul_inv_eq_sub_inv (Λ : Aˣ) {x y : A} (h : y * Λ - Λ * x = 1) :
    ↑Λ * x * ↑Λ⁻¹ = y - ↑Λ⁻¹ := by
  have h' : ↑Λ * x = y * Λ - 1 := by rw [← h, sub_sub_cancel]
  rw [h', sub_mul, mul_inv_cancel_right, one_mul]

/-- Reordering twice returns the original factors: `-Λ` solves the Sylvester equation of the
reordered pair `(x + Λ⁻¹, y - Λ⁻¹)` with the roles of the factors exchanged. -/
theorem mul_neg_sub_neg_mul_eq_one (Λ : Aˣ) {x y : A} (h : y * Λ - Λ * x = 1) :
    (y - ↑Λ⁻¹) * ↑(-Λ) - ↑(-Λ) * (x + ↑Λ⁻¹) = 1 := by
  have h' : y * Λ = 1 + Λ * x := sub_eq_iff_eq_add.1 h
  simp only [Units.val_neg, mul_neg, neg_mul, sub_mul, mul_add, Units.inv_mul, Units.mul_inv, h']
  abel

end Units

namespace Polynomial

variable {A : Type*} [Ring A]

/-- The expansion of a product of two monic linear factors over a noncommutative ring. -/
theorem X_sub_C_mul_X_sub_C (a b : A) :
    (X - C a) * (X - C b) = X ^ 2 - C (a + b) * X + C (a * b) := by
  rw [sub_mul, mul_sub, mul_sub, X_mul_C, ← C_mul, C_add, add_mul, pow_two]
  abel

/-- Two products of monic linear factors over a noncommutative ring agree if and only if the sums
and the products of their constant terms agree. -/
theorem X_sub_C_mul_X_sub_C_eq_iff {a b c d : A} :
    (X - C a) * (X - C b) = (X - C c) * (X - C d) ↔ a + b = c + d ∧ a * b = c * d := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ by rw [X_sub_C_mul_X_sub_C, X_sub_C_mul_X_sub_C, h₁, h₂]⟩
  rw [X_sub_C_mul_X_sub_C, X_sub_C_mul_X_sub_C] at h
  have h₁ := congrArg (fun q ↦ q.coeff 1) h
  have h₀ := congrArg (fun q ↦ q.coeff 0) h
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C] at h₁ h₀
  simp only [one_ne_zero, OfNat.one_ne_ofNat, zero_ne_one, OfNat.zero_ne_ofNat, ite_false,
    ite_true, zero_sub, sub_zero, add_zero, zero_add, neg_inj] at h₁ h₀
  exact ⟨h₁, h₀⟩

/-- **Reordering two linear factors.** If `y * Λ - Λ * x = 1` for a unit `Λ`, then
`(X - x) (X - y) = (X - (x + Λ⁻¹)) (X - (y - Λ⁻¹))`. -/
theorem X_sub_C_mul_X_sub_C_eq_add_inv {x y : A} {Λ : Aˣ} (h : y * Λ - Λ * x = 1) :
    (X - C x) * (X - C y) = (X - C (x + ↑Λ⁻¹)) * (X - C (y - ↑Λ⁻¹)) := by
  refine X_sub_C_mul_X_sub_C_eq_iff.2 ⟨by abel, ?_⟩
  have h' : ↑Λ⁻¹ * y - x * ↑Λ⁻¹ = ↑Λ⁻¹ * ↑Λ⁻¹ := by
    calc ↑Λ⁻¹ * y - x * ↑Λ⁻¹ = ↑Λ⁻¹ * (y * Λ - Λ * x) * ↑Λ⁻¹ := by
          simp only [mul_sub, sub_mul, mul_assoc, Units.mul_inv, mul_one,
            Units.inv_mul_cancel_left]
      _ = ↑Λ⁻¹ * ↑Λ⁻¹ := by rw [h, mul_one]
  rw [add_mul, mul_sub, mul_sub, ← h']
  abel

/-- **Uniqueness of reordered factors.** If `(X - s) (X - t) = (X - s') (X - t')` and the
Sylvester operator `a ↦ s * a - a * t'` is injective, then `s = s'` and `t = t'`. -/
theorem eq_and_eq_of_X_sub_C_mul_X_sub_C_eq {s t s' t' : A}
    (h : (X - C s) * (X - C t) = (X - C s') * (X - C t'))
    (hinj : Function.Injective fun a ↦ s * a - a * t') : s = s' ∧ t = t' := by
  obtain ⟨h₁, h₂⟩ := X_sub_C_mul_X_sub_C_eq_iff.1 h
  have hst' : s * t' = s * s + s * t - s * s' := by
    rw [← mul_add, ← mul_sub, h₁, add_sub_cancel_left]
  have hΔ : s * (s - s') - (s - s') * t' = s * 0 - 0 * t' := by
    rw [mul_sub, sub_mul, hst', h₂, mul_zero, zero_mul, sub_zero]
    abel
  have hs : s = s' := sub_eq_zero.1 (hinj hΔ)
  exact ⟨hs, by subst hs; exact (add_left_cancel h₁)⟩

/-- **A reordering inverts the Sylvester solution.** Let `y * Λ - Λ * x = 1` and
`(X - x) (X - y) = (X - s) (X - t)`. If the Sylvester operators `a ↦ y * a - a * t` and
`a ↦ s * a - a * x` are injective, then `Λ` is invertible with inverse `s - x`. -/
theorem mul_sub_eq_one_and_sub_mul_eq_one_of_X_sub_C_mul_X_sub_C_eq
    {x y s t Λ : A} (hΛ : y * Λ - Λ * x = 1)
    (h : (X - C x) * (X - C y) = (X - C s) * (X - C t))
    (hyt : Function.Injective fun a ↦ y * a - a * t)
    (hsx : Function.Injective fun a ↦ s * a - a * x) :
    Λ * (s - x) = 1 ∧ (s - x) * Λ = 1 := by
  obtain ⟨h₁, h₂⟩ := X_sub_C_mul_X_sub_C_eq_iff.1 h
  have ht : t = y - (s - x) := by rw [eq_sub_iff_add_eq, ← add_sub_assoc, add_comm, ← h₁]; abel
  -- `Δ = s - x` intertwines: `Δ * t = x * Δ` and `s * Δ = Δ * y`.
  have hΔt : (s - x) * t = x * (s - x) := by
    rw [sub_mul, ← h₂, ht]
    simp only [mul_sub]
    abel
  have hsΔ : s * (s - x) = (s - x) * y := by
    rw [sub_mul s x y, h₂, ht]
    simp only [mul_sub]
    abel
  refine ⟨hyt ?_, hsx ?_⟩
  · simp only [mul_one, one_mul]
    rw [mul_assoc Λ, hΔt, ← mul_assoc, ← mul_assoc, ← sub_mul, hΛ, one_mul, ht, sub_sub_cancel]
  · simp only [mul_one, one_mul]
    rw [← mul_assoc, hsΔ, mul_assoc, mul_assoc, ← mul_sub, hΛ, mul_one]

end Polynomial

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Localization.Algebra
import TauCeti.RingTheory.Localization.FractionRing

/-!
# Elementary facts about the rational function field

This file records, for an integral domain `K`, that `X - a` and the radicands
`c X ^ a (X - 1) ^ b` with `c ≠ 0` are nonzero elements of `K(X)`, independently of the place
theory of `K(X)`, and that a linear polynomial `c X + d` in `K(X)` vanishes exactly when both
coefficients do, and that `c X + d X⁻¹` is constant only when it is `0`. It also packages a
nonzero polynomial over `K` as a unit of `K(X)`, and shows that `K(X)` is the fraction field of
`R[X]` when `K` is the fraction field of `R`.

## Main results

* `TauCeti.RatFunc.algebraMap_comp_eq_aeval`: polynomial composition in `K(X)` is evaluation.
* `TauCeti.RatFunc.natDegree_eq_zero_of_algebraMap_eq_C`: a polynomial whose image in `K(X)`
  is constant has natural degree zero.
* `TauCeti.RatFunc.eq_zero_and_eq_zero_of_C_eq_mul_C`: a nonconstant rational function and
  `1` are linearly independent over the constant field.
* `TauCeti.RatFunc.X_sub_C_ne_zero`: `X - a` is nonzero in `K(X)`.
* `TauCeti.RatFunc.algebraMap_X_ne_zero`: the image of `X` in a nontrivial `K(X)`-algebra is
  nonzero.
* `TauCeti.RatFunc.X_pow_sub_X_ne_zero`: `X ^ n - X` is nonzero in `K(X)` for `1 < n`.
* `TauCeti.RatFunc.X_add_natCast_ne_zero`, `TauCeti.RatFunc.X_add_one_ne_zero` and
  `TauCeti.RatFunc.X_sub_one_ne_zero`: `X + n`, `X + 1` and `X - 1` are nonzero in `K(X)`.
* `TauCeti.RatFunc.algebraMap_mul_X_zpow_mul_X_sub_one_zpow_ne_zero`: `c X ^ a (X - 1) ^ b` is
  nonzero in `K(X)` for `c ≠ 0`.
* `TauCeti.RatFunc.polyUnit`: a nonzero polynomial as a unit of `K(X)`.
* `TauCeti.RatFunc.C_mul_X_add_C_ne_zero` and `TauCeti.RatFunc.C_mul_X_add_C_eq_zero_iff`:
  `c X + d` is nonzero in `K(X)` when `c` or `d` is, and it vanishes exactly when `c = d = 0`.
* `TauCeti.RatFunc.C_mul_X_add_C_mul_X_inv_eq_C_iff`: `c X + d X⁻¹` is a constant `e` only when
  `c = d = e = 0`.
* `TauCeti.RatFunc.natCast_mul_X_sub_intCast_ne_zero`: `a X - b` is nonzero in `K(X)` for a natural
  number `a ≠ 0` and an integer `b`, in characteristic zero.
* `TauCeti.RatFunc.X_sub_C_eq_C_neg_mul_one_sub_X_div_C` and
  `TauCeti.RatFunc.one_sub_X_div_C_ne_zero`: `X - u = -u (1 - X/u)` for a unit `u` of `K`, and
  `1 - X/u` is nonzero for every `u : K`.
* `TauCeti.RatFunc.isUnit_X_zpow_sub_X_zpow_neg`: `X ^ j - X ^ (-j)` is a unit of `K(X)` for
  `j > 0`.
* `TauCeti.isFractionRing_polynomial_ratFunc`: if `K` is a fraction field of `R`, then `K(X)` is a
  fraction field of `R[X]`.
-/

public section

namespace TauCeti.RatFunc

open _root_.RatFunc

/-- A rational function that is not constant is linearly independent of `1` over the constants. -/
theorem eq_zero_and_eq_zero_of_C_eq_mul_C {F : Type*} [Field F] {g : RatFunc F}
    (hg : ¬∃ c, g = C c) {a b : F}
    (h : C a = g * C b) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    exact hg ⟨a / b, by rw [map_div₀, h, mul_div_cancel_right₀ _ ((_root_.map_ne_zero C).mpr hb)]⟩
  simpa [hb] using h

variable {K : Type*} [CommRing K] [IsDomain K]

/-- The image of `X` in a nontrivial `K(X)`-algebra is nonzero. -/
theorem algebraMap_X_ne_zero {A : Type*} [CommSemiring A] [Nontrivial A]
    [Algebra (RatFunc K) A] : algebraMap (RatFunc K) A X ≠ 0 := by
  apply (_root_.map_ne_zero _).mpr
  simpa only [algebraMap_X] using algebraMap_ne_zero (Polynomial.X_ne_zero (R := K))

section

open Polynomial hiding C X

/-- The image of `g ∘ f` in `K(X)` is the value of `g` at the image of `f`. -/
theorem algebraMap_comp_eq_aeval (g f : K[X]) :
    algebraMap K[X] (RatFunc K) (g.comp f) = aeval (algebraMap K[X] (RatFunc K) f) g := by
  rw [aeval_algebraMap_apply, comp_eq_aeval]

/-- A polynomial that is constant as a rational function has degree `0`. -/
theorem natDegree_eq_zero_of_algebraMap_eq_C {p : K[X]} {c : K}
    (h : algebraMap K[X] (RatFunc K) p = C c) : p.natDegree = 0 := by
  rw [← algebraMap_C, (algebraMap_injective K).eq_iff] at h
  rw [h, natDegree_C]

end

/-- `X - a` is a nonzero element of `K(X)`. -/
theorem X_sub_C_ne_zero (a : K) : (X - C a : RatFunc K) ≠ 0 := by
  simpa [algebraMap_X, algebraMap_C] using algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero a)

/-- For `1 < n`, the rational function `X ^ n - X` is nonzero. -/
theorem X_pow_sub_X_ne_zero {n : ℕ} (hn : 1 < n) : (X ^ n - X : RatFunc K) ≠ 0 := by
  simpa only [map_sub, map_pow, algebraMap_X] using
    algebraMap_ne_zero (Polynomial.X_pow_sub_X_ne_zero (R := K) hn)

/-- `X + n` is a nonzero element of `K(X)` for every natural number `n`. -/
theorem X_add_natCast_ne_zero (n : ℕ) : X + (n : RatFunc K) ≠ 0 := by
  simpa using X_sub_C_ne_zero (-n : K)

/-- `X + 1` is a nonzero element of `K(X)`. -/
theorem X_add_one_ne_zero : (X + 1 : RatFunc K) ≠ 0 := by
  simpa using X_add_natCast_ne_zero (K := K) 1

/-- `X - 1` is a nonzero element of `K(X)`. -/
theorem X_sub_one_ne_zero : (X - 1 : RatFunc K) ≠ 0 := by
  simpa using X_sub_C_ne_zero (1 : K)

/-- `c X ^ a (X - 1) ^ b` is a nonzero element of `K(X)` for `c ≠ 0`. -/
theorem algebraMap_mul_X_zpow_mul_X_sub_one_zpow_ne_zero {c : K} (hc : c ≠ 0)
    (a b : ℤ) : algebraMap K (RatFunc K) c * X ^ a * (X - 1) ^ b ≠ 0 := by
  have hX : (X : RatFunc K) ≠ 0 := by simpa using X_sub_C_ne_zero (0 : K)
  have hX1 : (X - 1 : RatFunc K) ≠ 0 := X_sub_one_ne_zero
  have hc' : algebraMap K (RatFunc K) c ≠ 0 := by simpa using C_injective.ne hc
  exact mul_ne_zero (mul_ne_zero hc' (zpow_ne_zero a hX)) (zpow_ne_zero b hX1)

/-- A linear polynomial in `X`, read in `K(X)`, vanishes exactly when both coefficients do. -/
theorem C_mul_X_add_C_eq_zero_iff {c d : K} : C c * X + C d = 0 ↔ c = 0 ∧ d = 0 := by
  rw [← algebraMap_C, ← algebraMap_C, ← algebraMap_X, ← map_mul, ← map_add,
    map_eq_zero_iff _ (algebraMap_injective K)]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hc, hd⟩ ↦ by simp [hc, hd]⟩
  · simpa using congrArg (fun p : Polynomial K ↦ p.coeff 1) h
  · simpa using congrArg (fun p : Polynomial K ↦ p.coeff 0) h

/-- A nonzero linear polynomial in `X`, read in `K(X)`, is nonzero. -/
theorem C_mul_X_add_C_ne_zero {c d : K} (hcd : c ≠ 0 ∨ d ≠ 0) : C c * X + C d ≠ 0 := by
  rwa [Ne, C_mul_X_add_C_eq_zero_iff, not_and_or]

/-- A rational function `c X + d X⁻¹` is a constant `e` in `K(X)` exactly when
`c = d = e = 0`. -/
theorem C_mul_X_add_C_mul_X_inv_eq_C_iff {c d e : K} :
    C c * X + C d * X⁻¹ = C e ↔ c = 0 ∧ d = 0 ∧ e = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hc, hd, he⟩ ↦ by simp [hc, hd, he]⟩
  have hX : (X : RatFunc K) ≠ 0 := by simpa using X_sub_C_ne_zero (0 : K)
  -- Multiplied by `X`, the identity is one between polynomials.
  have hp : algebraMap (Polynomial K) (RatFunc K) (.C c * .X ^ 2 + .C d) =
      algebraMap (Polynomial K) (RatFunc K) (.C e * .X) := by
    simp only [map_add, map_mul, map_pow, algebraMap_C, algebraMap_X, ← h]
    field_simp
  rw [(algebraMap_injective K).eq_iff] at hp
  refine ⟨?_, ?_, ?_⟩
  · simpa using congrArg (fun p : Polynomial K ↦ p.coeff 2) hp
  · simpa using congrArg (fun p : Polynomial K ↦ p.coeff 0) hp
  · simpa using (congrArg (fun p : Polynomial K ↦ p.coeff 1) hp).symm

/-- In characteristic zero, the linear polynomial `a X - b` with a natural number `a ≠ 0` and an
integer `b`, read in `K(X)`, is nonzero. -/
theorem natCast_mul_X_sub_intCast_ne_zero [CharZero K] {a : ℕ} (ha : a ≠ 0) (b : ℤ) :
    (a : RatFunc K) * X - (b : RatFunc K) ≠ 0 := by
  simpa [sub_eq_add_neg] using
    C_mul_X_add_C_ne_zero (K := K) (c := a) (d := -b) (.inl (Nat.cast_ne_zero.2 ha))

/-- A nonzero polynomial `p`, as a unit of `K(X)`. -/
noncomputable def polyUnit (p : Polynomial K) (hp : p ≠ 0) : (RatFunc K)ˣ :=
  Units.mk0 (algebraMap (Polynomial K) (RatFunc K) p) (algebraMap_ne_zero hp)

@[simp]
theorem coe_polyUnit (p : Polynomial K) (hp : p ≠ 0) :
    (polyUnit p hp : RatFunc K) = algebraMap (Polynomial K) (RatFunc K) p :=
  Units.val_mk0 _

/-- The function `X - u` is the constant `-u` times `1 - X/u`. -/
theorem X_sub_C_eq_C_neg_mul_one_sub_X_div_C (u : Kˣ) :
    (X - C (u : K) : RatFunc K) = C (-(u : K)) * (1 - X / C (u : K)) := by
  have hu : C (u : K) ≠ 0 := C_injective.ne_iff' (map_zero _) |>.mpr u.ne_zero
  rw [map_neg]
  field_simp
  ring

/-- The function `1 - X/u` is nonzero. -/
theorem one_sub_X_div_C_ne_zero (u : K) : (1 - X / C u : RatFunc K) ≠ 0 := by
  intro h
  rcases eq_or_ne u 0 with rfl | hu
  · simp at h
  · rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq (C_injective.ne_iff' (map_zero _) |>.mpr hu)] at h
    exact X_sub_C_ne_zero u (sub_eq_zero.mpr h)

/-- For `j > 0`, `X ^ j - X ^ (-j)` is a unit of `K(X)`. -/
theorem isUnit_X_zpow_sub_X_zpow_neg {j : ℕ} (hj : 0 < j) :
    IsUnit ((X : RatFunc K) ^ (j : ℤ) - X ^ (-(j : ℤ))) := by
  have hX : (X : RatFunc K) ≠ 0 := by simpa using X_sub_C_ne_zero (0 : K)
  refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
  have hpx : (X : RatFunc K) ^ (2 * j) = 1 := by
    have h := congrArg (· * (X : RatFunc K) ^ (j : ℤ)) (sub_eq_zero.mp h0)
    simp only [← zpow_add₀ hX, neg_add_cancel, zpow_zero] at h
    rw [two_mul, ← zpow_natCast, Nat.cast_add, h]
  have hp : (Polynomial.X ^ (2 * j) : Polynomial K) = 1 :=
    algebraMap_injective K (by rw [map_pow, algebraMap_X, hpx, map_one])
  have hdeg := congrArg Polynomial.natDegree hp
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
  omega

end TauCeti.RatFunc

namespace TauCeti

open scoped Polynomial

attribute [local instance] Polynomial.algebra in
/-- If `K` is a fraction field of `R`, then `K(X)` is a fraction field of `R[X]`. -/
theorem isFractionRing_polynomial_ratFunc (R K : Type*) [CommRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] : IsFractionRing R[X] (RatFunc K) := by
  have := (IsFractionRing.injective R K).isDomain (algebraMap R K)
  -- `K[X]` is the localization of `R[X]` at the nonzero constants.
  have := Polynomial.isLocalization (nonZeroDivisors R) K
  exact TauCeti.IsFractionRing.of_isLocalization_of_isFractionRing
    ((nonZeroDivisors R).map Polynomial.C) K[X] _
    (map_le_nonZeroDivisors_of_injective Polynomial.C Polynomial.C_injective le_rfl)

end TauCeti

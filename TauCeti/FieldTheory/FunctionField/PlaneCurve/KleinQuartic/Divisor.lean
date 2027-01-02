/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# The divisors of the coordinates of the Klein quartic

Functions `x` and `y` of a field `F ⊇ k` are **coordinates on the Klein quartic** when `x` is
transcendental over `k`, `F = k(x, y)` and `x³ y + y³ + x = 0`, the equation of the Klein quartic
`X₀³ X₁ + X₁³ X₂ + X₂³ X₀ = 0` (`TauCeti.kleinQuartic`) in the affine chart `X₂ = 1`.

This file computes the divisors of `x` and `y`, over every field `k`. The three vertices
`P₀ = (0 : 0 : 1)`, `P₁ = (0 : 1 : 0)` and `P₂ = (1 : 0 : 0)` of the coordinate triangle lie on
the quartic, each coordinate line `Xᵢ = 0` is tangent to it at one vertex and meets it again at
another, and accordingly

`div x = 3 P₀ - 2 P₁ - P₂` and `div y = P₀ - 3 P₁ + 2 P₂`

for three distinct rational places `P₀`, `P₁`, `P₂`: the zero of `x`, the pole of `y`, and the
place where `ord x < ord y`.

The proof compares orders in the equation. At each place two of the three terms `x³ y`, `y³`
and `x` have equal order, at most that of the third. So the orders `(ord x, ord y)` are a
multiple of `(3, 1)` at a zero of `x`. As `y` is a root of a monic cubic over `k(x)`, the zero
divisor of `x`, of degree `[F : k(x)]` (Stichtenoth, Theorem 1.4.11), has degree a positive
multiple of three and at most three. Hence `x` has a single zero, which is rational and at which
`ord x = 3` and `ord y = 1`. The cyclic symmetry `(X₀ : X₁ : X₂) ↦ (X₁ : X₂ : X₀)` of the quartic
turns `x, y` into the coordinates `y / x, x⁻¹`, and once more into `y⁻¹, x / y`; the zeros of
their first coordinates are the places `P₂` and `P₁`.

## Main definitions

* `TauCeti.IsKleinQuarticCoordinates`: `x` is transcendental, `F = k(x, y)` and
  `x³ y + y³ + x = 0`.

## Main results

* `TauCeti.IsKleinQuarticCoordinates.cycle` and `TauCeti.IsKleinQuarticCoordinates.cycle_cycle`:
  `y / x, x⁻¹` and `y⁻¹, x / y` are again coordinates on the Klein quartic.
* `TauCeti.IsKleinQuarticCoordinates.finrank_adjoin_x`: `[F : k(x)] = 3`.
* `TauCeti.IsKleinQuarticCoordinates.existsUnique_ord_x_pos`: `x` has a single zero, rational,
  at which `ord x = 3` and `ord y = 1`.
* `TauCeti.IsKleinQuarticCoordinates.existsUnique_ord_y_neg`: `y` has a single pole, rational,
  at which `ord x = -2` and `ord y = -3`.
* `TauCeti.IsKleinQuarticCoordinates.existsUnique_ord_x_lt_ord_y`: there is a single place with
  `ord x < ord y`, rational, at which `ord x = -1` and `ord y = 2`.
* `TauCeti.IsKleinQuarticCoordinates.exists_principal_eq`: **the divisors of the coordinates**,
  `div x = 3 P₀ - 2 P₁ - P₂` and `div y = P₀ - 3 P₁ + 2 P₂`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Theorem 1.4.11.
* W. Fulton, *Algebraic Curves*, Sections 5.1 and 8.1, for intersection numbers of a plane curve
  with lines and divisors of rational functions on a smooth plane curve.
-/

public section

open Polynomial TauCeti.AlgebraicGeometry
open scoped IntermediateField

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **Coordinates on the Klein quartic**: `x` is transcendental over `k`, `x` and `y` generate
`F` over `k`, and `x³ y + y³ + x = 0`, the Klein quartic `X₀³ X₁ + X₁³ X₂ + X₂³ X₀ = 0` in the
affine chart `X₂ = 1`. -/
structure IsKleinQuarticCoordinates (k : Type*) {F : Type*} [Field k] [Field F] [Algebra k F]
    (x y : F) : Prop where
  /-- `x` is transcendental over `k`. -/
  transcendental_x : Transcendental k x
  /-- `x` and `y` generate `F` over `k`. -/
  adjoin_eq_top : k⟮x, y⟯ = ⊤
  /-- The equation of the Klein quartic. -/
  equation : x ^ 3 * y + y ^ 3 + x = 0

namespace IsKleinQuarticCoordinates

variable {x y : F} (h : IsKleinQuarticCoordinates k x y)
include h

/-- The first coordinate is nonzero, being transcendental. -/
theorem x_ne_zero : x ≠ 0 :=
  h.transcendental_x.ne_zero

/-- The second coordinate is nonzero: `y = 0` would force `x = 0`. -/
theorem y_ne_zero : y ≠ 0 := by
  rintro rfl
  exact h.x_ne_zero (by simpa using h.equation)

/-! ### The degree of `x` -/

omit h in
private theorem monic_cubic (a b : k⟮x⟯) : (X ^ 3 + (C a * X + C b)).Monic :=
  monic_X_pow_add (degree_linear_le.trans_lt (by norm_num))

omit h in
private theorem natDegree_cubic (a b : k⟮x⟯) : (X ^ 3 + (C a * X + C b)).natDegree = 3 := by
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_linear_le.trans_lt (by norm_num)

/-- `y` is a root of `T³ + x³ T + x` over `k(x)`. -/
private theorem aeval_cubic :
    aeval y (X ^ 3 + (C (IntermediateField.AdjoinSimple.gen k x ^ 3) * X +
      C (IntermediateField.AdjoinSimple.gen k x))) = 0 := by
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C,
    IntermediateField.AdjoinSimple.algebraMap_gen]
  linear_combination h.equation

private theorem adjoin_adjoin_eq_top : k⟮x⟯⟮y⟯ = ⊤ :=
  IntermediateField.adjoin_adjoin_eq_top_iff.mpr <| by
    rw [Set.singleton_union]
    exact h.adjoin_eq_top

private theorem isIntegral_adjoin_x : IsIntegral k⟮x⟯ y :=
  ⟨_, monic_cubic _ _, by rw [← aeval_def]; exact h.aeval_cubic⟩

private theorem finiteDimensional_adjoin_x : FiniteDimensional k⟮x⟯ F := by
  have := IntermediateField.adjoin.finiteDimensional h.isIntegral_adjoin_x
  rw [h.adjoin_adjoin_eq_top] at this
  exact .of_finrank_pos (by rw [← IntermediateField.finrank_top']; exact Module.finrank_pos)

/-- A field with coordinates on the Klein quartic is an algebraic function field. -/
theorem isFunctionField : IsFunctionField k F :=
  have := h.finiteDimensional_adjoin_x
  h.transcendental_x.isFunctionField_adjoin.finite_extension

/-! ### Orders of the coordinates -/

/-- The orders `3 ord x + ord y`, `3 ord y` and `ord x` of the three terms of the equation: each
is at least the smaller of the other two. -/
private theorem ord_terms (P : Place k F) :
    min (3 * P.ord y) (P.ord x) ≤ 3 * P.ord x + P.ord y ∧
      min (3 * P.ord x + P.ord y) (P.ord x) ≤ 3 * P.ord y ∧
      min (3 * P.ord x + P.ord y) (3 * P.ord y) ≤ P.ord x := by
  have hx := h.x_ne_zero
  have hy := h.y_ne_zero
  -- The ultrametric inequality for three terms adding up to zero.
  have key {f g e : F} (hf : f ≠ 0) (hsum : f + g + e = 0) :
      min (P.ord g) (P.ord e) ≤ P.ord f := by
    have hge : g + e = -f := by linear_combination hsum
    have := P.min_ord_le_ord_add (f := g) (g := e) (by rw [hge]; exact neg_ne_zero.mpr hf)
    rwa [hge, P.ord_neg] at this
  have h₁ : P.ord (x ^ 3 * y) = 3 * P.ord x + P.ord y := by
    rw [P.ord_mul (pow_ne_zero 3 hx) hy, P.ord_pow]
    push_cast
    ring
  have h₂ : P.ord (y ^ 3) = 3 * P.ord y := by
    rw [P.ord_pow]
    push_cast
    ring
  refine ⟨?_, ?_, ?_⟩
  · have := key (mul_ne_zero (pow_ne_zero 3 hx) hy) h.equation
    rwa [h₁, h₂] at this
  · have := key (pow_ne_zero 3 hy)
      (show y ^ 3 + x ^ 3 * y + x = 0 by linear_combination h.equation)
    rwa [h₁, h₂] at this
  · have := key hx
      (show x + x ^ 3 * y + y ^ 3 = 0 by linear_combination h.equation)
    rwa [h₁, h₂] at this

/-- At a zero of `x`, the orders are in ratio `3 : 1`. -/
private theorem ord_x_eq_three_mul_ord_y_of_ord_x_pos {P : Place k F} (hP : 0 < P.ord x) :
    P.ord x = 3 * P.ord y := by
  have := h.ord_terms P
  omega

/-- **The degree of `x`**: `[F : k(x)] = 3`, over every field `k`. -/
theorem finrank_adjoin_x : Module.finrank k⟮x⟯ F = 3 := by
  classical
  have hF := h.isFunctionField
  have := h.finiteDimensional_adjoin_x
  -- The zero divisor of `x` has degree `[F : k(x)]`, and every coefficient is divisible by `3`.
  have hdeg := Divisor.degree_zeros hF (Units.mk0 x h.x_ne_zero) h.transcendental_x
  rw [Units.val_mk0] at hdeg
  have hdvd : (3 : ℤ) ∣ Module.finrank k⟮x⟯ F := by
    rw [← hdeg, Divisor.degree_apply]
    refine Finset.dvd_sum fun P _ ↦ Dvd.dvd.mul_right ?_ _
    rw [← WeilDivisor.coeff, Divisor.coeff_zeros, Units.val_mk0]
    by_cases hP : 0 < P.ord x
    · rw [max_eq_left hP.le, h.ord_x_eq_three_mul_ord_y_of_ord_x_pos hP]
      exact dvd_mul_right _ _
    · rw [max_eq_right (not_lt.mp hP)]
      exact dvd_zero _
  have hge : 3 ≤ Module.finrank k⟮x⟯ F :=
    Nat.le_of_dvd Module.finrank_pos (by exact_mod_cast hdvd)
  -- `y` generates `F` over `k(x)` and is a root of a monic cubic.
  have hle : Module.finrank k⟮x⟯ F ≤ 3 := by
    rw [← IntermediateField.finrank_top', ← h.adjoin_adjoin_eq_top,
      IntermediateField.adjoin.finrank h.isIntegral_adjoin_x,
      ← natDegree_cubic (IntermediateField.AdjoinSimple.gen k x ^ 3)
        (IntermediateField.AdjoinSimple.gen k x)]
    exact natDegree_le_of_dvd (minpoly.dvd _ _ h.aeval_cubic) (monic_cubic _ _).ne_zero
  omega

/-- At a zero `P` of `x`: `P` is rational, `ord_P x = 3`, `ord_P y = 1`, and `P` is the only zero
of `x`. The zero divisor of `x` has degree `3` and contains `ord_P x • P` with
`ord_P x = 3 ord_P y ≥ 3`, so it equals `3 • P`. -/
private theorem degree_eq_one_and_ord_eq_and_unique {P : Place k F} (hP : 0 < P.ord x) :
    P.degree = 1 ∧ P.ord x = 3 ∧ P.ord y = 1 ∧ ∀ Q : Place k F, 0 < Q.ord x → Q = P := by
  have hF := h.isFunctionField
  set z := Units.mk0 x h.x_ne_zero
  have hdeg : (Divisor.zeros hF z).degree = 3 := by
    rw [Divisor.degree_zeros hF z h.transcendental_x, Units.val_mk0, h.finrank_adjoin_x]
    rfl
  have hcoeff (Q : Place k F) : (Divisor.zeros hF z).coeff Q = Q.ord x ⊔ 0 := by
    rw [Divisor.coeff_zeros, Units.val_mk0]
  have hxy := h.ord_x_eq_three_mul_ord_y_of_ord_x_pos hP
  have hle := Divisor.coeff_le_degree hF (Divisor.zeros_nonneg hF z) P
  rw [hcoeff, hdeg, max_eq_left hP.le] at hle
  have hx3 : P.ord x = 3 := by omega
  -- `3 • P ≤ (x)₀`, and both have degree `3` once `P` is rational.
  have hsub : (3 : ℤ) • WeilDivisor.ofPoint P ≤ Divisor.zeros hF z := by
    refine WeilDivisor.le_iff.mpr fun Q ↦ ?_
    rw [WeilDivisor.coeff_zsmul, hcoeff]
    by_cases hQ : Q = P
    · subst hQ
      rw [WeilDivisor.coeff_ofPoint_self, hx3]
      simp
    · rw [WeilDivisor.coeff_ofPoint_of_ne hQ]
      simp
  have hdegP : P.degree = 1 := by
    have h₁ := Divisor.degree_le_of_le hsub
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hdeg] at h₁
    have h₂ : (1 : ℤ) ≤ P.degree := mod_cast P.one_le_degree_of_isFunctionField hF
    omega
  have heq := Divisor.eq_of_le_of_degree_eq hF hsub (by
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hdeg, hdegP]
    rfl)
  refine ⟨hdegP, hx3, by omega, fun Q hQ ↦ by_contra fun hne ↦ ?_⟩
  have := congrArg (fun D : Divisor k F ↦ D.coeff Q) heq
  simp only [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero,
    hcoeff] at this
  omega

/-- **The zero of `x`**: coordinates on the Klein quartic have exactly one place at which `x`
has a zero. -/
theorem existsUnique_ord_x_pos : ∃! P : Place k F, 0 < P.ord x := by
  obtain ⟨P, hP⟩ := Place.exists_ord_pos h.isFunctionField h.transcendental_x
  exact ⟨P, hP, (h.degree_eq_one_and_ord_eq_and_unique hP).2.2.2⟩

/-- **The zero of `x` is rational.** -/
theorem degree_eq_one_of_ord_x_pos {P : Place k F} (hP : 0 < P.ord x) : P.degree = 1 :=
  (h.degree_eq_one_and_ord_eq_and_unique hP).1

/-- **The zero of `x` is a triple zero.** -/
theorem ord_x_eq_three_of_ord_x_pos {P : Place k F} (hP : 0 < P.ord x) : P.ord x = 3 :=
  (h.degree_eq_one_and_ord_eq_and_unique hP).2.1

/-- **`y` has a simple zero at the zero of `x`.** -/
theorem ord_y_eq_one_of_ord_x_pos {P : Place k F} (hP : 0 < P.ord x) : P.ord y = 1 :=
  (h.degree_eq_one_and_ord_eq_and_unique hP).2.2.1

/-! ### The cyclic symmetry -/

/-- **The cyclic symmetry of the Klein quartic**: `(X₀ : X₁ : X₂) ↦ (X₁ : X₂ : X₀)` preserves
`X₀³ X₁ + X₁³ X₂ + X₂³ X₀`, so `y / x` and `x⁻¹` are again coordinates on the Klein quartic. The
zero of `y / x` is the place where `ord x < ord y`. -/
theorem cycle : IsKleinQuarticCoordinates k (y / x) x⁻¹ where
  transcendental_x halg := by
    -- `y / x` has order `1 - 3 = -2` at the zero of `x`, so it is not a constant.
    obtain ⟨P, hP, -⟩ := h.existsUnique_ord_x_pos
    have h0 := P.ord_eq_zero_of_isAlgebraic halg
    rw [P.ord_div h.y_ne_zero h.x_ne_zero, h.ord_y_eq_one_of_ord_x_pos hP,
      h.ord_x_eq_three_of_ord_x_pos hP] at h0
    norm_num at h0
  adjoin_eq_top := by
    rw [eq_top_iff, ← h.adjoin_eq_top, IntermediateField.adjoin_le_iff]
    have hinv : x⁻¹ ∈ k⟮y / x, x⁻¹⟯ := IntermediateField.subset_adjoin k _ (by simp)
    have hdiv : y / x ∈ k⟮y / x, x⁻¹⟯ := IntermediateField.subset_adjoin k _ (by simp)
    have hx : x ∈ k⟮y / x, x⁻¹⟯ := by simpa using inv_mem hinv
    rintro _ (rfl | rfl)
    · exact hx
    · simpa [h.x_ne_zero] using mul_mem hdiv hx
  equation := by
    have hx := h.x_ne_zero
    field_simp
    linear_combination h.equation

/-- **The inverse cyclic symmetry of the Klein quartic**: `(X₀ : X₁ : X₂) ↦ (X₂ : X₀ : X₁)`
preserves the Klein quartic, so `y⁻¹` and `x / y` are again coordinates on it. The zero of `y⁻¹`
is the pole of `y`. -/
theorem cycle_cycle : IsKleinQuarticCoordinates k y⁻¹ (x / y) := by
  have h₂ := h.cycle.cycle
  have hx := h.x_ne_zero
  have hy := h.y_ne_zero
  have e₁ : x⁻¹ / (y / x) = y⁻¹ := by field_simp
  have e₂ : (y / x)⁻¹ = x / y := by rw [inv_div]
  rwa [e₁, e₂] at h₂

/-! ### The pole of `y` and the place where `ord x < ord y` -/

/-- **The pole of `y`**: coordinates on the Klein quartic have exactly one place at which `y`
has a pole. -/
theorem existsUnique_ord_y_neg : ∃! P : Place k F, P.ord y < 0 :=
  (existsUnique_congr fun P ↦ by rw [P.ord_inv, neg_pos]).mp h.cycle_cycle.existsUnique_ord_x_pos

/-- **The pole of `y` is rational.** -/
theorem degree_eq_one_of_ord_y_neg {P : Place k F} (hP : P.ord y < 0) : P.degree = 1 :=
  h.cycle_cycle.degree_eq_one_of_ord_x_pos (by rwa [P.ord_inv, neg_pos])

/-- **`y` has a triple pole at its pole.** -/
theorem ord_y_eq_neg_three_of_ord_y_neg {P : Place k F} (hP : P.ord y < 0) : P.ord y = -3 := by
  have := h.cycle_cycle.ord_x_eq_three_of_ord_x_pos (by rwa [P.ord_inv, neg_pos])
  rw [P.ord_inv] at this
  omega

/-- **`x` has a double pole at the pole of `y`.** -/
theorem ord_x_eq_neg_two_of_ord_y_neg {P : Place k F} (hP : P.ord y < 0) : P.ord x = -2 := by
  have := h.cycle_cycle.ord_y_eq_one_of_ord_x_pos (by rwa [P.ord_inv, neg_pos])
  rw [P.ord_div h.x_ne_zero h.y_ne_zero, h.ord_y_eq_neg_three_of_ord_y_neg hP] at this
  omega

/-- **The place where `ord x < ord y`**: coordinates on the Klein quartic have exactly one such
place, the zero of `y / x`. -/
theorem existsUnique_ord_x_lt_ord_y : ∃! P : Place k F, P.ord x < P.ord y :=
  (existsUnique_congr fun P ↦ by rw [P.ord_div h.y_ne_zero h.x_ne_zero, sub_pos]).mp
    h.cycle.existsUnique_ord_x_pos

/-- **The place where `ord x < ord y` is rational.** -/
theorem degree_eq_one_of_ord_x_lt_ord_y {P : Place k F} (hP : P.ord x < P.ord y) :
    P.degree = 1 :=
  h.cycle.degree_eq_one_of_ord_x_pos (by rwa [P.ord_div h.y_ne_zero h.x_ne_zero, sub_pos])

/-- **`x` has a simple pole where `ord x < ord y`.** -/
theorem ord_x_eq_neg_one_of_ord_x_lt_ord_y {P : Place k F} (hP : P.ord x < P.ord y) :
    P.ord x = -1 := by
  have := h.cycle.ord_y_eq_one_of_ord_x_pos (by rwa [P.ord_div h.y_ne_zero h.x_ne_zero, sub_pos])
  rw [P.ord_inv] at this
  omega

/-- **`y` has a double zero where `ord x < ord y`.** -/
theorem ord_y_eq_two_of_ord_x_lt_ord_y {P : Place k F} (hP : P.ord x < P.ord y) :
    P.ord y = 2 := by
  have := h.cycle.ord_x_eq_three_of_ord_x_pos (by rwa [P.ord_div h.y_ne_zero h.x_ne_zero, sub_pos])
  rw [P.ord_div h.y_ne_zero h.x_ne_zero, h.ord_x_eq_neg_one_of_ord_x_lt_ord_y hP] at this
  omega

/-! ### The divisors of `x` and `y` -/

/-- **The divisors of the coordinates of the Klein quartic**: for coordinates `x, y` on the Klein
quartic over any field `k`, there are three distinct rational places `P₀`, `P₁`, `P₂` (the
vertices `(0 : 0 : 1)`, `(0 : 1 : 0)` and `(1 : 0 : 0)` of the coordinate triangle) with

`div x = 3 P₀ - 2 P₁ - P₂` and `div y = P₀ - 3 P₁ + 2 P₂`. -/
theorem exists_principal_eq :
    ∃ P₀ P₁ P₂ : Place k F, P₀.degree = 1 ∧ P₁.degree = 1 ∧ P₂.degree = 1 ∧
      P₀ ≠ P₁ ∧ P₀ ≠ P₂ ∧ P₁ ≠ P₂ ∧
      Divisor.principal h.isFunctionField (Units.mk0 x h.x_ne_zero) =
        (3 : ℤ) • WeilDivisor.ofPoint P₀ - (2 : ℤ) • WeilDivisor.ofPoint P₁ -
          WeilDivisor.ofPoint P₂ ∧
      Divisor.principal h.isFunctionField (Units.mk0 y h.y_ne_zero) =
        WeilDivisor.ofPoint P₀ - (3 : ℤ) • WeilDivisor.ofPoint P₁ +
          (2 : ℤ) • WeilDivisor.ofPoint P₂ := by
  obtain ⟨P₀, h₀, hu₀⟩ := h.existsUnique_ord_x_pos
  obtain ⟨P₁, h₁, hu₁⟩ := h.existsUnique_ord_y_neg
  obtain ⟨P₂, h₂, hu₂⟩ := h.existsUnique_ord_x_lt_ord_y
  have hx₀ := h.ord_x_eq_three_of_ord_x_pos h₀
  have hy₀ := h.ord_y_eq_one_of_ord_x_pos h₀
  have hx₁ := h.ord_x_eq_neg_two_of_ord_y_neg h₁
  have hy₁ := h.ord_y_eq_neg_three_of_ord_y_neg h₁
  have hx₂ := h.ord_x_eq_neg_one_of_ord_x_lt_ord_y h₂
  have hy₂ := h.ord_y_eq_two_of_ord_x_lt_ord_y h₂
  have h₀₁ : P₀ ≠ P₁ := by rintro rfl; omega
  have h₀₂ : P₀ ≠ P₂ := by rintro rfl; omega
  have h₁₂ : P₁ ≠ P₂ := by rintro rfl; omega
  -- Away from the three vertices both orders vanish.
  have hrest (Q : Place k F) (hQ₀ : Q ≠ P₀) (hQ₁ : Q ≠ P₁) (hQ₂ : Q ≠ P₂) :
      Q.ord x = 0 ∧ Q.ord y = 0 := by
    have := not_lt.mp fun hQ ↦ hQ₀ (hu₀ Q hQ)
    have := not_lt.mp fun hQ ↦ hQ₁ (hu₁ Q hQ)
    have := not_lt.mp fun hQ ↦ hQ₂ (hu₂ Q hQ)
    omega
  refine ⟨P₀, P₁, P₂, h.degree_eq_one_of_ord_x_pos h₀, h.degree_eq_one_of_ord_y_neg h₁,
    h.degree_eq_one_of_ord_x_lt_ord_y h₂, h₀₁, h₀₂, h₁₂, ?_, ?_⟩ <;>
  · ext Q
    simp only [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_sub,
      WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul]
    by_cases hQ₀ : Q = P₀
    · subst hQ₀
      simp [WeilDivisor.coeff_ofPoint_of_ne h₀₁, WeilDivisor.coeff_ofPoint_of_ne h₀₂, hx₀, hy₀]
    by_cases hQ₁ : Q = P₁
    · subst hQ₁
      simp [WeilDivisor.coeff_ofPoint_of_ne h₀₁.symm, WeilDivisor.coeff_ofPoint_of_ne h₁₂, hx₁,
        hy₁]
    by_cases hQ₂ : Q = P₂
    · subst hQ₂
      simp [WeilDivisor.coeff_ofPoint_of_ne h₀₂.symm, WeilDivisor.coeff_ofPoint_of_ne h₁₂.symm,
        hx₂, hy₂]
    obtain ⟨hxQ, hyQ⟩ := hrest Q hQ₀ hQ₁ hQ₂
    simp [WeilDivisor.coeff_ofPoint_of_ne hQ₀, WeilDivisor.coeff_ofPoint_of_ne hQ₁,
      WeilDivisor.coeff_ofPoint_of_ne hQ₂, hxQ, hyQ]

end IsKleinQuarticCoordinates

end TauCeti

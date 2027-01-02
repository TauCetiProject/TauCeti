/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Consequences.WeierstrassGaps
public import TauCeti.FieldTheory.FunctionField.PlaneCurve.KleinQuartic.Divisor
import TauCeti.FieldTheory.FunctionField.PlaneCurve.KleinQuartic.Basic

/-!
# The Weierstrass gaps of the Klein quartic at the vertices of the coordinate triangle

Let `x, y` be coordinates on the Klein quartic `x³ y + y³ + x = 0` over a field `k` with
`7 ≠ 0`, so that `F = k(x, y)` has genus `3`. At each vertex of the coordinate triangle the
tangent line meets the quartic with multiplicity three: these vertices are flexes. This file shows
that they have gaps `1, 2, 4` and Weierstrass weight `1`.

At the zero `P₀` of `x`, the divisors `div x = 3 P₀ - 2 P₁ - P₂` and `div y = P₀ - 3 P₁ + 2 P₂`
(`TauCeti.IsKleinQuarticCoordinates.exists_principal_eq`) show that `x⁻¹` and `y / x²` have poles
of orders `3` and `5` at `P₀` and no other poles. So `3` and `5` are pole numbers at `P₀`, and the
three gaps of the rational place `P₀` in `1, …, 5` (the Weierstrass gap theorem,
`TauCeti.Place.card_weierstrassGaps`) are `1, 2, 4`. The cyclic symmetry of the quartic
(`TauCeti.IsKleinQuarticCoordinates.cycle`) carries this over to the pole `P₁` of `y` and to the
place `P₂` where `ord x < ord y`.

The gaps and weights hold whenever `7 ≠ 0`, but the vertices are Weierstrass points, that is, their
gaps differ from those of a general geometric point (a rational place after extending the constants
to an algebraic closure of `k`), only when also `3 ≠ 0`. In characteristic `3` the Klein quartic is
nonclassical: a general geometric point already has gaps `1, 2, 4`. The comparison is with geometric
points, not with the places of `F / k`: over a finite field `k`, all but finitely many places of
`F / k` have degree at least `5`, and `2` is a pole number at each of them.

## Main results

* `TauCeti.IsKleinQuarticCoordinates.genus_eq_three`: the Klein quartic has genus `3`.
* `TauCeti.IsKleinQuarticCoordinates.weierstrassGaps_eq_of_ord_x_pos` and
  `TauCeti.IsKleinQuarticCoordinates.weierstrassWeight_eq_one_of_ord_x_pos`: the zero of `x` has
  gaps `1, 2, 4` and Weierstrass weight `1`.
* `TauCeti.IsKleinQuarticCoordinates.weierstrassGaps_eq_of_ord_y_neg` and
  `TauCeti.IsKleinQuarticCoordinates.weierstrassWeight_eq_one_of_ord_y_neg`: the same at the pole
  of `y`.
* `TauCeti.IsKleinQuarticCoordinates.weierstrassGaps_eq_of_ord_x_lt_ord_y` and
  `TauCeti.IsKleinQuarticCoordinates.weierstrassWeight_eq_one_of_ord_x_lt_ord_y`: the same at the
  place where `ord x < ord y`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Theorem 1.6.8.
* N. D. Elkies, *The Klein quartic in number theory*, in *The Eightfold Way*, MSRI Publications
  35, Cambridge University Press, 1999, 51–101, for the flexes of the Klein quartic, which in
  characteristic zero are its Weierstrass points.
-/

public section

open scoped IntermediateField

namespace TauCeti.IsKleinQuarticCoordinates

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {x y : F} (h : IsKleinQuarticCoordinates k x y)
include h

/-- **The Klein quartic has genus three**: a field with coordinates on the Klein quartic over a
field with `7 ≠ 0` has genus `3`. -/
theorem genus_eq_three (h7 : (7 : k) ≠ 0) : genus k F = 3 :=
  genus_eq_three_of_pow_three_mul_add_pow_three_add_eq_zero h7 h.transcendental_x h.adjoin_eq_top
    h.equation

/-- `3` is a pole number at the zero of `x`, witnessed by `x⁻¹`. -/
private theorem isPoleNumber_three_of_ord_x_pos {P : Place k F} (hP : 0 < P.ord x) :
    P.IsPoleNumber 3 := by
  refine (P.isPoleNumber_iff 3).mpr ⟨x⁻¹, inv_ne_zero h.x_ne_zero, ?_, fun Q hQ ↦ ?_⟩
  · rw [P.ord_inv, h.ord_x_eq_three_of_ord_x_pos hP]
    norm_num
  · rw [Q.ord_inv, neg_nonneg]
    exact not_lt.mp fun hQx ↦ hQ (h.existsUnique_ord_x_pos.unique hQx hP)

/-- `5` is a pole number at the zero of `x`, witnessed by `y / x²`: it has order
`1 - 2 · 3 = -5` there, order `-3 + 2 · 2 = 1` at the pole of `y`, order `2 + 2 · 1 = 4` at the
place where `ord x < ord y`, and order `0` elsewhere. -/
private theorem isPoleNumber_five_of_ord_x_pos {P : Place k F} (hP : 0 < P.ord x) :
    P.IsPoleNumber 5 := by
  have hx := h.x_ne_zero
  have hy := h.y_ne_zero
  have hord (Q : Place k F) : Q.ord (y / x ^ 2) = Q.ord y - 2 * Q.ord x := by
    rw [Q.ord_div hy (pow_ne_zero 2 hx), Q.ord_pow]
    push_cast
    ring
  refine (P.isPoleNumber_iff 5).mpr
    ⟨y / x ^ 2, div_ne_zero hy (pow_ne_zero 2 hx), ?_, fun Q hQ ↦ ?_⟩
  · rw [hord, h.ord_y_eq_one_of_ord_x_pos hP, h.ord_x_eq_three_of_ord_x_pos hP]
    norm_num
  · rw [hord]
    have hQx : Q.ord x ≤ 0 := not_lt.mp fun hQx ↦ hQ (h.existsUnique_ord_x_pos.unique hQx hP)
    by_cases hQy : Q.ord y < 0
    · rw [h.ord_y_eq_neg_three_of_ord_y_neg hQy, h.ord_x_eq_neg_two_of_ord_y_neg hQy]
      norm_num
    by_cases hQxy : Q.ord x < Q.ord y
    · rw [h.ord_y_eq_two_of_ord_x_lt_ord_y hQxy, h.ord_x_eq_neg_one_of_ord_x_lt_ord_y hQxy]
      norm_num
    omega

/-- **The Weierstrass gaps of the Klein quartic at the zero of `x`**: for coordinates `x, y` on
the Klein quartic over a field with `7 ≠ 0`, the gaps at the zero of `x` are `1, 2, 4`. -/
theorem weierstrassGaps_eq_of_ord_x_pos (h7 : (7 : k) ≠ 0) {P : Place k F} (hP : 0 < P.ord x) :
    P.weierstrassGaps = {1, 2, 4} := by
  have hg := h.genus_eq_three h7
  have h3 := h.isPoleNumber_three_of_ord_x_pos hP
  have h5 := h.isPoleNumber_five_of_ord_x_pos hP
  -- A gap lies in `1, …, 5` and is neither of the pole numbers `3` and `5`.
  refine Finset.eq_of_subset_of_card_le (fun n hn ↦ ?_) ?_
  · rw [P.mem_weierstrassGaps_iff, hg] at hn
    obtain ⟨hn₁, hn₅, hgap⟩ := hn
    have hn₃ : n ≠ 3 := by rintro rfl; exact (P.isGap_iff_not_isPoleNumber 3).mp hgap h3
    have hn₅' : n ≠ 5 := by rintro rfl; exact (P.isGap_iff_not_isPoleNumber 5).mp hgap h5
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · rw [P.card_weierstrassGaps h.isFunctionField (h.degree_eq_one_of_ord_x_pos hP), hg]
    decide

/-- **The zero of `x` has Weierstrass weight `1`** on the Klein quartic over a field with
`7 ≠ 0`: its gaps `1, 2, 4` have weight `(1 - 1) + (2 - 2) + (4 - 3) = 1`. -/
theorem weierstrassWeight_eq_one_of_ord_x_pos (h7 : (7 : k) ≠ 0) {P : Place k F}
    (hP : 0 < P.ord x) : P.weierstrassWeight = 1 := by
  have hsum := P.weierstrassWeight_add_card_add_one_choose_two
  rw [h.weierstrassGaps_eq_of_ord_x_pos h7 hP] at hsum
  have hcard : (({1, 2, 4} : Finset ℕ).card + 1).choose 2 = 6 := by decide
  have hgaps : ∑ n ∈ ({1, 2, 4} : Finset ℕ), n = 7 := by decide
  omega

/-- **The Weierstrass gaps of the Klein quartic at the pole of `y`** are `1, 2, 4`, over a field
with `7 ≠ 0`. -/
theorem weierstrassGaps_eq_of_ord_y_neg (h7 : (7 : k) ≠ 0) {P : Place k F} (hP : P.ord y < 0) :
    P.weierstrassGaps = {1, 2, 4} :=
  h.cycle_cycle.weierstrassGaps_eq_of_ord_x_pos h7 (by rwa [P.ord_inv, neg_pos])

/-- **The pole of `y` has Weierstrass weight `1`** on the Klein quartic over a field with
`7 ≠ 0`. -/
theorem weierstrassWeight_eq_one_of_ord_y_neg (h7 : (7 : k) ≠ 0) {P : Place k F}
    (hP : P.ord y < 0) : P.weierstrassWeight = 1 :=
  h.cycle_cycle.weierstrassWeight_eq_one_of_ord_x_pos h7 (by rwa [P.ord_inv, neg_pos])

/-- **The Weierstrass gaps of the Klein quartic at the place where `ord x < ord y`** are
`1, 2, 4`, over a field with `7 ≠ 0`. -/
theorem weierstrassGaps_eq_of_ord_x_lt_ord_y (h7 : (7 : k) ≠ 0) {P : Place k F}
    (hP : P.ord x < P.ord y) : P.weierstrassGaps = {1, 2, 4} :=
  h.cycle.weierstrassGaps_eq_of_ord_x_pos h7
    (by rwa [P.ord_div h.y_ne_zero h.x_ne_zero, sub_pos])

/-- **The place where `ord x < ord y` has Weierstrass weight `1`** on the Klein quartic over a
field with `7 ≠ 0`. -/
theorem weierstrassWeight_eq_one_of_ord_x_lt_ord_y (h7 : (7 : k) ≠ 0) {P : Place k F}
    (hP : P.ord x < P.ord y) : P.weierstrassWeight = 1 :=
  h.cycle.weierstrassWeight_eq_one_of_ord_x_pos h7
    (by rwa [P.ord_div h.y_ne_zero h.x_ne_zero, sub_pos])

end TauCeti.IsKleinQuarticCoordinates

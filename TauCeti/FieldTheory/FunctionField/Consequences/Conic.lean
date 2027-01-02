/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Conic.Tower
public import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
public import TauCeti.FieldTheory.FunctionField.Place.Map
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop

/-!
# A genus-zero function field that is not rational

Genus zero together with a divisor of degree one forces a function field to be rational
(`TauCeti.nonempty_algEquiv_ratFunc_of_genus_eq_zero_of_divisor_degree_eq_one`, Stichtenoth,
Proposition 1.6.3). Genus zero alone does not. This file records the standard counterexample: the
function field of the conic `x² + y² + 1 = 0` over a field `k` in which `a² + b² + 1 = 0` has no
solution, such as `ℝ`, `ℚ`, or any ordered field (Stichtenoth, Remark 1.6.4).

Over such a `k`, a field containing `x` and `y` with `x² + y² + 1 = 0` has no place of degree one:
the residue field of a rational place `P` is `k`, so if `x` is regular at `P` the residues of `x`
and `y` solve `a² + b² + 1 = 0`, and if `x` has a pole at `P` then so does `y`, and the residue of
`y / x` is a square root of `−1`. In particular such a field is not isomorphic to `k(x)`.

The function field of the conic is `F = k(x, y)` with `y² = −x² − 1`, a special case of
`TauCeti.IsConicFunctionField`; so it has genus zero and exact constant field `k` whenever `2 ≠ 0`
in `k` (`TauCeti.IsConicFunctionField.genus_eq_zero`). When the conic has no `k`-point it therefore
has no divisor of degree one either.

## Main results

* `TauCeti.Place.degree_ne_one_of_sq_add_sq_add_one_eq_zero`: over such a `k`, a field containing
  `x` and `y` with `x² + y² + 1 = 0` has no place of degree one.
* `TauCeti.isEmpty_algEquiv_ratFunc_of_sq_add_sq_add_one_eq_zero`: **such a field is not
  rational**.
* `TauCeti.isConicFunctionField_of_sq_add_sq_add_one_eq_zero`: the field is the function field of
  the conic `y² = a x² + b` with `a = b = -1`, so it has genus zero when `2 ≠ 0`.
* `TauCeti.not_exists_divisor_degree_eq_one_of_sq_add_sq_add_one_eq_zero`: the conic without
  `k`-points has no divisor of degree one.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Remark 1.6.4.
-/

public section

open Polynomial

open scoped IntermediateField

namespace TauCeti

variable {k F : Type*} [Field k] [Field F]

section Place

variable [Algebra k F]

/-- **The conic `x² + y² + 1 = 0` has no rational place.** If `a² + b² + 1 = 0` has no solution
in `k`, then a field `F / k` containing `x` and `y` with `x² + y² + 1 = 0` has no place of degree
one: at such a place the relation, or its rescaling `(y / x)² + (1 / x)² + 1 = 0` at a pole of
`x`, would reduce to a solution in the residue field `k`. -/
theorem Place.degree_ne_one_of_sq_add_sq_add_one_eq_zero (hk : ∀ a b : k, a ^ 2 + b ^ 2 + 1 ≠ 0)
    {x y : F} (hxy : x ^ 2 + y ^ 2 + 1 = 0) (P : Place k F) : P.degree ≠ 1 := by
  intro hP
  -- the residue map at a rational place, with values in `k`
  let φ : P.integers →+* k :=
    ((P.residueFieldEquivOfDegreeEqOne hP).symm : P.ResidueField →+* k).comp
      (IsLocalRing.residue P.integers)
  have hφ : ∀ z : P.integers, P.valuation (z : F) < 1 → φ z = 0 := fun z hz ↦ by
    simp [φ, P.residue_eq_zero_iff_valuation_lt_one.mpr hz]
  have hy2 : y ^ 2 = -(x ^ 2 + 1) := by linear_combination hxy
  rcases le_or_gt (P.valuation x) 1 with hx | hx
  · -- `x` and `y` are regular at `P`, and their residues solve `a² + b² + 1 = 0`
    have hy : P.valuation y ≤ 1 := by
      have h : P.valuation y ^ 2 ≤ 1 := by
        rw [← map_pow, hy2, Valuation.map_neg]
        exact (P.valuation.map_add _ _).trans
          (max_le (by rw [map_pow]; exact pow_le_one₀ zero_le hx) (by simp))
      exact (pow_le_one_iff_of_nonneg zero_le two_ne_zero).mp h
    have hx' : x ∈ P.integers := P.mem_integers_iff.mpr hx
    have hy' : y ∈ P.integers := P.mem_integers_iff.mpr hy
    have hrel : (⟨x, hx'⟩ : P.integers) ^ 2 + ⟨y, hy'⟩ ^ 2 + 1 = 0 :=
      Subtype.ext (by push_cast; exact hxy)
    have := congrArg φ hrel
    rw [map_add, map_add, map_pow, map_pow, map_one, map_zero] at this
    exact hk (φ ⟨x, hx'⟩) (φ ⟨y, hy'⟩) this
  · -- `x` has a pole at `P`, hence so does `y`, and `(y / x)² + (1 / x)² + 1 = 0` reduces to a
    -- square root of `-1` in `k`
    have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
    have hvx : P.valuation x ≠ 0 := (zero_lt_one.trans hx).ne'
    have hvy : P.valuation y = P.valuation x := by
      refine (pow_left_inj₀ zero_le zero_le two_ne_zero).mp ?_
      rw [← map_pow, hy2, Valuation.map_neg, Valuation.map_add_eq_of_lt_left, map_pow]
      rw [map_one, map_pow]
      exact one_lt_pow₀ hx two_ne_zero
    have hu : y / x ∈ P.integers := by
      rw [P.mem_integers_iff, Valuation.map_div, hvy, div_self hvx]
    have hinv : P.valuation x⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hx
    have hinv' : x⁻¹ ∈ P.integers := P.mem_integers_iff.mpr hinv.le
    have hrel : (⟨y / x, hu⟩ : P.integers) ^ 2 + ⟨x⁻¹, hinv'⟩ ^ 2 + 1 = 0 := by
      refine Subtype.ext ?_
      push_cast
      field_simp
      linear_combination hxy
    have := congrArg φ hrel
    rw [map_add, map_add, map_pow, map_pow, map_one, map_zero, hφ ⟨x⁻¹, hinv'⟩ hinv] at this
    exact hk (φ ⟨y / x, hu⟩) 0 this

/-- **A field with a pointless conic is not rational** (Stichtenoth, Remark 1.6.4): if
`a² + b² + 1 = 0` has no solution in `k`, then a field `F / k` containing `x` and `y` with
`x² + y² + 1 = 0` admits no `k`-isomorphism with `k(x)`, since such an isomorphism would transport
the rational place at infinity of `k(x)` to a rational place of `F`. -/
theorem isEmpty_algEquiv_ratFunc_of_sq_add_sq_add_one_eq_zero
    (hk : ∀ a b : k, a ^ 2 + b ^ 2 + 1 ≠ 0) {x y : F} (hxy : x ^ 2 + y ^ 2 + 1 = 0) :
    IsEmpty (F ≃ₐ[k] RatFunc k) :=
  ⟨fun e ↦ Place.degree_ne_one_of_sq_add_sq_add_one_eq_zero hk hxy
    ((Place.infty k).map e.symm) (by simp)⟩

end Place

section Conic

variable [Algebra (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

/-- **The conic `x² + y² + 1 = 0` is the conic `y² = a x² + b` with `a = b = -1`.** So the
results on `TauCeti.IsConicFunctionField` apply to its function field: it is a function field in
every characteristic, and when `2 ≠ 0` in `k` it has exact constant field `k` and genus zero. -/
theorem isConicFunctionField_of_sq_add_sq_add_one_eq_zero {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : algebraMap (RatFunc k) F RatFunc.X ^ 2 + y ^ 2 + 1 = 0) :
    IsConicFunctionField (-1 : k) (-1) F := by
  refine isConicFunctionField_iff.2 ⟨y, algebraMap (RatFunc k) F RatFunc.X, ?_,
    transcendental_algebraMap_X, ?_⟩
  · simp only [map_neg, map_one]
    linear_combination hy
  · simpa [Set.pair_comm] using
      IntermediateField.adjoin_image_union_eq_top RatFunc.adjoin_X hgen

/-- **The pointless conic has no divisor of degree one**: it has genus zero, and a genus-zero
function field with a divisor of degree one has a rational place, which the conic lacks. With
`TauCeti.IsConicFunctionField.genus_eq_zero`, this records that the degree-one divisor in
`TauCeti.nonempty_algEquiv_ratFunc_of_genus_eq_zero_of_divisor_degree_eq_one` cannot be
dropped. -/
theorem not_exists_divisor_degree_eq_one_of_sq_add_sq_add_one_eq_zero
    (hk : ∀ a b : k, a ^ 2 + b ^ 2 + 1 ≠ 0) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : algebraMap (RatFunc k) F RatFunc.X ^ 2 + y ^ 2 + 1 = 0) :
    ¬ ∃ D : Divisor k F, Divisor.degree D = 1 := fun hD ↦ by
  have : NeZero (2 : k) := ⟨fun h ↦ hk 1 0 (by linear_combination h)⟩
  have hC := isConicFunctionField_of_sq_add_sq_add_one_eq_zero hgen hy
  obtain ⟨P, hP⟩ := exists_place_degree_eq_one_of_genus_eq_zero_of_divisor_degree_eq_one
    hC.isFunctionField (hC.genus_eq_zero (by simp) (by simp)) hD
  exact Place.degree_ne_one_of_sq_add_sq_add_one_eq_zero hk hy P hP

end Conic

end TauCeti

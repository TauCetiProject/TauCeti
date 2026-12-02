/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.KloostermanSum.Basic
public import TauCeti.NumberTheory.AddCharacter.Binary
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.NumberTheory.MulChar.Basic

/-!
# Binary Kloosterman sums and elliptic curves

Over a finite field of characteristic two, the curve `Y² + XY = X³ + cX` has
`q + 1 + K(1; 1, c)` rational points for the canonical additive character. For each unit
`X`, dividing by `X²` gives an Artin–Schreier equation in `Y / X`. The fiber at zero
and the point at infinity contribute one point each. Hasse's bound and the description of
all nontrivial additive characters as shifts give Weil's bound for untwisted binary sums.
Translating `Y` by `c` gives the classical model with right-hand side `X³ + c²`.

## References

* G. Lachaud and J. Wolfmann, *The weights of the orthogonals of the extended quadratic binary
  Goppa codes*, IEEE Trans. Inform. Theory 36 (1990), 686–692.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS, 2004, §11.7.
-/

public section

namespace TauCeti

/-- The Weierstrass model `Y² + XY = X³ + cX` for binary Kloosterman sums. -/
@[expose, simps] def binaryKloostermanCurve {R : Type*} [Zero R] [One R] (c : R) :
    WeierstrassCurve R :=
  ⟨1, 0, 0, c, 0⟩

variable {R : Type*} [CommRing R]

@[simp] theorem binaryKloostermanCurve_equation (c x y : R) :
    (binaryKloostermanCurve c).toAffine.Equation x y ↔ y ^ 2 + x * y = x ^ 3 + c * x := by
  simp [WeierstrassCurve.Affine.equation_iff, binaryKloostermanCurve]

variable [CharP R 2]

/-- The discriminant of the binary model is the square of its parameter. -/
@[simp] theorem binaryKloostermanCurve_Δ (c : R) :
    (binaryKloostermanCurve c).Δ = c ^ 2 := by
  have h₂ : (2 : R) = 0 := CharP.cast_eq_zero R 2
  simp [binaryKloostermanCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, h₂]

/-- In characteristic two the binary model is elliptic exactly when its parameter is a unit. -/
@[simp] theorem binaryKloostermanCurve_isElliptic_iff (c : R) :
    (binaryKloostermanCurve c).IsElliptic ↔ IsUnit c := by
  simp [WeierstrassCurve.isElliptic_iff]

variable {F : Type*} [Field F] [Finite F] [CharP F 2]

private theorem card_binaryKloostermanCurve_fiber (c x : F) :
    (Nat.card {y : F // (binaryKloostermanCurve c).toAffine.Equation x y} : ℂ) =
      1 + (1 : MulChar F ℂ) x * FiniteField.stdAddChar F (x + c * x⁻¹) := by
  classical
  by_cases hx : x = 0
  · subst x
    simp [MulChar.map_nonunit (1 : MulChar F ℂ) (not_isUnit_zero)]
  · let e := (Equiv.mulLeft₀ x hx).subtypeEquiv
        (p := fun t : F ↦ t ^ 2 + t = x + c * x⁻¹)
        (q := fun y : F ↦ (binaryKloostermanCurve c).toAffine.Equation x y) fun t ↦ by
      rw [binaryKloostermanCurve_equation]
      -- On the unit fiber the coordinate substitution is Y = x t.
      change _ ↔ (x * t) ^ 2 + x * (x * t) = x ^ 3 + c * x
      field_simp
    rw [← Nat.card_congr e, FiniteField.natCard_sq_add_self_eq_one_add_stdAddChar,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr hx), one_mul]

/-- The binary Kloosterman sum at `(1,c)` is the negative Frobenius trace of its curve. -/
theorem kloostermanSum_one_stdAddChar_eq_neg_binaryKloostermanCurve_frobeniusTrace (c : F) :
    kloostermanSum 1 (FiniteField.stdAddChar F) 1 c =
      -((binaryKloostermanCurve c).frobeniusTrace : ℂ) := by
  classical
  let := Fintype.ofFinite F
  have hcard : (Nat.card {p : F × F // (binaryKloostermanCurve c).toAffine.Equation p.1 p.2} : ℂ) =
      Nat.card F + kloostermanSum 1 (FiniteField.stdAddChar F) 1 c := by
    rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype _), Nat.card_sigma]
    push_cast
    simp_rw [card_binaryKloostermanCurve_fiber]
    rw [Finset.sum_add_distrib, MulChar.sum_mul_eq_sum_units, kloostermanSum_def,
      Nat.card_eq_fintype_card]
    simp
  rw [WeierstrassCurve.frobeniusTrace_def, WeierstrassCurve.pointCount_def]
  push_cast
  linear_combination -hcard

private theorem norm_kloostermanSum_one_le_of_ne_zero_left {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {a : F} (ha : a ≠ 0) (b : F) :
    ‖kloostermanSum 1 ψ a b‖ ≤ 2 * Real.sqrt (Nat.card F) := by
  classical
  let := Fintype.ofFinite F
  obtain ⟨u, ⟨hu, rfl⟩, _⟩ := FiniteField.existsUnique_ne_zero_mulShift_stdAddChar_eq hψ
  have hshift : kloostermanSum 1 ((FiniteField.stdAddChar F).mulShift u) a b =
      kloostermanSum 1 (FiniteField.stdAddChar F) (u * a) (u * b) := by
    simp only [kloostermanSum_def, AddChar.mulShift_apply, mul_add, mul_assoc]
  rw [hshift, ← Units.val_mk0 (mul_ne_zero hu ha),
    kloostermanSum_unit_left, inv_one, MulChar.one_apply_coe, one_mul,
    kloostermanSum_one_stdAddChar_eq_neg_binaryKloostermanCurve_frobeniusTrace,
    norm_neg, Complex.norm_intCast, Units.val_mk0]
  set W := binaryKloostermanCurve ((u * a) * (u * b))
  have h : (W.frobeniusTrace : ℝ) ^ 2 ≤ 4 * (Nat.card F : ℝ) := by
    exact_mod_cast W.frobeniusTrace_sq_le_four_mul_card
  have hq : (0 : ℝ) ≤ Nat.card F := by positivity
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  simpa only [sq_abs, mul_pow, Real.sq_sqrt hq, show (2 : ℝ) ^ 2 = 4 by norm_num] using h

/-- Weil's bound for the untwisted Kloosterman sum over a binary field, including the cases
where one frequency vanishes. -/
theorem norm_kloostermanSum_one_le_of_char_two {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) :
    ‖kloostermanSum 1 ψ a b‖ ≤ 2 * Real.sqrt (Nat.card F) := by
  rcases hab with ha | hb
  · exact norm_kloostermanSum_one_le_of_ne_zero_left hψ ha b
  · rw [← kloostermanSum_inv_comm, inv_one]
    exact norm_kloostermanSum_one_le_of_ne_zero_left hψ hb a

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.Finite.PowBijective
import Mathlib.Tactic.NormNum

/-!
# Point counts for `y² = x³ + D`

Over a finite field of cardinality `q ≡ 2 (mod 3)`, cubing is a bijection.
Each `y` coordinate determines one affine point. The projective model has one additional point
at infinity. When `D` and `2` are nonzero, the model is elliptic and its zero trace gives
supersingularity. Over `𝔽_p` with `p ≡ 2 (mod 3)` and `p > 3`, this gives a supersingular
elliptic curve with `j = 0`.

## Main results

* `WeierstrassCurve.card_equation_shortCurve_zero_eq_card_of_card_mod_three_eq_two`: the affine
  count is `q`.
* `WeierstrassCurve.pointCount_shortCurve_zero_eq_card_add_one_of_card_mod_three_eq_two`: the
  projective count is `q + 1`.
* `WeierstrassCurve.frobeniusTrace_shortCurve_zero_eq_zero_of_card_mod_three_eq_two`: the trace
  is zero.
* `WeierstrassCurve.isSupersingular_shortCurve_zero_of_card_mod_three_eq_two`: supersingularity.

## References

* J. Silverman, *The Arithmetic of Elliptic Curves*, V.4.1(a), for the trace criterion.
-/

public section

namespace WeierstrassCurve

variable {F : Type*} [Field F]

/-- Over a field of cardinality two modulo three, `y² = x³ + D` has `Nat.card F` affine points. -/
theorem card_equation_shortCurve_zero_eq_card_of_card_mod_three_eq_two (D : F)
    (hq : Nat.card F % 3 = 2) :
    Nat.card {pt : F × F // (shortCurve 0 D).toAffine.Equation pt.fst pt.snd} =
      Nat.card F := by
  have heq (x y : F) : (shortCurve 0 D).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + D := by
    simp only [shortCurve_equation_iff, zero_mul, add_zero]
  have hcube := TauCeti.FiniteField.pow_three_bijective_of_card_mod_three_eq_two hq
  refine Nat.card_congr (Equiv.ofBijective
    (fun pt : {pt : F × F // (shortCurve 0 D).toAffine.Equation pt.fst pt.snd} ↦ pt.val.snd) ?_)
  constructor
  · rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ h
    have hy : y₁ = y₂ := h
    subst y₂
    have hx₁ := eq_sub_iff_add_eq.mpr ((heq x₁ y₁).mp h₁).symm
    have hx₂ := eq_sub_iff_add_eq.mpr ((heq x₂ y₁).mp h₂).symm
    have hx : x₁ = x₂ := hcube.injective (hx₁.trans hx₂.symm)
    subst x₂
    rfl
  · intro y
    obtain ⟨x, hx⟩ := hcube.surjective (y ^ 2 - D)
    have hx' : x ^ 3 = y ^ 2 - D := hx
    refine ⟨⟨(x, y), (heq x y).mpr ?_⟩, rfl⟩
    rw [hx', sub_add_cancel]

/-- Over a field of cardinality `q ≡ 2 (mod 3)`, `y² = x³ + D` has `q + 1` projective points. -/
theorem pointCount_shortCurve_zero_eq_card_add_one_of_card_mod_three_eq_two (D : F)
    (hq : Nat.card F % 3 = 2) :
    (shortCurve 0 D).pointCount = Nat.card F + 1 := by
  rw [pointCount_def, card_equation_shortCurve_zero_eq_card_of_card_mod_three_eq_two D hq]

/-- Over a field of size `q ≡ 2 (mod 3)`, `y² = x³ + D` has Frobenius trace zero. -/
theorem frobeniusTrace_shortCurve_zero_eq_zero_of_card_mod_three_eq_two [Finite F] (D : F)
    (hq : Nat.card F % 3 = 2) :
    (shortCurve 0 D).frobeniusTrace = 0 := by
  rw [frobeniusTrace_def, pointCount_shortCurve_zero_eq_card_add_one_of_card_mod_three_eq_two D hq,
    Nat.cast_add_one, sub_self]

/-- If the field cardinality is two modulo three and `D` and `2` are nonzero, then `y² = x³ + D`
is supersingular. It has no nonzero point killed by the characteristic over an algebraic
closure. -/
theorem isSupersingular_shortCurve_zero_of_card_mod_three_eq_two (D : F) (hD : D ≠ 0)
    (h₂ : (2 : F) ≠ 0) (hq : Nat.card F % 3 = 2) (p : ℕ) [ExpChar F p] :
    (shortCurve 0 D).IsSupersingular p := by
  let : Finite F := Nat.finite_of_card_ne_zero (by omega)
  let : NeZero (2 : F) := ⟨h₂⟩
  let : NeZero (3 : F) := ⟨TauCeti.FiniteField.three_ne_zero_of_card_mod_three_eq_two hq⟩
  let : (shortCurve (0 : F) D).IsElliptic := isElliptic_shortCurve_zero hD
  apply (isSupersingular_iff_dvd_frobeniusTrace p (shortCurve 0 D)).mpr
  rw [frobeniusTrace_shortCurve_zero_eq_zero_of_card_mod_three_eq_two D hq]
  exact dvd_zero _

end WeierstrassCurve

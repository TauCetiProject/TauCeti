/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum

/-!
# Point counts for `y² = x³ + D`

Over a finite field of cardinality `q ≡ 2 (mod 3)`, cubing is a bijection.
Each ordinate therefore determines one affine point. The projective model has one
additional point at infinity. In characteristic different from two, a nonzero `D`
makes the model elliptic, and the zero trace gives supersingularity.

## Main results

* `WeierstrassCurve.card_affine_shortCurve_zero_of_card_mod_three`: the affine count is `q`.
* `WeierstrassCurve.pointCount_shortCurve_zero_of_card_mod_three`: the projective count is `q + 1`.
* `WeierstrassCurve.frobeniusTrace_shortCurve_zero_of_card_mod_three`: the trace is zero.
* `WeierstrassCurve.isSupersingular_shortCurve_zero_of_card_mod_three`: the elliptic model is
  supersingular.

## References

* J. Silverman, *The Arithmetic of Elliptic Curves*, V.4.1(a), for the trace criterion.
-/

public section

namespace WeierstrassCurve

variable {F : Type*} [Field F] [Finite F]

/-- If the field cardinality is two modulo three, each ordinate gives one affine solution. -/
theorem card_affine_shortCurve_zero_of_card_mod_three (D : F)
    (hq : Nat.card F % 3 = 2) :
    Nat.card {pt : F × F // (shortCurve 0 D).toAffine.Equation pt.1 pt.2} = Nat.card F := by
  let : Fintype F := Fintype.ofFinite F
  let q := Fintype.card F
  let n := 2 * (q / 3) + 1
  have hq' : q % 3 = 2 := by
    simpa only [q, Nat.card_eq_fintype_card] using hq
  have hn : 3 * n = (q - 1) * 2 + 1 := by
    dsimp only [n]
    omega
  have hinv (x : F) : x ^ (3 * n) = x := by
    by_cases hx : x = 0
    · subst x
      exact zero_pow (by omega)
    · rw [hn, pow_add, pow_mul, FiniteField.pow_card_sub_one_eq_one x hx,
        one_pow, pow_one, one_mul]
  have heq (x y : F) :
      (shortCurve 0 D).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + D := by
    simpa only [zero_mul, add_zero] using shortCurve_equation_iff (0 : F) D x y
  let e : {pt : F × F // (shortCurve 0 D).toAffine.Equation pt.1 pt.2} ≃ F :=
    { toFun := fun pt ↦ pt.val.2
      invFun := fun y ↦ by
        refine ⟨((y ^ 2 - D) ^ n, y), (heq _ _).mpr ?_⟩
        change y ^ 2 = ((y ^ 2 - D) ^ n) ^ 3 + D
        symm
        apply eq_sub_iff_add_eq.mp
        rw [← pow_mul', hinv]
      left_inv := by
        rintro ⟨⟨x, y⟩, h⟩
        have hx : x ^ 3 = y ^ 2 - D := eq_sub_iff_add_eq.mpr ((heq x y).mp h).symm
        apply Subtype.ext
        change ((y ^ 2 - D) ^ n, y) = (x, y)
        rw [← hx, ← pow_mul, hinv]
      right_inv := fun _ ↦ (rfl) }
  exact Nat.card_congr e

/-- The projective count includes one point at infinity in addition to the affine solutions. -/
theorem pointCount_shortCurve_zero_of_card_mod_three (D : F) (hq : Nat.card F % 3 = 2) :
    (shortCurve 0 D).pointCount = Nat.card F + 1 := by
  rw [pointCount_def, card_affine_shortCurve_zero_of_card_mod_three D hq]

/-- The field cardinality plus one minus the projective point count is zero. -/
theorem frobeniusTrace_shortCurve_zero_of_card_mod_three (D : F) (hq : Nat.card F % 3 = 2) :
    (shortCurve 0 D).frobeniusTrace = 0 := by
  rw [frobeniusTrace_def, pointCount_shortCurve_zero_of_card_mod_three D hq,
    Nat.cast_add_one, sub_self]

/-- In characteristic different from two, the model with nonzero `D` is supersingular:
it has no nonzero point killed by the characteristic over an algebraic closure. -/
theorem isSupersingular_shortCurve_zero_of_card_mod_three (D : F) (hD : D ≠ 0)
    (h₂ : (2 : F) ≠ 0) (hq : Nat.card F % 3 = 2) (p : ℕ) [ExpChar F p] :
    (shortCurve 0 D).IsSupersingular p := by
  let : Fintype F := Fintype.ofFinite F
  let : NeZero (2 : F) := ⟨h₂⟩
  have hq' : Fintype.card F % 3 = 2 := by
    simpa only [Nat.card_eq_fintype_card] using hq
  have hcard : Fintype.card F = 3 * (Fintype.card F / 3) + 2 := by omega
  have h₃ : (3 : F) ≠ 0 := by
    intro h
    have hc := Nat.cast_card_eq_zero F
    rw [hcard] at hc
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h, zero_mul, zero_add] at hc
    exact h₂ hc
  have : (shortCurve (0 : F) D).IsElliptic := by
    apply (isElliptic_iff_of_isShortNF (shortCurve (0 : F) D)).mpr
    rw [shortCurve_a₄, shortCurve_a₆, zero_pow (show (3 : ℕ) ≠ 0 by omega),
      mul_zero, zero_add, show (27 : F) = (3 : F) ^ 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero 3 h₃) (pow_ne_zero 2 hD)
  apply (isSupersingular_iff_dvd_frobeniusTrace p (shortCurve 0 D)).mpr
  rw [frobeniusTrace_shortCurve_zero_of_card_mod_three D hq]
  exact dvd_zero _

end WeierstrassCurve

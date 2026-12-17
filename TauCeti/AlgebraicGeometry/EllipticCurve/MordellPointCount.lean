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
Each `y` coordinate determines one affine point. The projective model has one additional point
at infinity. When `D` and `2` are nonzero, the model is elliptic and its zero trace gives
supersingularity. The prime-field case supplies the `j = 0` supersingular example for the
Layer 3 supersingular-invariant count when `p ≡ 2 (mod 3)` and `p > 3`.

## Main results

* `FiniteField.pow_three_bijective_of_card_mod_three_eq_two`: cubing is bijective.
* `FiniteField.three_ne_zero_of_card_mod_three_eq_two`: the characteristic differs from three.
* `WeierstrassCurve.card_equation_shortCurve_zero_of_card_mod_three_eq_two` counts affine points.
* `WeierstrassCurve.pointCount_shortCurve_zero_of_card_mod_three_eq_two`: the count is `q + 1`.
* `WeierstrassCurve.frobeniusTrace_shortCurve_zero_of_card_mod_three_eq_two`: the trace is zero.
* `WeierstrassCurve.isSupersingular_shortCurve_zero_of_card_mod_three_eq_two`: the elliptic
  model is supersingular.

## References

* J. Silverman, *The Arithmetic of Elliptic Curves*, V.4.1(a), for the trace criterion.
-/

public section

namespace FiniteField

variable {F : Type*} [Field F]

/-- Cubing is a bijection when the field cardinality is two modulo three. -/
theorem pow_three_bijective_of_card_mod_three_eq_two (hq : Nat.card F % 3 = 2) :
    Function.Bijective (fun x : F ↦ x ^ 3) := by
  let : Finite F := Nat.finite_of_card_ne_zero (by omega)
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
  constructor
  · intro x y h
    simpa only [← pow_mul, hinv] using congrArg (fun z : F ↦ z ^ n) h
  · intro y
    exact ⟨y ^ n, (pow_mul' y 3 n).symm.trans (hinv y)⟩

/-- A field whose cardinality is two modulo three has characteristic different from three. -/
theorem three_ne_zero_of_card_mod_three_eq_two (hq : Nat.card F % 3 = 2) :
    (3 : F) ≠ 0 := by
  let : Finite F := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype F := Fintype.ofFinite F
  have hq' : Fintype.card F % 3 = 2 := by
    simpa only [Nat.card_eq_fintype_card] using hq
  have hcard : Fintype.card F = 3 * (Fintype.card F / 3) + 2 := by omega
  intro h
  have hc := Nat.cast_card_eq_zero F
  rw [hcard, Nat.cast_add, Nat.cast_mul] at hc
  have htwo : (2 : F) = 0 := by
    simpa only [Nat.cast_ofNat, h, zero_mul, zero_add] using hc
  have h32 : (3 : F) = 2 + 1 := by norm_num
  rw [h, htwo, zero_add] at h32
  exact zero_ne_one h32

end FiniteField

namespace WeierstrassCurve

variable {F : Type*} [Field F]

/-- Over a field of cardinality two modulo three, `y² = x³ + D` has `Nat.card F` affine points. -/
theorem card_equation_shortCurve_zero_of_card_mod_three_eq_two (D : F)
    (hq : Nat.card F % 3 = 2) :
    Nat.card {pt : F × F // (shortCurve 0 D).toAffine.Equation pt.fst pt.snd} =
      Nat.card F := by
  have heq (x y : F) : (shortCurve 0 D).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + D := by
    simp only [shortCurve_equation_iff, zero_mul, add_zero]
  have hcube := FiniteField.pow_three_bijective_of_card_mod_three_eq_two hq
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
theorem pointCount_shortCurve_zero_of_card_mod_three_eq_two (D : F) (hq : Nat.card F % 3 = 2) :
    (shortCurve 0 D).pointCount = Nat.card F + 1 := by
  rw [pointCount_def, card_equation_shortCurve_zero_of_card_mod_three_eq_two D hq]

/-- Over a field of size `q ≡ 2 (mod 3)`, `y² = x³ + D` has Frobenius trace zero. -/
theorem frobeniusTrace_shortCurve_zero_of_card_mod_three_eq_two [Finite F] (D : F)
    (hq : Nat.card F % 3 = 2) :
    (shortCurve 0 D).frobeniusTrace = 0 := by
  rw [frobeniusTrace_def, pointCount_shortCurve_zero_of_card_mod_three_eq_two D hq,
    Nat.cast_add_one, sub_self]

/-- If the field cardinality is two modulo three and `D` and `2` are nonzero, then `y² = x³ + D`
is supersingular. It has no nonzero point killed by the characteristic over an algebraic
closure. -/
theorem isSupersingular_shortCurve_zero_of_card_mod_three_eq_two (D : F) (hD : D ≠ 0)
    (h₂ : (2 : F) ≠ 0) (hq : Nat.card F % 3 = 2) (p : ℕ) [ExpChar F p] :
    (shortCurve 0 D).IsSupersingular p := by
  let : Finite F := Nat.finite_of_card_ne_zero (by omega)
  let : NeZero (2 : F) := ⟨h₂⟩
  let : NeZero (3 : F) := ⟨FiniteField.three_ne_zero_of_card_mod_three_eq_two hq⟩
  let : (shortCurve (0 : F) D).IsElliptic := isElliptic_shortCurve_zero hD
  apply (isSupersingular_iff_dvd_frobeniusTrace p (shortCurve 0 D)).mpr
  rw [frobeniusTrace_shortCurve_zero_of_card_mod_three_eq_two D hq]
  exact dvd_zero _

end WeierstrassCurve

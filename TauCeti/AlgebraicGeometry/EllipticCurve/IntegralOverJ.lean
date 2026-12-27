/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.LevelThreeNormalForm
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateNormalForm
import Mathlib.Tactic.ComputeDegree

/-!
# Level structures are integral over the `j`-invariant

The parameter of a universal elliptic curve with level structure satisfies a monic equation over the
`j`-invariant once the level is invertible. This file proves this for the two universal curves with
an explicit equation: the level-three normal form `Y² + 3μXY + (μ³ - 1)Y = X³`, which carries a
basis of the `3`-torsion, when `3` is invertible, and the Tate normal form
`Y² + XY + bY = X³ + bX²`, which carries a point of order `4`, when `2` is invertible.

Both equations come from the relation `c₄³ = jΔ`, in which `c₄` and `Δ` are polynomials in the
parameter. For the level-three normal form the degree of `c₄³` exceeds that of `Δ` and its leading
coefficient is a power of `3`, so that `μ` is integral. Moreover `c₄³` and `Δ` generate the unit
ideal, so `Δ⁻¹` is a polynomial in `μ` and `j`, and it is integral too. For the Tate normal form the
relation becomes the monic equation `(β² - 16β + 16)³ = j(β² - 16β)` for `β = b⁻¹`, and both `Δ⁻¹`
and `4096b` are polynomials in `β` and `j`. Geometrically: a curve with such a level structure and
integral `j`-invariant has good reduction.

## Main results

* `WeierstrassCurve.c₄_pow_three_eq_j_mul_Δ`: the relation `c₄³ = jΔ`.
* `WeierstrassCurve.isIntegral_of_isIntegral_levelThreeNormalForm_j`,
  `WeierstrassCurve.isIntegral_levelThreeNormalForm_inv_Δ'`: the parameter and the inverse
  discriminant of a level-three normal form are integral over the `j`-invariant.
* `WeierstrassCurve.isIntegral_of_isIntegral_tateNormalForm_one_j`,
  `WeierstrassCurve.isIntegral_tateNormalForm_one_inv_Δ'`: the same for the Tate normal form with a
  point of order `4`.
* `WeierstrassCurve.UniversalLevelThree.isIntegral_of_isIntegral_j`,
  `WeierstrassCurve.UniversalGammaOneFour.isIntegral_of_isIntegral_j`: hence so are the coordinate
  rings of the two universal curves.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 2.2.10 (the level-three normal form) and 8.2.
-/

public section

namespace WeierstrassCurve

open Polynomial

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]

/-- The relation `c₄³ = jΔ` defining the `j`-invariant of an elliptic Weierstrass curve. -/
theorem c₄_pow_three_eq_j_mul_Δ (W : WeierstrassCurve S) [W.IsElliptic] :
    W.c₄ ^ 3 = W.j * W.Δ := by
  rw [j, ← W.coe_Δ']
  linear_combination (- W.c₄ ^ 3) * W.Δ'.inv_mul

/-! ### The two normal forms -/

section LevelThree

variable {μ : S} [(levelThreeNormalForm μ).IsElliptic]

/-- The parameter `μ` of an elliptic level-three normal form is integral over a ring `A` in which
`3` is a unit as soon as the `j`-invariant is: it is a root of the monic polynomial
`X³(X³ + 8)³ - (j/27)(X³ - 1)³`. -/
theorem isIntegral_of_isIntegral_levelThreeNormalForm_j (h3 : IsUnit (3 : A))
    (hj : IsIntegral A (levelThreeNormalForm μ).j) : IsIntegral A μ := by
  obtain ⟨w, hw⟩ := h3.exists_left_inv
  have hw' : algebraMap A S w * 3 = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using congrArg (algebraMap A S) hw
  have h := (levelThreeNormalForm μ).c₄_pow_three_eq_j_mul_Δ
  rw [levelThreeNormalForm_c₄, levelThreeNormalForm_Δ] at h
  let v : integralClosure A S := ⟨algebraMap A S w ^ 3 * (levelThreeNormalForm μ).j,
    (isIntegral_algebraMap.pow 3).mul hj⟩
  have hv : μ ^ 3 * (μ ^ 3 + 8) ^ 3 = v * (μ ^ 3 - 1) ^ 3 := by
    have h9 : (algebraMap A S w * 3) ^ 6 = 1 := by rw [hw', one_pow]
    have h3 : (algebraMap A S w * 3) ^ 3 = 1 := by rw [hw', one_pow]
    simp only [v]
    linear_combination algebraMap A S w ^ 6 * h - μ ^ 3 * (μ ^ 3 + 8) ^ 3 * h9 +
      algebraMap A S w ^ 3 * (levelThreeNormalForm μ).j * (μ ^ 3 - 1) ^ 3 * h3
  refine isIntegral_trans (A := integralClosure A S) μ
    ⟨X ^ 3 * (X ^ 3 + 8) ^ 3 - C v * (X ^ 3 - 1) ^ 3, ?_, ?_⟩
  · monicity!
  · simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_add, eval₂_X, eval₂_ofNat, eval₂_one, eval₂_C]
    exact sub_eq_zero.mpr hv

/-- The inverse of the discriminant of an elliptic level-three normal form is integral over a ring
`A` in which `3` is a unit as soon as the `j`-invariant is. With `a = μ³ - 1`, the relation
`c₄³ = jΔ` reads `729(a + 1)(a + 9)³ = 27ja³`, which exhibits `a⁻¹` as a polynomial in `a`, `j` and
`1/3`; and `Δ = 27a³`. -/
theorem isIntegral_levelThreeNormalForm_inv_Δ' (h3 : IsUnit (3 : A))
    (hj : IsIntegral A (levelThreeNormalForm μ).j) :
    IsIntegral A (↑(levelThreeNormalForm μ).Δ'⁻¹ : S) := by
  obtain ⟨w, hw⟩ := h3.exists_left_inv
  have hw' : algebraMap A S w * 3 = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using congrArg (algebraMap A S) hw
  have h := (levelThreeNormalForm μ).c₄_pow_three_eq_j_mul_Δ
  have hΔ := (levelThreeNormalForm μ).Δ'.inv_mul
  rw [coe_Δ', levelThreeNormalForm_Δ] at hΔ
  rw [levelThreeNormalForm_c₄, levelThreeNormalForm_Δ] at h
  set d : S := ↑(levelThreeNormalForm μ).Δ'⁻¹
  -- the inverse of `a = μ³ - 1`, as a polynomial in `μ`, `j` and `1/3`
  let j' : integralClosure A S := ⟨_, hj⟩
  let a : integralClosure A S :=
    ⟨μ, isIntegral_of_isIntegral_levelThreeNormalForm_j h3 hj⟩ ^ 3 - 1
  let z := algebraMap A (integralClosure A S) w
  let e := z ^ 12 * (27 * j' * a ^ 2 - 729 * (a ^ 3 + 28 * a ^ 2 + 270 * a + 972))
  have he : 27 * (μ ^ 3 - 1) ^ 2 * d = (integralClosure A S).val e := by
    have h12 : (algebraMap A S w * 3) ^ 12 = 1 := by rw [hw', one_pow]
    simp only [e, a, j', z, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      AlgHom.commutes, Subalgebra.coe_val]
    linear_combination (- 27 * (μ ^ 3 - 1) ^ 2 * d) * h12 +
      algebraMap A S w ^ 12 * 27 * (μ ^ 3 - 1) ^ 2 * d * h +
      algebraMap A S w ^ 12 * (27 * (levelThreeNormalForm μ).j * (μ ^ 3 - 1) ^ 2 -
        729 * ((μ ^ 3 - 1) ^ 3 + 28 * (μ ^ 3 - 1) ^ 2 + 270 * (μ ^ 3 - 1) + 972)) * hΔ
  have hd : d = (integralClosure A S).val (z ^ 3 * e ^ 3) := by
    have h3 : (algebraMap A S w * 3) ^ 3 = 1 := by rw [hw', one_pow]
    rw [map_mul, map_pow, map_pow, ← he, AlgHom.commutes]
    linear_combination (-d) * h3 -
      algebraMap A S w ^ 3 * 27 * d * (27 * (μ ^ 3 - 1) ^ 3 * d + 1) * hΔ
  rw [hd]
  exact (z ^ 3 * e ^ 3).property

end LevelThree

section Tate

variable {b : S} [(tateNormalForm 1 b).IsElliptic]

/-- The parameter `b` of an elliptic Tate normal form `Y² + XY + bY = X³ + bX²` is a unit, and its
inverse `β` satisfies the monic equation `(β² - 16β + 16)³ = j(β² - 16β)` over the
`j`-invariant. -/
private theorem exists_mul_eq_one_and_pow_three_eq (b : S) [(tateNormalForm 1 b).IsElliptic] :
    ∃ β : S, b * β = 1 ∧
      (β ^ 2 - 16 * β + 16) ^ 3 = (tateNormalForm 1 b).j * (β ^ 2 - 16 * β) := by
  have h := (tateNormalForm 1 b).c₄_pow_three_eq_j_mul_Δ
  have hΔ := (tateNormalForm 1 b).Δ'.inv_mul
  rw [coe_Δ', tateNormalForm_one_Δ] at hΔ
  rw [tateNormalForm_one_c₄, tateNormalForm_one_Δ] at h
  have hb : IsUnit b := .of_mul_eq_one
    (b ^ 3 * (1 - 16 * b) * ↑(tateNormalForm 1 b).Δ'⁻¹) (by linear_combination hΔ)
  obtain ⟨β, hβ⟩ := hb.exists_right_inv
  refine ⟨β, hβ, (hb.pow 6).mul_left_cancel ?_⟩
  have e₁ : b ^ 2 * (β ^ 2 - 16 * β + 16) = 16 * b ^ 2 - 16 * b + 1 := by
    linear_combination (b * β + 1 - 16 * b) * hβ
  have e₂ : b ^ 2 * (β ^ 2 - 16 * β) = 1 - 16 * b := by
    linear_combination (b * β + 1 - 16 * b) * hβ
  calc b ^ 6 * (β ^ 2 - 16 * β + 16) ^ 3 = (b ^ 2 * (β ^ 2 - 16 * β + 16)) ^ 3 := by ring
    _ = (tateNormalForm 1 b).j * (b ^ 4 * (b ^ 2 * (β ^ 2 - 16 * β))) := by rw [e₁, e₂, h]
    _ = b ^ 6 * ((tateNormalForm 1 b).j * (β ^ 2 - 16 * β)) := by ring

/-- An element `β` with `(β² - 16β + 16)³ = j(β² - 16β)` is integral over every ring over which `j`
is. -/
private theorem isIntegral_of_pow_three_eq {j β : S} (hj : IsIntegral A j)
    (h : (β ^ 2 - 16 * β + 16) ^ 3 = j * (β ^ 2 - 16 * β)) : IsIntegral A β := by
  let v : integralClosure A S := ⟨j, hj⟩
  refine isIntegral_trans (A := integralClosure A S) β
    ⟨(X ^ 2 - 16 * X + 16) ^ 3 - C v * (X ^ 2 - 16 * X), by monicity!, ?_⟩
  simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_add, eval₂_X, eval₂_ofNat, eval₂_C]
  exact sub_eq_zero.mpr h

/-- The inverse of the discriminant of an elliptic Tate normal form `Y² + XY + bY = X³ + bX²` is
integral over every ring `A` over which the `j`-invariant is: it is a polynomial with integral
coefficients in `b⁻¹` and `j`. The number `2` need not be a unit of `A`. -/
theorem isIntegral_tateNormalForm_one_inv_Δ' (hj : IsIntegral A (tateNormalForm 1 b).j) :
    IsIntegral A (↑(tateNormalForm 1 b).Δ'⁻¹ : S) := by
  obtain ⟨β, hβ, h⟩ := exists_mul_eq_one_and_pow_three_eq b
  let β' : integralClosure A S := ⟨β, isIntegral_of_pow_three_eq hj h⟩
  let j' : integralClosure A S := ⟨_, hj⟩
  let e := β' ^ 4 + 16 * β' ^ 3 + 256 * β' ^ 2 + 4096 * β' + 65536 +
    256 * β' * (j' - (β' ^ 2 - 16 * β') ^ 2 - 48 * (β' ^ 2 - 16 * β') - 768)
  have hd : (↑(tateNormalForm 1 b).Δ'⁻¹ : S) = (integralClosure A S).val e := by
    refine (Units.eq_inv_of_mul_eq_one_left ?_).symm
    -- `e` is `β⁵ / (β - 16)`, and `Δ = b⁴(1 - 16b)` is `b⁵(β - 16)`
    have he : (integralClosure A S).val e * (β - 16) = β ^ 5 := by
      simp only [e, β', j', map_add, map_sub, map_mul, map_pow, map_ofNat, Subalgebra.coe_val]
      linear_combination -256 * h
    calc ((tateNormalForm 1 b).Δ' : S) * (integralClosure A S).val e
        = b ^ 5 * ((integralClosure A S).val e * (β - 16)) := by
          rw [coe_Δ', tateNormalForm_one_Δ]
          linear_combination (-(integralClosure A S).val e * b ^ 4) * hβ
      _ = 1 := by rw [he, ← mul_pow, hβ, one_pow]
  rw [hd]
  exact e.property

/-- The parameter `b` of an elliptic Tate normal form `Y² + XY + bY = X³ + bX²` is integral over a
ring `A` in which `2` is a unit as soon as the `j`-invariant is: `4096b` is a polynomial with
integral coefficients in `b⁻¹` and `j`. -/
theorem isIntegral_of_isIntegral_tateNormalForm_one_j (h2 : IsUnit (2 : A))
    (hj : IsIntegral A (tateNormalForm 1 b).j) : IsIntegral A b := by
  obtain ⟨w, hw⟩ := h2.exists_left_inv
  have hw' : (algebraMap A S w * 2) ^ 12 = 1 := by
    rw [← map_ofNat (algebraMap A S), ← map_mul, hw, map_one, one_pow]
  obtain ⟨β, hβ, h⟩ := exists_mul_eq_one_and_pow_three_eq b
  let β' : integralClosure A S := ⟨β, isIntegral_of_pow_three_eq hj h⟩
  let j' : integralClosure A S := ⟨_, hj⟩
  let e := algebraMap A (integralClosure A S) w ^ 12 * ((β' - 16) *
    (j' - (β' ^ 2 - 16 * β') ^ 2 - 48 * (β' ^ 2 - 16 * β') - 768))
  have he : b = (integralClosure A S).val e := by
    simp only [e, β', j', map_sub, map_mul, map_pow, map_ofNat, AlgHom.commutes,
      Subalgebra.coe_val]
    linear_combination (-b) * hw' + b * algebraMap A S w ^ 12 * h +
      algebraMap A S w ^ 12 * (β - 16) * ((tateNormalForm 1 b).j - (β ^ 2 - 16 * β) ^ 2 -
        48 * (β ^ 2 - 16 * β) - 768) * hβ
  rw [he]
  exact e.property

end Tate

/-! ### The universal curves -/

/-- **The coordinate ring of `Y(3)` is integral over the `j`-line.** Let `φ` be a ring homomorphism
from `ℤ[1/3, ζ₃][μ, 1/(μ³ - 1)]` to an algebra over a ring `A` in which `3` is a unit. If `φ`
carries the `j`-invariant of the universal curve to an element integral over `A`, then its whole
image is integral over `A`. -/
theorem UniversalLevelThree.isIntegral_of_isIntegral_j (h3 : IsUnit (3 : A))
    (φ : UniversalLevelThree.Ring →+* S) (hj : IsIntegral A (φ UniversalLevelThree.curve.j))
    (t : UniversalLevelThree.Ring) : IsIntegral A (φ t) := by
  have hc : UniversalLevelThree.curve.map φ = levelThreeNormalForm (φ parameter) := by
    rw [curve_eq, map_levelThreeNormalForm]
  have : (levelThreeNormalForm (φ parameter)).IsElliptic := hc ▸ inferInstance
  rw [← map_j] at hj
  simp_rw [hc] at hj
  have hζ : φ rootOfUnity ^ 2 + φ rootOfUnity + 1 = 0 := by
    simpa using congrArg φ rootOfUnity_sq_add_rootOfUnity_add_one
  -- `φ` factors through the integral closure of `A` in `S`, by the universal property
  let μ' : integralClosure A S := ⟨_, isIntegral_of_isIntegral_levelThreeNormalForm_j h3 hj⟩
  let ζ' : integralClosure A S := ⟨φ rootOfUnity, X ^ 2 + X + 1, by monicity!, by simpa using hζ⟩
  have hμ : (integralClosure A S).val (levelThreeNormalForm μ').Δ =
      (levelThreeNormalForm (φ parameter)).Δ := by
    simp only [levelThreeNormalForm_Δ, map_mul, map_pow, map_sub, map_one, map_ofNat, μ',
      Subalgebra.coe_val]
  have hΔ : IsUnit (levelThreeNormalForm μ').Δ :=
    .of_mul_eq_one ⟨_, isIntegral_levelThreeNormalForm_inv_Δ' h3 hj⟩ <| Subtype.ext <|
      .trans (congrArg (· * _) hμ) (levelThreeNormalForm (φ parameter)).Δ'.mul_inv
  have hφ : φ = (integralClosure A S).val.toRingHom.comp
      (lift (μ := μ') (ζ := ζ') hΔ (Subtype.ext hζ)) := by
    ext <;> simp [μ', ζ']
  rw [hφ]
  exact Subtype.property _

/-- **The coordinate ring of `Y₁(4)` is integral over the `j`-line.** Let `φ` be a ring homomorphism
from `ℤ[B, (B(1 - 16B))⁻¹]` to an algebra over a ring `A` in which `2` is a unit. If `φ` carries the
`j`-invariant of the universal curve to an element integral over `A`, then its whole image is
integral over `A`. -/
theorem UniversalGammaOneFour.isIntegral_of_isIntegral_j (h2 : IsUnit (2 : A))
    (φ : UniversalGammaOneFour.Ring →+* S) (hj : IsIntegral A (φ UniversalGammaOneFour.curve.j))
    (t : UniversalGammaOneFour.Ring) : IsIntegral A (φ t) := by
  have hc : UniversalGammaOneFour.curve.map φ = tateNormalForm 1 (φ param) := by
    rw [curve_eq, map_tateNormalForm, map_one]
  have : (tateNormalForm 1 (φ param)).IsElliptic := hc ▸ inferInstance
  rw [← map_j] at hj
  simp_rw [hc] at hj
  let b' : integralClosure A S := ⟨_, isIntegral_of_isIntegral_tateNormalForm_one_j h2 hj⟩
  have hb : (integralClosure A S).val (tateNormalForm 1 b').Δ =
      (tateNormalForm 1 (φ param)).Δ := by
    simp only [tateNormalForm_one_Δ, map_mul, map_pow, map_sub, map_one, map_ofNat, b',
      Subalgebra.coe_val]
  have hΔ : IsUnit (tateNormalForm 1 b').Δ :=
    .of_mul_eq_one ⟨_, isIntegral_tateNormalForm_one_inv_Δ' hj⟩ <| Subtype.ext <|
      .trans (congrArg (· * _) hb) (tateNormalForm 1 (φ param)).Δ'.mul_inv
  have hφ : φ = (integralClosure A S).val.toRingHom.comp (lift hΔ) := by
    ext
    simp [b']
  rw [hφ]
  exact Subtype.property _

end WeierstrassCurve

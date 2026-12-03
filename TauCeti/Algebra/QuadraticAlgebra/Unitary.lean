/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Norm-one elements of quadratic algebras under a change of coefficients

The unitary elements of `QuadraticAlgebra R a b` are its elements of norm one
(`QuadraticAlgebra.norm_eq_one_iff_mem_unitary`), the `R`-points of the norm-one group of the
quadratic algebra. A ring homomorphism `f : R →+* S` carrying `a` and `b` to `a'` and `b'` maps
them coefficientwise to norm-one elements of `QuadraticAlgebra S a' b'`: the coefficientwise map
`QuadraticAlgebra.mapRingHom f a b` commutes with conjugation (`QuadraticAlgebra.mapRingHom_star`),
so it is a star monoid homomorphism, and `Unitary.map` restricts it to unitary elements. The
parameters `a'` and `b'` are carried with proofs of `f a = a'` and `f b = b'`, so that the map
applies to algebras whose parameters are, for instance, integers read in `R` and in `S`, where
`f (n : R)` is not syntactically `(n : S)`.

For injective `f`, such as the inclusion `ℤ_p → ℚ_p` or `ℚ → ℚ_p`, the map is injective, and a
norm-one element over `S` comes from `R` exactly when its two coordinates lie in the range of `f`.

## Main definitions

* `QuadraticAlgebra.unitsOmega`: the coordinate generator as a unit when the constant
  parameter is `-1`.
* `QuadraticAlgebra.unitaryMap`: the coefficientwise map on norm-one elements.

## Main results

* `QuadraticAlgebra.val_unitsOmega` and `QuadraticAlgebra.coe_inv_unitsOmega`: the values of the
  coordinate generator and its inverse.
* `QuadraticAlgebra.unitsOmega_zero_sq` and `QuadraticAlgebra.unitsOmega_one_pow_three`: the
  square and cube formulas for the Gaussian and Eisenstein parameters.
* `QuadraticAlgebra.unitaryMap_injective`: the map is injective for injective `f`.
* `QuadraticAlgebra.mem_range_unitaryMap_iff`: for injective `f`, its range consists of the
  norm-one elements whose coordinates lie in the range of `f`.
-/

public section

namespace QuadraticAlgebra

/-- The coordinate generator `ω` of `QuadraticAlgebra R (-1) b` as a unit. -/
def unitsOmega {R : Type*} [CommRing R] (b : R) : (QuadraticAlgebra R (-1) b)ˣ :=
  Unitary.toUnits ⟨ω, mem_unitary (by simp [norm_def])⟩

/-- The underlying element of `unitsOmega b` is the coordinate generator `ω`. -/
@[simp] theorem val_unitsOmega {R : Type*} [CommRing R] (b : R) :
    (↑(unitsOmega b) : QuadraticAlgebra R (-1) b) = ω := by
  rw [unitsOmega, Unitary.val_toUnits_apply]

/-- The inverse of `unitsOmega b` has underlying element `star ω`. -/
@[simp] theorem coe_inv_unitsOmega {R : Type*} [CommRing R] (b : R) :
    (↑(unitsOmega b)⁻¹ : QuadraticAlgebra R (-1) b) = star ω := by
  rw [unitsOmega, Unitary.val_inv_toUnits_apply, ← Unitary.star_eq_inv, Unitary.coe_star]

/-- The square of the coordinate generator as a unit for parameters `-1` and `0` is `-1`. -/
@[simp] theorem unitsOmega_zero_sq {R : Type*} [CommRing R] : unitsOmega (0 : R) ^ 2 = -1 := by
  apply Units.ext
  simp [omega_pow_two_eq_add]

/-- The cube of the coordinate generator as a unit for parameters `-1` and `1` is `-1`. -/
@[simp] theorem unitsOmega_one_pow_three {R : Type*} [CommRing R] :
    unitsOmega (1 : R) ^ 3 = -1 := by
  apply Units.ext
  ext <;> simp [pow_succ, re_mul, im_mul]

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {a b : R} {a' b' : S}

/-- The coefficientwise image of a norm-one element of `QuadraticAlgebra R a b` under a ring
homomorphism `f` with `f a = a'` and `f b = b'` is a norm-one element of `QuadraticAlgebra S a' b'`.
This is the map of `R`-points to `S`-points of the norm-one group. -/
def unitaryMap (ha : f a = a') (hb : f b = b') :
    unitary (QuadraticAlgebra R a b) →* unitary (QuadraticAlgebra S a' b') :=
  (Unitary.map
    { toFun z := ⟨f z.re, f z.im⟩
      map_one' := by ext <;> simp
      map_mul' z w := by ext <;> simp [ha, hb]
      map_star' z := by ext <;> simp [hb] }).toMonoidHom

variable {f}

/-- The first coordinate of the image of a norm-one element is the image of its first
coordinate. -/
@[simp]
theorem re_unitaryMap (ha : f a = a') (hb : f b = b') (z : unitary (QuadraticAlgebra R a b)) :
    (unitaryMap f ha hb z : QuadraticAlgebra S a' b').re = f (z : QuadraticAlgebra R a b).re :=
  (rfl)

/-- The second coordinate of the image of a norm-one element is the image of its second
coordinate. -/
@[simp]
theorem im_unitaryMap (ha : f a = a') (hb : f b = b') (z : unitary (QuadraticAlgebra R a b)) :
    (unitaryMap f ha hb z : QuadraticAlgebra S a' b').im = f (z : QuadraticAlgebra R a b).im :=
  (rfl)

/-- For injective `f`, distinct norm-one elements have distinct images. -/
theorem unitaryMap_injective (hf : Function.Injective f) (ha : f a = a') (hb : f b = b') :
    Function.Injective (unitaryMap f ha hb) := by
  intro z w h
  ext
  · exact hf (by rw [← re_unitaryMap ha hb, ← re_unitaryMap ha hb, h])
  · exact hf (by rw [← im_unitaryMap ha hb, ← im_unitaryMap ha hb, h])

/-- **Norm-one elements with coefficients in a subring.** For injective `f`, a norm-one element of
`QuadraticAlgebra S a' b'` is the image of a norm-one element of `QuadraticAlgebra R a b` exactly
when both of its coordinates lie in the range of `f`. -/
theorem mem_range_unitaryMap_iff (hf : Function.Injective f) (ha : f a = a') (hb : f b = b')
    (z : unitary (QuadraticAlgebra S a' b')) :
    z ∈ (unitaryMap f ha hb).range ↔
      (z : QuadraticAlgebra S a' b').re ∈ f.range ∧
        (z : QuadraticAlgebra S a' b').im ∈ f.range := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨⟨_, (re_unitaryMap ha hb w).symm⟩, ⟨_, (im_unitaryMap ha hb w).symm⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    subst ha hb
    have hw : mapRingHom f a b ⟨x, y⟩ = (z : QuadraticAlgebra S (f a) (f b)) := by
      ext
      · exact hx
      · exact hy
    have hn : norm (⟨x, y⟩ : QuadraticAlgebra R a b) = 1 := by
      apply hf
      rw [← norm_mapRingHom, hw, norm_eq_one_iff_mem_unitary.mpr z.property, map_one]
    refine ⟨⟨⟨x, y⟩, norm_eq_one_iff_mem_unitary.mp hn⟩, ?_⟩
    ext
    · exact hx
    · exact hy

end QuadraticAlgebra

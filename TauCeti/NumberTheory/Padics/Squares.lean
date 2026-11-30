/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.Henselian.SquareClasses

/-!
# Squares of `p`-adic units

At an odd prime `p` the ring `ℤ_p` is Henselian with residue field `ℤ/p` and `2` is a unit, so a
unit of `ℤ_p` is a square exactly when its reduction modulo `p` is a square
(`PadicInt.isSquare_iff_isSquare_toZMod`). Hence the square classes of `ℤ_pˣ` are read off the
Legendre symbol of an integer congruent to the unit modulo `p`
(`PadicInt.isSquare_iff_legendreSym_eq_one`,
`PadicInt.isSquare_prod_mul_prod_iff_prod_legendreSym_eq`).

At every prime, a unit `a` of `ℤ_p` whose product `a pⁿ` with a power of `p` is a square is itself
a square (`PadicInt.isSquare_of_isUnit_of_mul_pow_eq_sq`): a square has even valuation, so
`n = 2k` and the square root is `p^k` times a unit. This is how the unit part of a determinant,
known only up to a power of `p`, is compared with a square.

## Main results

* `PadicInt.isSquare_iff_isSquare_toZMod`: at an odd prime, a unit of `ℤ_p` is a square exactly when
  its reduction modulo `p` is.
* `PadicInt.isSquare_iff_legendreSym_eq_one`: at an odd prime, a unit congruent to an integer `t`
  modulo `p` is a square in `ℤ_[p]ˣ` if and only if `legendreSym p t = 1`.
* `PadicInt.isSquare_prod_mul_prod_iff_prod_legendreSym_eq`: at an odd prime, two finite products of
  units agree modulo squares if and only if the Legendre symbols of integer representatives modulo
  `p` have equal products.
* `PadicInt.isSquare_of_isUnit_of_mul_pow_eq_sq`: a unit whose product with a power of `p` is a
  square is a square.

## References

* J.-P. Serre, *A Course in Arithmetic*, Chapter II, §3.3.
-/

public section

namespace PadicInt

variable {p : ℕ} [Fact p.Prime]

/-- **Squares of units at an odd prime.** A unit of `ℤ_p`, for an odd prime `p`, is a square
exactly when its reduction modulo `p` is a square. -/
theorem isSquare_iff_isSquare_toZMod (hp : p ≠ 2) {x : ℤ_[p]} (hx : IsUnit x) :
    IsSquare x ↔ IsSquare (toZMod x) := by
  rw [TauCeti.HenselianLocalRing.isSquare_iff_residue_isSquare (isUnit_two hp) hx,
    toZMod_eq_residueField_comp_residue, RingHom.comp_apply]
  refine ⟨fun h ↦ h.map residueField.toRingHom, fun h ↦ ?_⟩
  simpa using h.map residueField.symm.toRingHom

/-- Over `ℤ_[p]` for an odd prime `p`, a unit `u` congruent to an integer `t` modulo `p` is a
square in `ℤ_[p]ˣ` if and only if `legendreSym p t = 1`. -/
theorem isSquare_iff_legendreSym_eq_one (hp : p ≠ 2) {u : ℤ_[p]ˣ} {t : ℤ}
    (ht : (p : ℤ_[p]) ∣ u - t) :
    IsSquare u ↔ legendreSym p t = 1 := by
  have htoZMod : toZMod (u : ℤ_[p]) = (t : ZMod p) := toZMod_eq_intCast_of_dvd ht
  have ht0 : (t : ZMod p) ≠ 0 := htoZMod ▸ (u.isUnit.map toZMod).ne_zero
  rw [← Units.isSquare_coe_iff, isSquare_iff_isSquare_toZMod hp u.isUnit, htoZMod,
    ← legendreSym.eq_one_iff p ht0]

/-- Over `ℤ_[p]` for an odd prime `p`, two finite products of units agree modulo squares if and
only if the Legendre symbols of any integer representatives modulo `p` have equal products. -/
theorem isSquare_prod_mul_prod_iff_prod_legendreSym_eq (hp : p ≠ 2)
    {α β : Type*} [Fintype α] [Fintype β] (u : α → ℤ_[p]ˣ) (v : β → ℤ_[p]ˣ)
    {θ : α → ℤ} {η : β → ℤ} (hθ : ∀ i, (p : ℤ_[p]) ∣ u i - θ i)
    (hη : ∀ j, (p : ℤ_[p]) ∣ v j - η j) :
    IsSquare ((∏ i, u i) * ∏ j, v j) ↔
      ∏ i, legendreSym p (θ i) = ∏ j, legendreSym p (η j) := by
  set U : ℤ_[p]ˣ := (∏ i, u i) * ∏ j, v j
  set Θ : ℤ := (∏ i, θ i) * ∏ j, η j with hΘ
  have hUΘ : (p : ℤ_[p]) ∣ U - Θ := by
    rw [← toZMod_eq_iff_dvd_sub, map_intCast]
    simp only [U, hΘ]; push_cast; rw [map_mul, map_prod, map_prod]
    congr 1
    · exact Finset.prod_congr rfl fun i _ ↦ (toZMod_eq_intCast_of_dvd (hθ i)).symm
    · exact Finset.prod_congr rfl fun j _ ↦ (toZMod_eq_intCast_of_dvd (hη j)).symm
  rw [isSquare_iff_legendreSym_eq_one hp hUΘ, hΘ, ← legendreSym.hom_apply p]
  simp only [map_mul, map_prod, legendreSym.hom_apply]
  have hηsq : (∏ j, legendreSym p (η j)) * ∏ j, legendreSym p (η j) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    simpa only [pow_two] using legendreSym.sq_one p
      ((ZMod.isUnit_intCast_iff_isCoprime (η j) p).mpr (isCoprime_of_dvd_unit_sub (hη j))).ne_zero
  exact ⟨fun h ↦ by
      rw [← mul_one (∏ i, legendreSym p (θ i)), ← hηsq, ← mul_assoc, h, one_mul],
    fun h ↦ by rw [h, hηsq]⟩

/-- A unit of `ℤ_p` whose product with a power of `p` is a square is itself a square. -/
theorem isSquare_of_isUnit_of_mul_pow_eq_sq {a s : ℤ_[p]} (ha : IsUnit a) {n : ℕ}
    (h : a * (p : ℤ_[p]) ^ n = s ^ 2) : IsSquare a := by
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hs : s ≠ 0 := by
    rintro rfl
    simp [ha.ne_zero, hp0] at h
  have hval := valuation_eq_zero_of_isUnit ha
  -- Comparing valuations gives `n = 2 v(s)`, and then `s = t pᵛ⁽ˢ⁾` with `t` a unit.
  have hn : n = 2 * s.valuation := by
    have h1 := congrArg valuation h
    rw [valuation_mul ha.ne_zero (pow_ne_zero n hp0), hval, valuation_pow, valuation_pow,
      valuation_p] at h1
    omega
  refine ⟨unitCoeff hs, mul_right_cancel₀ (pow_ne_zero n hp0) ?_⟩
  rw [h]
  conv_lhs => rw [unitCoeff_spec hs]
  rw [hn, pow_mul]
  ring

end PadicInt

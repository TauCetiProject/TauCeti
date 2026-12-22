/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.Henselian.SquareClasses

/-!
# Squares of `p`-adic units

At an odd prime `p` the ring `ℤ_p` is Henselian with residue field `ℤ/p` and `2` is a unit, so a
unit of `ℤ_p` is a square exactly when its reduction modulo `p` is a square
(`PadicInt.isSquare_iff_isSquare_toZMod`). Hence the square classes of `ℤ_pˣ` are read off the
Legendre symbol of an integer congruent to the unit modulo `p`: two products of `p`-adic integers
whose representatives modulo `p` (those of the second product prime to `p`) have Legendre symbols
with equal products multiply to a square (`PadicInt.isSquare_prod_mul_prod_of_prod_legendreSym_eq`).

At every prime, a unit `a` of `ℤ_p` whose product `a pⁿ` with a power of `p` is a square is itself
a square (`PadicInt.isSquare_of_isUnit_of_mul_pow_eq_sq`): a square has even valuation, so
`n = 2k` and the square root is `p^k` times a unit. This is how the unit part of a determinant,
known only up to a power of `p`, is compared with a square.

## Main results

* `PadicInt.isSquare_iff_isSquare_toZMod`: at an odd prime, a unit of `ℤ_p` is a square exactly when
  its reduction modulo `p` is.
* `PadicInt.isSquare_of_isUnit_of_mul_pow_eq_sq`: a unit whose product with a power of `p` is a
  square is a square.
* `Padic.isSquare_of_norm_sub_one_lt`: at an odd prime, a `p`-adic number at distance less than one
  from `1` is a square.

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

/-- **Square classes through Legendre symbols.** Let `p` be an odd prime, and `x`, `y` families of
`p`-adic integers congruent modulo `p` to integers `θ`, `η`, with the `ηⱼ`, `j ∈ t`, prime to `p`.
If the Legendre symbols of the `θᵢ`, `i ∈ s`, and of the `ηⱼ`, `j ∈ t`, have the same product,
then `(∏ i ∈ s, xᵢ) * ∏ j ∈ t, yⱼ` is a square in `ℤ_p`. -/
theorem isSquare_prod_mul_prod_of_prod_legendreSym_eq (hp : p ≠ 2) {ι κ : Type*} {s : Finset ι}
    {t : Finset κ} {x : ι → ℤ_[p]} {y : κ → ℤ_[p]} {θ : ι → ℤ} {η : κ → ℤ}
    (hx : ∀ i ∈ s, toZMod (x i) = θ i) (hy : ∀ j ∈ t, toZMod (y j) = η j)
    (hη : ∀ j ∈ t, (η j : ZMod p) ≠ 0)
    (h : ∏ i ∈ s, legendreSym p (θ i) = ∏ j ∈ t, legendreSym p (η j)) :
    IsSquare ((∏ i ∈ s, x i) * ∏ j ∈ t, y j) := by
  set a := (∏ i ∈ s, θ i) * ∏ j ∈ t, η j
  have hz : toZMod ((∏ i ∈ s, x i) * ∏ j ∈ t, y j) = (a : ZMod p) := by
    simp only [a, map_mul, map_prod, Int.cast_mul, Int.cast_prod]
    rw [Finset.prod_congr rfl hx, Finset.prod_congr rfl hy]
  -- The Legendre symbol of `a` is `(∏ⱼ (ηⱼ / p))² = 1`.
  have ha : legendreSym p a = 1 := by
    have hθp : legendreSym p (∏ i ∈ s, θ i) = ∏ i ∈ s, legendreSym p (θ i) :=
      map_prod (legendreSym.hom p) _ _
    have hηp : legendreSym p (∏ j ∈ t, η j) = ∏ j ∈ t, legendreSym p (η j) :=
      map_prod (legendreSym.hom p) _ _
    rw [legendreSym.mul, hθp, hηp, h, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j hj ↦ by rw [← sq, legendreSym.sq_one p (hη j hj)]
  have ha0 : (a : ZMod p) ≠ 0 := fun h0 ↦ by
    rw [(legendreSym.eq_zero_iff p a).mpr h0] at ha
    exact zero_ne_one ha
  have hunit : IsUnit ((∏ i ∈ s, x i) * ∏ j ∈ t, y j) := by
    by_contra hn
    exact ha0 (hz ▸ (toZMod_eq_zero_iff_dvd _).mpr (not_isUnit_iff_dvd.mp hn))
  rw [isSquare_iff_isSquare_toZMod hp hunit, hz]
  exact (legendreSym.eq_one_iff p ha0).mp ha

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

/-- At an odd prime, a `p`-adic number at distance less than one from `1` is a square. -/
theorem _root_.Padic.isSquare_of_norm_sub_one_lt (hp : p ≠ 2) {x : ℚ_[p]} (hx : ‖x - 1‖ < 1) :
    IsSquare x := by
  have hx1 : ‖x‖ ≤ 1 := by
    simpa using (Padic.nonarchimedean (x - 1) 1).trans (max_le hx.le norm_one.le)
  let z : ℤ_[p] := ⟨x, hx1⟩
  have hmem : z - 1 ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits, norm_def, coe_sub, coe_one]
    exact hx
  have hz : toZMod z = 1 := by
    rwa [← ker_toZMod, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hmem
  have hunit : IsUnit z := IsLocalRing.isUnit_of_mem_nonunits_one_sub_self z <| by
    rwa [← IsLocalRing.mem_maximalIdeal, ← neg_sub, neg_mem_iff]
  have h : IsSquare z := (isSquare_iff_isSquare_toZMod hp hunit).mpr (hz ▸ IsSquare.one)
  exact h.map Coe.ringHom

end PadicInt

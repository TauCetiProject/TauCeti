/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Polynomial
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

In `ℚ_p` itself, at an odd prime every principal unit `1 + z`, `‖z‖ < 1`, is a square
(`Padic.isSquare_one_add_of_norm_lt_one`), and an element with the norm of an element of odd
valuation is not a square (`Padic.not_isSquare_of_odd_valuation_of_norm_eq`).

## Main results

* `PadicInt.isSquare_iff_isSquare_toZMod`: at an odd prime, a unit of `ℤ_p` is a square exactly when
  its reduction modulo `p` is.
* `PadicInt.isSquare_of_isUnit_of_mul_pow_eq_sq`: a unit whose product with a power of `p` is a
  square is a square.
* `Padic.isSquare_one_add_of_norm_lt_one`: at an odd prime, `1 + z` with `‖z‖ < 1` is a square.
* `Padic.not_isSquare_of_odd_valuation_of_norm_eq`: an element of `ℚ_p` with the norm of an
  element of odd valuation is not a square.
* `Padic.isOpen_setOf_not_isSquare`: the set of nonsquares in `ℚ_p` is open.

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

end PadicInt

namespace Padic

variable {p : ℕ} [Fact p.Prime]

/-- **Principal units are squares at an odd prime.** For an odd prime `p` and `z : ℚ_p` with
`‖z‖ < 1`, the element `1 + z` is a square in `ℚ_p`. -/
theorem isSquare_one_add_of_norm_lt_one (hp : p ≠ 2) {z : ℚ_[p]} (hz : ‖z‖ < 1) :
    IsSquare (1 + z) := by
  obtain ⟨y, hyz⟩ : ∃ y : ℤ_[p], (y : ℚ_[p]) = z := ⟨⟨z, hz.le⟩, rfl⟩
  have hy : y ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, PadicInt.norm_def, hyz]
    exact hz
  obtain ⟨a, ha, -⟩ := TauCeti.HenselianRing.exists_pow_eq_and_sub_one_mem_of_sub_one_mem
    (J := IsLocalRing.maximalIdeal ℤ_[p]) le_rfl (n := 2) (w := 1 + y)
    (by exact_mod_cast PadicInt.isUnit_two hp) (by rwa [add_sub_cancel_left])
  have h := congrArg ((↑) : ℤ_[p] → ℚ_[p]) ha
  rw [PadicInt.coe_pow, PadicInt.coe_add, PadicInt.coe_one, hyz] at h
  exact ⟨a, by rw [← h, sq]⟩

/-- **Odd valuation obstructs squares.** If `y : ℚ_p` has odd valuation, then no `x : ℚ_p` with
`‖x‖ = ‖y‖` is a square. -/
theorem not_isSquare_of_odd_valuation_of_norm_eq {x y : ℚ_[p]} (hy : Odd y.valuation)
    (h : ‖x‖ = ‖y‖) : ¬IsSquare x := by
  rintro ⟨r, rfl⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hy0 (norm_eq_zero.mp (by simpa using h.symm))
  rw [norm_eq_zpow_neg_valuation (mul_ne_zero hr0 hr0), norm_eq_zpow_neg_valuation hy0,
    valuation_mul hr0 hr0] at h
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have := zpow_right_injective₀ (by positivity) hp1.ne' h
  obtain ⟨k, hk⟩ := hy
  omega

/-- The set of nonsquares in `ℚ_[p]` is open (as the complement of the closed range of
`x ↦ x ^ 2`). -/
theorem isOpen_setOf_not_isSquare (p : ℕ) [Fact p.Prime] :
    IsOpen {z : ℚ_[p] | ¬IsSquare z} := by
  have hrange : Set.range (fun x : ℚ_[p] ↦ x ^ 2) = {z : ℚ_[p] | IsSquare z} := by
    ext z
    simp only [Set.mem_range, Set.mem_ofPred_eq, isSquare_iff_exists_sq, eq_comm]
  simpa [hrange, Set.compl_def] using (isClosedMap_pow ℚ_[p] 2).isClosed_range.isOpen_compl

end Padic

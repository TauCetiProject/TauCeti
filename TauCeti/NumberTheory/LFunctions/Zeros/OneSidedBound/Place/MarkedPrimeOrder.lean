/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.HostField
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.OfInt
public import Mathlib.NumberTheory.RamificationInertia.Inertia
import TauCeti.Data.ZMod.OrderOf.Dyadic
import TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Basic
import TauCeti.NumberTheory.Multiquadratic.ResidueDegree
import TauCeti.NumberTheory.NumberField.Cyclotomic.ResidueDegree.Compositum

/-!
# Orders of the signed labels of marked primes

For an inert prime `p` that is not `±1` modulo the length `2 ^ e` of the theta-lift
chain, the signed label of `-p` has order divisible by `2 ^ e`. At a prime of the host
above `p`, this even order is the exponent in the absolute norm. Traversing the signed
orbit in steps of the odd order of the base reduction preserves the divisibility of its
length by `2 ^ e`.

The signed order and norm are those in `New.Data.IsExceptional.m_dvd_orderOf` and
`New.Data.IsExceptional.hasExceptionalOrbits` in `New/UpperBound/Divisibility/MarkedPrimes.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

open NumberField
open scoped NumberField

namespace TauCeti.OneSidedBound.Parameters

/-- The signed label of an integer `p` coprime to the cyclotomic level has order divisible
by the intended chain length `2 ^ e`, provided it is neither sign of `1` modulo that
length. Only `2 * e ≤ s + 1` is required of the tower exponent `s`. -/
theorem two_pow_dvd_orderOf_placeOfInt_neg (P : Parameters) {p s e : ℕ}
    (hcop : p.Coprime (P.q₁ s)) (hs : 2 * e ≤ s + 1)
    (hminus : ¬ 2 ^ e ∣ p - 1) (hplus : ¬ 2 ^ e ∣ p + 1) :
    2 ^ e ∣ orderOf (P.placeOfInt s (-(p : ℤ))) := by
  let f := ZMod.unitsMap (P.two_pow_succ_dvd_q₁ s)
  have hpunit : IsUnit (Int.cast (-(p : ℤ)) : ZMod P.q₀) := by
    simpa using (ZMod.isUnit_iff_coprime p P.q₀ |>.mpr
      (hcop.coprime_dvd_right (P.q₀_dvd_q₁ s))).neg
  have hval : (f (P.placeOfInt s (-(p : ℤ))) : ZMod (2 ^ (s + 1))) =
      -(p : ZMod (2 ^ (s + 1))) := by
    simpa only [Int.cast_neg, Int.cast_natCast] using
      P.val_unitsMap_placeOfInt_of_isUnit (a := -(p : ℤ)) (P.two_pow_succ_dvd_q₁ s) hpunit
  have hd := ZMod.two_pow_dvd_orderOf_neg_natCast_of_not_dvd hminus hplus hs
  rw [← hval, orderOf_units] at hd
  exact hd.trans (orderOf_map_dvd f _)

/-- A prime with Legendre symbol `-1` at the parameter `d` is inert in the quadratic base:
its primes have residue degree two. -/
theorem inertiaDeg_baseField_eq_two_of_legendreSym_eq_neg_one (P : Parameters) {p : ℕ}
    (Q : Ideal (𝓞 P.baseField)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (hp : p.Prime) (hinert : legendreSym P.d p = -1) : Q.inertiaDeg ℤ = 2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hp₂ : p ≠ 2 := by
    have := P.thirteen_le_of_legendreSym_ne_one hp (by rw [hinert]; decide)
    omega
  have hd₂ : P.d ≠ 2 := by have := P.d_mod_eight; omega
  have hd₄ : P.d % 4 = 3 := by have := P.d_mod_eight; omega
  have hsym := Multiquadratic.legendreSym_oddPrimeDiscriminant_eq_legendreSym hd₂ hp₂
  rw [Multiquadratic.oddPrimeDiscriminant_of_mod_four_eq_three hd₄, hinert] at hsym
  have hnd : ¬ (p : ℤ) ∣ -(P.d : ℤ) := by
    intro h
    rw [legendreSym, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h, MulChar.map_zero] at hsym
    exact (by decide : (0 : ℤ) ≠ -1) hsym
  let r : Unit → P.baseField := fun _ ↦ P.baseRoot
  let d : Unit → ℤ := fun _ ↦ -(P.d : ℤ)
  have hr (i : Unit) : r i ^ 2 = algebraMap ℤ P.baseField (d i) := by simp [r, d]
  have htop : IntermediateField.adjoin ℚ (Set.range r) = ⊤ := by
    apply IntermediateField.lift_injective P.baseField
    simp only [r, Set.range_const, IntermediateField.lift_adjoin_simple,
      IntermediateField.lift_top, P.coe_baseRoot]
    exact (P.baseField_eq_adjoin).symm
  exact (Multiquadratic.inertiaDeg_eq_two_iff_exists_legendreSym_eq_neg_one hr htop hp₂
    (fun _ ↦ hnd) Q).mpr ⟨(), hsym⟩

/-- At an inert prime with even signed order, every prime of the host has absolute norm
`p` to that order. The chain length and congruence conditions in
`two_pow_dvd_orderOf_placeOfInt_neg` imply the required evenness when the length is even. -/
theorem absNorm_eq_pow_orderOf_placeOfInt_neg (P : Parameters) {p s : ℕ}
    (Q : Ideal (𝓞 (P.hostField s))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (hp : p.Prime) (hinert : legendreSym P.d p = -1)
    (heven : Even (orderOf (P.placeOfInt s (-(p : ℤ))))) :
    Q.absNorm = p ^ orderOf (P.placeOfInt s (-(p : ℤ))) := by
  have hcop : p.Coprime (P.q₁ s) := hp.coprime_iff_not_dvd.mpr fun h ↦
    (by decide : (-1 : ℤ) ≠ 1) (hinert.symm.trans (P.legendreSym_eq_one_of_dvd_q₁ h))
  let : (Q.under (𝓞 P.baseField)).LiesOver (Ideal.span {(p : ℤ)}) :=
    ⟨by rw [Ideal.under_under, Ideal.over_def Q (Ideal.span {(p : ℤ)})]⟩
  have hdeg := P.inertiaDeg_baseField_eq_two_of_legendreSym_eq_neg_one
    (Q.under (𝓞 P.baseField)) hp hinert
  have hpunit : IsUnit (Int.cast (-(p : ℤ)) : ZMod P.q₀) := by
    simpa using (ZMod.isUnit_iff_coprime p P.q₀ |>.mpr
      (hcop.coprime_dvd_right (P.q₀_dvd_q₁ s))).neg
  have hval : (P.placeOfInt s (-(p : ℤ)) : ZMod (P.q₁ s)) = -(p : ZMod (P.q₁ s)) := by
    simpa only [Int.cast_neg, Int.cast_natCast] using
      P.val_placeOfInt_of_isUnit s (a := -(p : ℤ)) hpunit
  rw [Q.absNorm_eq_pow_lcm_orderOf_neg_of_inertiaDeg_eq_two (F := P.baseField) hp hcop hdeg,
    ← hval, orderOf_units, Nat.lcm_eq_right (even_iff_two_dvd.mp heven)]

/-- The signed orbit traversed in steps of the base order still has length divisible by the
chain length if the base order is odd. This is the cycle length of the labels in the identity
fiber of reduction to `q₀`. -/
theorem two_pow_dvd_orderOf_placeOfInt_neg_pow_orderOf_map (P : Parameters) {p s e : ℕ}
    (hcop : p.Coprime (P.q₁ s)) (hs : 2 * e ≤ s + 1)
    (hminus : ¬ 2 ^ e ∣ p - 1) (hplus : ¬ 2 ^ e ∣ p + 1)
    (hodd : Odd (orderOf (ZMod.unitsMap (P.q₀_dvd_q₁ s) (P.placeOfInt s (-(p : ℤ)))))) :
    2 ^ e ∣ orderOf
      (P.placeOfInt s (-(p : ℤ)) ^
        orderOf (ZMod.unitsMap (P.q₀_dvd_q₁ s) (P.placeOfInt s (-(p : ℤ))))) := by
  let g := P.placeOfInt s (-(p : ℤ))
  let o := orderOf (ZMod.unitsMap (P.q₀_dvd_q₁ s) g)
  have ho : o ∣ orderOf g := orderOf_map_dvd _ _
  have h := P.two_pow_dvd_orderOf_placeOfInt_neg hcop hs hminus hplus
  rw [orderOf_pow_of_dvd hodd.pos.ne' ho]
  exact (hodd.coprime_two_left.pow_left e).dvd_of_dvd_mul_left
    (by simpa only [Nat.mul_div_cancel' ho] using h : 2 ^ e ∣ o * (orderOf g / o))

end TauCeti.OneSidedBound.Parameters

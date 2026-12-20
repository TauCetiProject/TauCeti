/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.PadicTower.UnitNormLimit
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# The Tate line in the local cyclotomic unit tower

The homomorphism `signedTateTower` raises the norm-compatible system `signedRoot` to
a p-adic exponent. Its image lies in the principal units. For odd primes this is the
usual Tate inclusion of Rodrigues Jacinto and Williams, *An introduction to p-adic
L-functions*, Definition 12.16 and Theorem 12.17. At two the norm sign kills the
zeroth coordinate, but every higher coordinate still has full order, so the resulting
continuous homomorphism remains injective.
-/

public section

namespace TauCeti.padicCyclotomicField

open PadicInt

section Algebraic

variable (p : ℕ) [Fact p.Prime] (Ω : Type*) [Field Ω] [Algebra ℚ_[p] Ω] [IsAlgClosed Ω]
  [Algebra ℤ_[p] Ω] [IsScalarTower ℤ_[p] ℚ_[p] Ω]

/-- At odd primes the signed coordinate is the chosen integral root. -/
theorem coe_signedRoot_apply_of_odd (hp : Odd p) (n : ℕ) :
    ((signedRoot p Ω).val n).val = integralRoot p Ω n := by
  have hs : (-1 : integralClosure ℤ_[p] (padicCyclotomicField p Ω n)) ^ (p + 1) = 1 :=
    hp.add_one.neg_one_pow (α := integralClosure ℤ_[p] (padicCyclotomicField p Ω n))
  rw [coe_signedRoot_apply, hs, one_mul]

/-- The initial dyadic signed coordinate is trivial. -/
@[simp]
theorem signedRoot_two_zero (hp : p = 2) : (signedRoot p Ω).val 0 = 1 := by
  subst p
  have h : IsPrimitiveRoot (integralRoot 2 Ω 0) 2 := by
    simpa using isPrimitiveRoot_integralRoot 2 Ω 0
  apply Units.ext
  rw [coe_signedRoot_apply, h.eq_neg_one_of_two_right, ← pow_succ, Units.val_one]
  exact (even_two.mul_right 2).neg_one_pow
    (α := integralClosure ℤ_[2] (padicCyclotomicField 2 Ω 0))

/-- The sign does not change the order except at the initial dyadic level. -/
theorem isPrimitiveRoot_signedRoot (n : ℕ) (hn : Odd p ∨ 0 < n) :
    IsPrimitiveRoot ((signedRoot p Ω).val n) (p ^ (n + 1)) := by
  rw [← IsPrimitiveRoot.coe_units_iff]
  have h := isPrimitiveRoot_integralRoot p Ω n
  by_cases hp : Odd p
  · rwa [coe_signedRoot_apply_of_odd p Ω hp]
  have hp2 := (Fact.out : p.Prime).eq_two_or_odd.resolve_right (mt Nat.odd_iff.mpr hp)
  have he : Even (p ^ n) := (Nat.even_iff.mpr (by omega : p % 2 = 0)).pow_of_ne_zero
    (hn.resolve_left hp).ne'
  have hs : (-1 : integralClosure ℤ_[p] (padicCyclotomicField p Ω n)) ^ p ^ n = 1 :=
    he.neg_one_pow (α := integralClosure ℤ_[p] (padicCyclotomicField p Ω n))
  rw [coe_signedRoot_apply, IsPrimitiveRoot.iff_orderOf]
  apply orderOf_eq_prime_pow
  · rw [mul_pow, pow_right_comm, hs, one_pow, one_mul]
    exact h.pow_ne_one_of_pos_of_lt (by positivity)
      (pow_lt_pow_right₀ (Fact.out : p.Prime).one_lt (Nat.lt_succ_self n))
  · have hs' := congrArg (fun x ↦ x ^ p) hs
    simp only [← pow_mul, ← pow_succ, one_pow] at hs'
    rw [mul_pow, pow_right_comm, hs', one_pow, one_mul, h.pow_eq_one]

/-- The residue exponent modulo `p ^ (n + 1)` suffices at every level. -/
theorem signedRoot_apply_pow (n : ℕ) :
    (signedRoot p Ω).val n ^ p ^ (n + 1) = 1 := by
  by_cases hn : Odd p ∨ 0 < n
  · exact (isPrimitiveRoot_signedRoot p Ω n hn).pow_eq_one
  obtain ⟨hp, hn0⟩ := not_or.mp hn
  have hp2 := (Fact.out : p.Prime).eq_two_or_odd.resolve_right (mt Nat.odd_iff.mpr hp)
  subst p
  rw [Nat.eq_zero_of_not_pos hn0, signedRoot_two_zero 2 Ω rfl, one_pow]

/-- The Tate inclusion into norm-compatible units, with the norm sign at two. -/
noncomputable def signedTateTower : Multiplicative ℤ_[p] →* unitNormLimit p Ω where
  toFun a := ⟨fun n ↦ (signedRoot p Ω).val n ^ a.toAdd.appr (n + 1), by
    refine (mem_unitNormLimit p Ω).mpr fun n ↦ ?_
    rw [Units.val_pow_eq_pow_val, map_pow, integralNorm_coe_unitNormLimit,
      Units.val_pow_eq_pow_val]
    have h := congrArg Units.val (signedRoot_apply_pow p Ω n)
    rw [Units.val_pow_eq_pow_val, Units.val_one] at h
    exact pow_appr_eq_pow_appr _ h (Nat.le_succ _)⟩
  map_one' := by
    apply Subtype.ext
    funext n
    simp [← val_toZModPow_eq_appr]
  map_mul' a b := by
    apply Subtype.ext
    funext n
    exact (pow_eq_pow_of_modEq (appr_add_modEq a.toAdd b.toAdd (n + 1))
      (signedRoot_apply_pow p Ω n)).trans (pow_add _ _ _)

/-- The coordinate is the signed root raised to the least residue of the exponent. -/
@[simp]
theorem signedTateTower_apply (a : Multiplicative ℤ_[p]) (n : ℕ) :
    (signedTateTower p Ω a).val n =
      (signedRoot p Ω).val n ^ (toZModPow (n + 1) a.toAdd).val := by
  rw [val_toZModPow_eq_appr]
  exact (rfl)

/-- At odd primes, the field coordinate is the usual unsigned Tate power. -/
theorem coe_signedTateTower_apply_of_odd (hp : Odd p) (a : Multiplicative ℤ_[p]) (n : ℕ) :
    (((signedTateTower p Ω a).val n).val : padicCyclotomicField p Ω n) =
      root p Ω n ^ (toZModPow (n + 1) a.toAdd).val := by
  rw [signedTateTower_apply, Units.val_pow_eq_pow_val, coe_signedRoot_apply_of_odd p Ω hp,
    Subalgebra.coe_pow, coe_integralRoot]

/-- Exponent one recovers the chosen generator. -/
@[simp]
theorem signedTateTower_ofAdd_one :
    signedTateTower p Ω (Multiplicative.ofAdd 1) = signedRoot p Ω := by
  apply Subtype.ext
  funext n
  have : Fact (1 < p ^ (n + 1)) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)⟩
  simp [ZMod.val_one]

/-- Every Tate coordinate has residue one. -/
theorem signedTateTower_mem_principalNormCompatibleUnits (a : Multiplicative ℤ_[p]) :
    signedTateTower p Ω a ∈ principalNormCompatibleUnits p Ω := by
  refine (mem_principalNormCompatibleUnits p Ω).mpr fun n ↦ ?_
  have h := (mem_principalNormCompatibleUnits p Ω).mp
    (signedRoot_mem_principalNormCompatibleUnits p Ω) n
  rw [signedTateTower_apply, Units.val_pow_eq_pow_val, map_pow, h, one_pow]

/-- The positive levels alone detect the p-adic exponent, even at two. -/
theorem signedTateTower_injective : Function.Injective (signedTateTower p Ω) := by
  intro a b hab
  apply Multiplicative.toAdd.injective
  refine ext_of_toZModPow.mp fun n ↦ ?_
  have h := congrArg (fun u : unitNormLimit p Ω ↦ u.val (n + 1)) hab
  rw [signedTateTower_apply, signedTateTower_apply] at h
  have he := (isPrimitiveRoot_signedRoot p Ω (n + 1) (Or.inr (Nat.succ_pos _))).pow_inj
    (ZMod.val_lt _) (ZMod.val_lt _) h
  rw [← cast_toZModPow n (n + 1 + 1) (by omega) a.toAdd,
    ← cast_toZModPow n (n + 1 + 1) (by omega) b.toAdd, ZMod.val_injective _ he]

end Algebraic

variable (p : ℕ) [Fact p.Prime] (Ω : Type*) [NormedField Ω] [NormedAlgebra ℚ_[p] Ω]
  [IsAlgClosed Ω] [Algebra ℤ_[p] Ω] [IsScalarTower ℤ_[p] ℚ_[p] Ω]

/-- Each coordinate factors through a finite discrete quotient of the exponent group. -/
@[continuity, fun_prop]
theorem continuous_signedTateTower : Continuous (signedTateTower p Ω) := by
  apply continuous_induced_rng.mpr
  refine continuous_pi fun n ↦ ?_
  simp only [Function.comp_def, signedTateTower_apply]
  exact (continuous_of_discreteTopology (f := fun a : ZMod (p ^ (n + 1)) ↦
    (signedRoot p Ω).val n ^ a.val)).comp ((continuous_toZModPow _).comp (by fun_prop))

end TauCeti.padicCyclotomicField

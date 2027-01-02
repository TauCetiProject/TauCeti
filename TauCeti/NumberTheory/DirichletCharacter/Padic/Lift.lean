/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.NumberTheory.DirichletCharacter.Basic
public import TauCeti.NumberTheory.Padics.Measure.Multiples
public import TauCeti.NumberTheory.Padics.PadicInt.Basic
public import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Units

/-!
# Continuous lifts of Dirichlet characters of p-power level

A Dirichlet character modulo `p ^ n` gives a continuous test function on `ℤ_[p]` by reduction.
At positive level the principal character lifts to the indicator of the units, whereas at
level `p ^ 0 = 1` it lifts to the constant function `1`. On the unit group the lift can be
multiplied by a coordinate power to give a continuous multiplicative test for arithmetic
specialization of a measure. The evaluation formulas simplify on natural-number inputs, and the
arithmetic formula also simplifies at weight zero and at `-1`.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
  Essential Number Theory **4** (2025), §5.1, pp. 139–140.
-/

public noncomputable section

open PadicInt

namespace DirichletCharacter

variable {p n : ℕ} [Fact p.Prime] {R : Type*} [CommMonoidWithZero R] [TopologicalSpace R]

/-- Pull back a Dirichlet character along reduction modulo `p ^ n`. -/
def primePowerCharacter (χ : DirichletCharacter R (p ^ n)) : C(ℤ_[p], R) :=
  ⟨fun x ↦ χ (toZModPow n x), (continuous_of_discreteTopology (f := χ)).comp
    (continuous_toZModPow n)⟩

@[simp]
theorem primePowerCharacter_apply (χ : DirichletCharacter R (p ^ n)) (x : ℤ_[p]) :
    χ.primePowerCharacter x = χ (toZModPow n x) := (rfl)

/-- At modulus one the lift is constant, including at the additive origin. -/
@[simp]
theorem primePowerCharacter_zeroLevel (χ : DirichletCharacter R (p ^ 0)) :
    χ.primePowerCharacter = 1 := by
  ext x
  rw [primePowerCharacter_apply, one_apply]
  have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
  rw [Subsingleton.elim (toZModPow 0 x) 1, map_one]

/-- At positive level the lift vanishes off the units. -/
theorem primePowerCharacter_eq_zero_of_not_isUnit [NeZero n]
    (χ : DirichletCharacter R (p ^ n)) {x : ℤ_[p]} (hx : ¬IsUnit x) :
    χ.primePowerCharacter x = 0 := by
  rw [primePowerCharacter_apply]
  exact χ.map_nonunit ((isUnit_map_iff (toZModPow n) x).not.mpr hx)

/-- The lift of the principal character takes the value one on units. -/
theorem primePowerCharacter_principal_apply_of_isUnit {x : ℤ_[p]} (hx : IsUnit x) :
    (1 : DirichletCharacter R (p ^ n)).primePowerCharacter x = 1 := by
  rw [primePowerCharacter_apply]
  exact MulChar.one_apply (hx.map (toZModPow n))

/-- On units the lifted character is unchanged under any increase of level. -/
theorem primePowerCharacter_changeLevel_apply_unit {m : ℕ} (h : m ≤ n)
    (χ : DirichletCharacter R (p ^ m)) (u : ℤ_[p]ˣ) :
    (χ.changeLevel (pow_dvd_pow p h)).primePowerCharacter u = χ.primePowerCharacter u := by
  rw [primePowerCharacter_apply, primePowerCharacter_apply, ← coe_unitsToZModPow_apply,
    changeLevel_apply_unitsMap, unitsMap_unitsToZModPow, coe_unitsToZModPow_apply]

/-- Raising one positive `p`-power level to another leaves the lifted function unchanged. -/
@[simp]
theorem primePowerCharacter_changeLevel {m : ℕ} [NeZero m] (h : m ≤ n)
    (χ : DirichletCharacter R (p ^ m)) :
    (χ.changeLevel (pow_dvd_pow p h)).primePowerCharacter = χ.primePowerCharacter := by
  ext x
  simp only [primePowerCharacter_apply, χ.changeLevel_apply_castHom h,
    ZMod.castHom_apply, cast_toZModPow m n h]

/-- At positive level the principal character lifts to the indicator of the units. -/
theorem primePowerCharacter_principal_positiveLevel {A : Type*} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [NeZero n] :
    (1 : DirichletCharacter A (p ^ n)).primePowerCharacter =
      1 - AbstractMeasure.pMultiplesIndicator p A := by
  ext x
  by_cases hx : IsUnit x
  · have hnd := mt PadicInt.not_isUnit_iff_dvd.mpr (not_not_intro hx)
    simp [primePowerCharacter_principal_apply_of_isUnit hx,
      AbstractMeasure.pMultiplesIndicator_eq_zero hnd]
  · simp [primePowerCharacter_eq_zero_of_not_isUnit _ hx,
      AbstractMeasure.pMultiplesIndicator_eq_one (PadicInt.not_isUnit_iff_dvd.mp hx)]

@[simp]
theorem primePowerCharacter_mul [ContinuousMul R] (χ ψ : DirichletCharacter R (p ^ n)) :
    (χ * ψ).primePowerCharacter = χ.primePowerCharacter * ψ.primePowerCharacter := by
  ext x
  simp only [primePowerCharacter_apply, mul_apply, MulChar.mul_apply]

/-- A continuous coefficient map commutes with the lift to the p-adic integers. -/
theorem primePowerCharacter_ringHomComp {A S : Type*} [CommRing A] [CommRing S]
    [TopologicalSpace A] [TopologicalSpace S] (χ : DirichletCharacter A (p ^ n))
    (j : A →+* S) (hj : Continuous j) :
    primePowerCharacter (χ.ringHomComp j) =
      (⟨j, hj⟩ : C(A, S)).comp χ.primePowerCharacter := by
  ext x
  simp only [primePowerCharacter_apply, MulChar.ringHomComp_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk]

section Arithmetic

variable {S : Type*} [CommSemiring S] [TopologicalSpace S] [ContinuousMul S]
  [Algebra ℤ_[p] S] [ContinuousSMul ℤ_[p] S]

/-- On `ℤ_[p]ˣ`, multiply the lifted character by the `k`th power of the unit coordinate. -/
def primePowerArithmeticCharacter (χ : DirichletCharacter S (p ^ n)) (k : ℕ) :
    ℤ_[p]ˣ →ₜ* S :=
  let finite : (ZMod (p ^ n))ˣ →ₜ* S :=
    (⟨χ.toUnitHom, continuous_of_discreteTopology⟩ : (ZMod (p ^ n))ˣ →ₜ* Sˣ).unitsVal
  let scalar : ℤ_[p] →ₜ* S :=
    ⟨(algebraMap ℤ_[p] S).toMonoidHom, continuous_algebraMap ℤ_[p] S⟩
  finite.comp (unitsToZModPow n) * scalar.comp (unitsPowCharacter p k)

@[simp]
theorem primePowerArithmeticCharacter_apply (χ : DirichletCharacter S (p ^ n)) (k : ℕ)
    (u : ℤ_[p]ˣ) :
    χ.primePowerArithmeticCharacter k u =
      χ (toZModPow n (u : ℤ_[p])) * algebraMap ℤ_[p] S (u : ℤ_[p]) ^ k := by
  simp only [primePowerArithmeticCharacter, mul_apply, ContinuousMonoidHom.coe_comp,
    Function.comp_apply, ContinuousMonoidHom.unitsVal_apply, ContinuousMonoidHom.coe_mk,
    MulChar.coe_toUnitHom, coe_unitsToZModPow_apply, RingHom.coe_toMonoidHom,
    unitsPowCharacter_apply, map_pow]

/-- On units the lift is compatible with every change of level, including from modulus one. -/
@[simp]
theorem primePowerArithmeticCharacter_changeLevel {m : ℕ} (h : m ≤ n)
    (χ : DirichletCharacter S (p ^ m)) (k : ℕ) :
    (χ.changeLevel (pow_dvd_pow p h)).primePowerArithmeticCharacter k =
      χ.primePowerArithmeticCharacter k := by
  ext u
  rw [primePowerArithmeticCharacter_apply, primePowerArithmeticCharacter_apply,
    ← primePowerCharacter_apply, ← primePowerCharacter_apply,
    primePowerCharacter_changeLevel_apply_unit h χ u]

/-- Multiplication of arithmetic characters multiplies the finite parts and adds the weights. -/
theorem primePowerArithmeticCharacter_mul (χ ψ : DirichletCharacter S (p ^ n)) (k l : ℕ) :
    (χ * ψ).primePowerArithmeticCharacter (k + l) =
      χ.primePowerArithmeticCharacter k * ψ.primePowerArithmeticCharacter l := by
  ext u
  simp only [mul_apply, primePowerArithmeticCharacter_apply, MulChar.mul_apply, pow_add]
  ac_rfl

/-- At modulus one the arithmetic character is just the coordinate power. -/
@[simp high]
theorem primePowerArithmeticCharacter_zeroLevel_apply (χ : DirichletCharacter S (p ^ 0))
    (k : ℕ) (u : ℤ_[p]ˣ) :
    χ.primePowerArithmeticCharacter k u = algebraMap ℤ_[p] S (u : ℤ_[p]) ^ k := by
  rw [primePowerArithmeticCharacter_apply, ← primePowerCharacter_apply,
    primePowerCharacter_zeroLevel, one_apply, one_mul]

end Arithmetic

end DirichletCharacter

namespace AbstractMeasure

open DirichletCharacter

variable {p n : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R] [NeZero n]

local instance instContinuousMulContinuousMapPadicIntLift : ContinuousMul C(ℤ_[p], R) :=
  ContinuousMap.instContinuousMulOfLocallyCompactSpace

/-- Weighting by a positive-level principal character restricts the measure to the units. -/
@[simp]
theorem weight_primePowerCharacter_principal (μ : D(ℤ_[p], R)) :
    weight (1 : DirichletCharacter R (p ^ n)).primePowerCharacter μ = unitRestriction μ := by
  rw [primePowerCharacter_principal_positiveLevel, unitRestriction_eq_weight]

/-- Applying a positive-level character weight and then its inverse restricts to the units. -/
@[simp]
theorem weight_inv_primePowerCharacter (μ : D(ℤ_[p], R)) (χ : DirichletCharacter R (p ^ n)) :
    weight (χ⁻¹).primePowerCharacter (weight χ.primePowerCharacter μ) = unitRestriction μ := by
  rw [← weight_mul, ← primePowerCharacter_mul, inv_mul_cancel,
    weight_primePowerCharacter_principal]

end AbstractMeasure

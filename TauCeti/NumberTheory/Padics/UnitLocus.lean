/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Division
public import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.Algebra.Group.Units.Basic

/-!
# The clopen unit locus of the p-adic integers

The group `ℤ_pˣ` is homeomorphic, by its value map, to the clopen subset of units in `ℤ_p`.
This identifies intrinsic test functions on the unit group with test functions on that clopen
subset, so they can be extended by zero to `ℤ_p`.

## Main definitions

* `PadicInt.unitsClopen`, `PadicInt.unitsHomeomorphIsUnit`: the unit locus, homeomorphic to `ℤ_pˣ`.
* `AbstractMeasure.unitsZPowNeg p S k`: the continuous function `x ↦ x ^ (-k)` on `ℤ_pˣ`, `0` on
  `pℤ_p`, with values in a `ℤ_p`-algebra `S` with continuous scalar multiplication.

## Main results

* `AbstractMeasure.unitsZPowNeg_mul_unitsZPowNeg`: the product of the functions `unitsZPowNeg` of
  weights `k` and `l` is the one of weight `k + l`, if `S` has continuous multiplication.
* `AbstractMeasure.unitsZPowNeg_apply_natCast`: the values at natural numbers, in a division ring.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, §3.5.3,
  Remark 3.31 and Corollary 3.32.
-/

public noncomputable section

open ContinuousMap TopologicalSpace

namespace PadicInt

variable (p : ℕ) [Fact p.Prime]

/-- The clopen subset of invertible p-adic integers. -/
def unitsClopen : Clopens ℤ_[p] where
  carrier := {x | IsUnit x}
  isClopen' := by
    have h : {x : ℤ_[p] | IsUnit x} = (multiplesClopen p : Set ℤ_[p])ᶜ := by
      ext x
      simp only [Set.mem_ofPred, Set.mem_compl_iff, SetLike.mem_coe, mem_multiplesClopen_iff,
        ← not_isUnit_iff_dvd, not_not]
    rw [h]
    exact (multiplesClopen p).isClopen.compl

/-- Membership in the unit locus is invertibility. -/
@[simp]
theorem mem_unitsClopen {x : ℤ_[p]} : x ∈ unitsClopen p ↔ IsUnit x := Iff.rfl

/-- The value map identifies the p-adic unit group with the clopen unit locus. -/
def unitsHomeomorphIsUnit : ℤ_[p]ˣ ≃ₜ unitsClopen p := by
  let e : ℤ_[p]ˣ ≃ unitsClopen p :=
    { toFun := fun u ↦ ⟨u, u.isUnit⟩
      invFun := fun x ↦ x.property.unit
      left_inv := fun u ↦ Units.val_injective (IsUnit.unit_spec u.isUnit)
      right_inv := fun x ↦ Subtype.ext (IsUnit.unit_spec x.property) }
  exact Continuous.homeoOfEquivCompactToT2 (f := e) (Units.continuous_val.subtype_mk _)

/-- The homeomorphism to the unit locus preserves underlying p-adic values. -/
@[simp]
theorem unitsHomeomorphIsUnit_apply (u : ℤ_[p]ˣ) :
    unitsHomeomorphIsUnit p u = ⟨u, (mem_unitsClopen p).mpr u.isUnit⟩ := (rfl)

/-- The inverse homeomorphism preserves underlying p-adic values. -/
@[simp]
theorem unitsHomeomorphIsUnit_symm_apply (x : unitsClopen p) :
    ((unitsHomeomorphIsUnit p).symm x : ℤ_[p]) = x :=
  IsUnit.unit_spec x.property

end PadicInt

/-! ### Integer powers of the coordinate on the units -/

namespace AbstractMeasure

variable (p : ℕ) [Fact p.Prime] (S : Type*) [Semiring S] [TopologicalSpace S] [Algebra ℤ_[p] S]
  [ContinuousSMul ℤ_[p] S]

/-- The continuous function `x ↦ x ^ (-k)` on `ℤ_pˣ`, extended by `0` on `pℤ_p`, for an integer
`k`, with values in a `ℤ_p`-algebra `S` with continuous scalar multiplication. -/
def unitsZPowNeg (k : ℤ) : C(ℤ_[p], S) :=
  (⟨algebraMap ℤ_[p] S, continuous_algebraMap ℤ_[p] S⟩ : C(ℤ_[p], S)).comp <|
    zeroExtendClopen ℤ_[p] (PadicInt.unitsClopen p) <|
      (⟨fun u ↦ ↑(u ^ (-k)), Units.continuous_val.comp (continuous_zpow (-k))⟩ :
        C(ℤ_[p]ˣ, ℤ_[p])).comp (PadicInt.unitsHomeomorphIsUnit p).symm.toContinuousMap

variable {p S}

/-- At a unit `u`, the function `unitsZPowNeg p S k` is the image of `u ^ (-k)`. -/
@[simp]
theorem unitsZPowNeg_unit (k : ℤ) (u : ℤ_[p]ˣ) :
    unitsZPowNeg p S k u = algebraMap ℤ_[p] S ↑(u ^ (-k)) := by
  have hu : (PadicInt.unitsHomeomorphIsUnit p).symm
      ⟨u, (PadicInt.mem_unitsClopen p).mpr u.isUnit⟩ = u := by
    rw [← PadicInt.unitsHomeomorphIsUnit_apply, Homeomorph.symm_apply_apply]
  simp [unitsZPowNeg, hu]

/-- At `x` with `hx : IsUnit x`, the function `unitsZPowNeg p S k` is the image of `x ^ (-k)`. -/
@[simp low]
theorem unitsZPowNeg_of_isUnit (k : ℤ) {x : ℤ_[p]} (hx : IsUnit x) :
    unitsZPowNeg p S k x = algebraMap ℤ_[p] S ↑(hx.unit ^ (-k)) := by
  rw [← unitsZPowNeg_unit, hx.unit_spec]

/-- At a nonunit, the function `unitsZPowNeg p S k` vanishes, for every integer `k`. -/
@[simp]
theorem unitsZPowNeg_of_not_isUnit (k : ℤ) {x : ℤ_[p]} (hx : ¬IsUnit x) :
    unitsZPowNeg p S k x = 0 := by
  simp [unitsZPowNeg, hx]

/-- On `pℤ_p`, the function `unitsZPowNeg p S k` vanishes, for every integer `k`. -/
@[simp]
theorem unitsZPowNeg_of_dvd (k : ℤ) {x : ℤ_[p]} (hx : (p : ℤ_[p]) ∣ x) : unitsZPowNeg p S k x = 0 :=
  unitsZPowNeg_of_not_isUnit k (PadicInt.not_isUnit_iff_dvd.mpr hx)

/-- The function `unitsZPowNeg p S k` has the value `(-1) ^ k` at `-1`. -/
@[simp]
theorem unitsZPowNeg_apply_neg_one (k : ℤ) :
    unitsZPowNeg p S k (-1) = algebraMap ℤ_[p] S ↑((-1 : ℤ_[p]ˣ) ^ k) := by
  simpa only [Units.val_neg, Units.val_one, zpow_neg, ← inv_zpow, inv_neg_one] using
    unitsZPowNeg_unit (S := S) k (-1 : ℤ_[p]ˣ)

/-- If `S` has continuous multiplication, the product of the functions `unitsZPowNeg` of weights `k`
and `l` is the one of weight `k + l`. -/
theorem unitsZPowNeg_mul_unitsZPowNeg [ContinuousMul S] (k l : ℤ) :
    unitsZPowNeg p S k * unitsZPowNeg p S l = unitsZPowNeg p S (k + l) :=
  DFunLike.ext_units (fun _ ↦ by simp [add_comm k, zpow_add]) fun _ hx ↦ by simp [hx]

/-- With values in a division ring `K`, the function `unitsZPowNeg p K k` sends a natural number `a`
to `a ^ (-k)` if `p` does not divide `a`, and to `0` if it does. -/
theorem unitsZPowNeg_apply_natCast {K : Type*} [DivisionRing K] [TopologicalSpace K]
    [Algebra ℤ_[p] K] [ContinuousSMul ℤ_[p] K] (k : ℤ) (a : ℕ) :
    unitsZPowNeg p K k a = if p ∣ a then 0 else (a : K) ^ (-k) := by
  split_ifs with ha
  · exact unitsZPowNeg_of_not_isUnit k (PadicInt.isUnit_natCast_iff.not_left.mpr ha)
  · obtain ⟨u, hu⟩ := PadicInt.isUnit_natCast_iff.mpr ha
    rw [← hu, unitsZPowNeg_unit, ← map_natCast (algebraMap ℤ_[p] K), ← hu]
    simpa only [Units.coe_map, Units.val_zpow_eq_zpow_val, MonoidHom.coe_ofClass] using
      congrArg Units.val (map_zpow (Units.map (algebraMap ℤ_[p] K : ℤ_[p] →* K)) u (-k))

end AbstractMeasure

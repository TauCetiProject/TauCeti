/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Data.Set.Operations
import Mathlib.Algebra.Group.Commute.Units
import TauCeti.Algebra.Group.Units.Basic

/-!
# Images of units under monoid homomorphisms

Mathlib's `map_units_inv` says that a monoid homomorphism to a division monoid sends the inverse of
a unit to the inverse of its image. This file gives the same statement for all integer powers.
For a homomorphism to an arbitrary monoid, the images of a unit and of its inverse are still
mutually inverse, and this file records two consequences for those images themselves, without
passing to `Units.map`.

Finally, let `v` be a unit in the range of a homomorphism `f` such that `v⁻¹` is not in the range.
An equation `v ^ m * f u = f b * v ^ n`, with `u` a unit and `f b` commuting with `v`, then forces
`n ≤ m`. This applies to the image `v` of a nonunit if `f` is injective, or more generally if `f`
sends only units to `1`. In the injective case no nonzero integer power of `v` is the image of a
unit.

## Main results

* `map_units_zpow`: `f ↑(u ^ n) = f u ^ n` for a unit `u` and an integer `n`.
* `map_units_inv_eq_one_iff`: `f` sends `u⁻¹` to one exactly when it sends `u` to one.
* `map_units_mul_inv_cancel_left`: cancellation of `f u` against `f u⁻¹` in a longer product.
* `TauCeti.val_inv_notMem_range_of_forall_isUnit`, `Function.Injective.val_inv_notMem_range`: if
  only units are sent to `1`, in particular if the homomorphism is injective, and a nonunit has a
  unit `v` as its image, then `v⁻¹` is not in the range.
* `TauCeti.le_of_val_zpow_mul_map_eq`: the comparison of exponents, for a unit `v` in the range whose
  inverse is not in the range.
* `Function.Injective.eq_zero_of_map_eq_val_zpow`: a power `v ^ n` of the image `v` of a nonunit is
  the image of a unit only for `n = 0`, if the homomorphism is injective.
-/

public section

/-- A monoid homomorphism to a division monoid commutes with integer powers of units. -/
@[to_additive (attr := simp) /-- An additive monoid homomorphism to a subtraction monoid commutes
with integer multiples of additive units. -/]
theorem map_units_zpow {F M α : Type*} [Monoid M] [DivisionMonoid α] [FunLike F M α]
    [MonoidHomClass F M α] (f : F) (u : Mˣ) (n : ℤ) : f ↑(u ^ n) = f u ^ n :=
  ((f : M →* α).comp (Units.coeHom M)).map_zpow u n

variable {M N F : Type*} [Monoid M] [Monoid N] [FunLike F M N] [MonoidHomClass F M N]

/-- A monoid homomorphism sends the inverse of a unit to one exactly when it sends the unit to
one. -/
@[simp]
theorem map_units_inv_eq_one_iff {f : F} {u : Mˣ} : f ↑u⁻¹ = 1 ↔ f ↑u = 1 := by
  have h : f ↑u⁻¹ * f ↑u = 1 := by rw [← map_mul, u.inv_mul, map_one]
  exact ⟨fun hu => by rwa [hu, one_mul] at h, fun hu => by rwa [hu, mul_one] at h⟩

/-- The image of a unit cancels against the image of its inverse. -/
theorem map_units_mul_inv_cancel_left (f : F) (u : Mˣ) (x : N) : f ↑u * (f ↑u⁻¹ * x) = x := by
  rw [← mul_assoc, ← map_mul, u.mul_inv, map_one, one_mul]

namespace TauCeti

/-- Let a monoid homomorphism `f` send a nonunit `a` to a unit `v`. If only units are sent to `1`,
then `v⁻¹` is not in the range of `f`. -/
theorem val_inv_notMem_range_of_forall_isUnit {f : F} (hf : ∀ x, f x = 1 → IsUnit x) {a : M}
    (ha : ¬IsUnit a) {v : Nˣ} (hv : f a = v) : (↑v⁻¹ : N) ∉ Set.range f := by
  rintro ⟨b, hb⟩
  exact ha (isUnit_of_isUnit_mul_of_isUnit_mul (y := b)
    (hf _ (by rw [map_mul, hb, hv, v.inv_mul])) (hf _ (by rw [map_mul, hb, hv, v.mul_inv])))

/-- Let `v` be a unit in the range of a monoid homomorphism `f` whose inverse is not in the range.
If `v ^ m * f u = f b * v ^ n` for a unit `u`, and `f b` commutes with `v`, then `n ≤ m`. -/
theorem le_of_val_zpow_mul_map_eq {f : F} {a : M} {v : Nˣ} (hv : f a = v)
    (hv' : (↑v⁻¹ : N) ∉ Set.range f) {m n : ℤ} {u b : M} (hu : IsUnit u) (hb : Commute (f b) v)
    (h : ↑(v ^ m) * f u = f b * ↑(v ^ n)) : n ≤ m := by
  -- Otherwise `f u = v * f (a ^ k * b)` for `k = n - m - 1 ≥ 0`, so `v⁻¹ = f (a ^ k * b * u⁻¹)`.
  by_contra hlt
  obtain ⟨u, rfl⟩ := hu
  have hpow : v ^ m * (v * v ^ (n - m - 1)) = v ^ n := by
    rw [← zpow_one_add, ← zpow_add]
    congr 1
    omega
  have hfu : f u = v * f (a ^ (n - m - 1).toNat * b) := by
    rw [← (v ^ m).mul_right_inj, h, (hb.units_zpow_right n).eq, ← hpow, map_mul,
      map_pow_toNat_eq_val_zpow f hv (by omega)]
    simp only [Units.val_mul, mul_assoc]
  refine hv' ⟨a ^ (n - m - 1).toNat * b * ↑u⁻¹, Units.eq_inv_of_mul_eq_one_left ?_⟩
  rw [map_mul, ← mul_assoc, ← hfu, ← map_mul, u.mul_inv, map_one]

end TauCeti

/-- If an injective monoid homomorphism sends a nonunit to a unit `v`, then `v⁻¹` is not in its
range. -/
theorem Function.Injective.val_inv_notMem_range {f : F} (hf : Function.Injective f) {a : M}
    (ha : ¬IsUnit a) {v : Nˣ} (hv : f a = v) : (↑v⁻¹ : N) ∉ Set.range f :=
  TauCeti.val_inv_notMem_range_of_forall_isUnit
    (fun _ hx ↦ hf (hx.trans (map_one f).symm) ▸ isUnit_one) ha hv

/-- Let an injective monoid homomorphism send a nonunit `a` to a unit `v`. An integer power of `v`
is the image of a unit only if the exponent is zero. -/
theorem Function.Injective.eq_zero_of_map_eq_val_zpow {f : F} (hf : Function.Injective f) {a : M}
    {v : Nˣ} (hv : f a = v) (ha : ¬IsUnit a) {b : M} (hb : IsUnit b) {n : ℤ}
    (h : f b = ↑(v ^ n)) : n = 0 := by
  have hv' := hf.val_inv_notMem_range ha hv
  refine Int.le_antisymm (TauCeti.le_of_val_zpow_mul_map_eq hv hv' (b := 1) hb ?_ ?_)
    (TauCeti.le_of_val_zpow_mul_map_eq hv hv' (b := b) isUnit_one ?_ ?_)
  · rw [map_one]
    exact .one_left _
  · simp [h]
  · rw [h]
    exact .units_zpow_left (.refl _) n
  · simp [h]

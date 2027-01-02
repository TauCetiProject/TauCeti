/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Group.Commute.Units

/-!
# Units in monoids

This file lifts units in the range of a local monoid homomorphism to units of its source, and
units whose inverses also lie in the range of an injective monoid homomorphism.
It also rewrites a strictly negative integer power of a product `a * b` with `a` a unit as an
inverse monomial with consecutive natural exponents, which lets the negative half of a bilateral
sum over integer powers be expressed as a sum over natural numbers without requiring a zero in the
ambient monoid. The nonnegative half is `TauCeti.mul_pow_mul_eq_pow_succ_mul_pow` in
`TauCeti.Algebra.Group.Pow`.

## Main results

* `TauCeti.mem_range_iff_exists_units_map_eq`: a unit lies in the range of a local monoid
  homomorphism exactly when it is the image of a unit under `Units.map`.
* `TauCeti.exists_units_map_eq_of_mem_range`: a unit which lies, together with its inverse, in the
  range of an injective monoid homomorphism is the image of a unit under `Units.map`.
* `TauCeti.isUnit_of_isUnit_mul_of_isUnit_mul`: in any monoid, if `y * x` and `x * y` are both
  units, then `x` is a unit.
* `TauCeti.isUnit_zpow_iff` and `TauCeti.isAddUnit_zsmul_iff`: in a division monoid, a nonzero
  integer power `a ^ k` is a unit if and only if `a` is.
* `TauCeti.map_pow_toNat_eq_val_zpow`: a monoid homomorphism sending `r` to a unit `u` sends
  `r ^ k.toNat` to `u ^ k` for every integer `k ≥ 0`.
* `Units.map_inv_eq_mul_of_map_eq_mul`: a monoid morphism that sends a unit `u` to `A u * B u`
  sends `u⁻¹` to `B u⁻¹ * A u⁻¹`.
* `Units.mul_mul_inv_eq_iff_eq_of_commute`: for `z` commuting with a unit `u`, the conjugate of
  `a` by `u` equals `z` exactly when `a` does.
* `Units.inv_mul_cancel_comm`: in a commutative monoid, `u⁻¹ * a * u = a` for a unit `u`.
* `Units.inv_pow_mul_eq_iff_eq_pow_mul`: for a unit `u`, `u⁻¹ ^ n * a = b ↔ a = u ^ n * b`,
  the cancellation used to read off the coefficient laws of a change of Weierstrass variables.
* `Units.map_coeHom_bijective`: `Units.map (Units.coeHom M) : Mˣˣ →* Mˣ` is bijective: it is
  the inverse of Mathlib's `toUnits : Mˣ ≃* Mˣˣ`.
* `Units.val_inv_mul_mul_mul_eq_one`: if `(a : M) = z`, then `(l * a)⁻¹ * l * z = 1`.
* `Units.val_inv_mul_mul_inv_mul_eq_one`: if `(a : M) = z` and `l ^ 2 * z = b`, then
  `(l * a)⁻¹ * l⁻¹ * b = 1`.
* `Units.smul_mul_inv_smul`: `(c • a) * (c⁻¹ • b) = a * b` for a unit `c`.
* `Units.val_zpow_smul_val_zpow_smul`: successive scalar actions by integer powers of a unit
  combine by adding the exponents.
* `Units.mul_unit_mul_eq_iff_mul_inv_mul_eq`: in a Dedekind-finite monoid, for any unit `K : Mˣ`,
  `B * K * A = K ↔ A * K⁻¹ * B = K⁻¹`.
* `Units.val_zpow_eq_pow_toNat`: for a nonnegative integer exponent `a`, `((u ^ a : Mˣ) : M)`
  equals `(u : M) ^ a.toNat`.
* `Units.mul_zpow_mul_zpow`: multiplying two elements scaled on the right by integer powers of
  a unit `x` moves the first power past the middle factor by conjugation.
* `IsUnit.mul_zpow_neg_natCast_succ_mul`: negative product powers give inverse monomials.
* `TauCeti.funext_units`, `DFunLike.ext_units`: maps on a monoid agreeing at units and nonunits are
  equal.
-/

public section

namespace TauCeti

/-- A unit in the range of a local monoid homomorphism comes from a unit of the source. -/
theorem mem_range_iff_exists_units_map_eq {M N F : Type*} [Monoid M] [Monoid N]
    [FunLike F M N] [MonoidHomClass F M N] (f : F) [IsLocalHom f] (u : Nˣ) :
    (u : N) ∈ Set.range f ↔ ∃ a : Mˣ, Units.map (f : M →* N) a = u :=
  ⟨fun ⟨a, ha⟩ ↦ ⟨(IsUnit.of_map f a (ha ▸ u.isUnit)).unit, Units.ext (by simp [ha])⟩,
    fun ⟨a, ha⟩ ↦ ⟨a, by simp [← ha]⟩⟩

/-- A unit which lies, together with its inverse, in the range of an injective monoid
homomorphism comes from a unit of the source. -/
theorem exists_units_map_eq_of_mem_range {M N F : Type*} [Monoid M] [Monoid N]
    [FunLike F M N] [MonoidHomClass F M N] {f : F} (hf : Function.Injective f) {u : Nˣ}
    (hu : (u : N) ∈ Set.range f) (hu' : ((u⁻¹ : Nˣ) : N) ∈ Set.range f) :
    ∃ a : Mˣ, Units.map (f : M →* N) a = u := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hu'
  exact ⟨⟨a, b, hf (by simp [ha, hb]), hf (by simp [ha, hb])⟩, Units.ext (by simpa using ha)⟩

/-- In any monoid, if both `y * x` and `x * y` are units, then `x` is a unit. -/
@[to_additive /-- In any additive monoid, if both `y + x` and `x + y` are additive units, then `x`
is an additive unit. -/]
theorem isUnit_of_isUnit_mul_of_isUnit_mul {M : Type*} [Monoid M] {x y : M}
    (h₁ : IsUnit (y * x)) (h₂ : IsUnit (x * y)) : IsUnit x := by
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨v, hv⟩ := h₂
  exact isUnit_iff_exists_and_exists.2
    ⟨⟨y * ↑v⁻¹, by rw [← mul_assoc, ← hv, v.mul_inv]⟩,
     ⟨↑u⁻¹ * y, by rw [mul_assoc, ← hu, u.inv_mul]⟩⟩

/-- In a division monoid, a nonzero integer power `a ^ k` is a unit if and only if `a` is. -/
@[to_additive (attr := simp) /-- In a subtraction monoid, a nonzero integer multiple `k • a` is an
additive unit if and only if `a` is. -/]
theorem isUnit_zpow_iff {M : Type*} [DivisionMonoid M] {a : M} {k : ℤ} (hk : k ≠ 0) :
    IsUnit (a ^ k) ↔ IsUnit a := by
  cases k with
  | ofNat n => simpa using isUnit_pow_iff (Int.ofNat_ne_zero.mp hk)
  | negSucc n =>
    rw [zpow_negSucc]
    exact ⟨fun h ↦ (isUnit_pow_iff n.succ_ne_zero).1 (inv_inv (a ^ (n + 1)) ▸ h.inv),
      fun h ↦ (h.pow (n + 1)).inv⟩

/-- A monoid homomorphism sending `r` to the unit `u` sends the natural power `r ^ k.toNat` to the
integral power `u ^ k`, for every integer `k ≥ 0`. -/
theorem map_pow_toNat_eq_val_zpow {M N F : Type*} [Monoid M] [Monoid N] [FunLike F M N]
    [MonoidHomClass F M N] (f : F) {r : M} {u : Nˣ} (h : f r = u) {k : ℤ} (hk : 0 ≤ k) :
    f (r ^ k.toNat) = ((u ^ k : Nˣ) : N) := by
  rw [map_pow, h, ← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.toNat_of_nonneg hk]

/-- Dependent functions on a monoid are equal if they agree at the units and at the nonunits. -/
theorem funext_units {M : Type*} [Monoid M] {X : M → Sort*} {f g : ∀ x, X x}
    (h : ∀ u : Mˣ, f u = g u) (h₀ : ∀ x, ¬IsUnit x → f x = g x) : f = g :=
  funext fun x ↦ (em (IsUnit x)).elim (fun ⟨u, hu⟩ ↦ hu ▸ h u) (h₀ x)

end TauCeti

namespace Units

/-- Conjugating by `b` and then by `a` gives conjugation by `a * b`. -/
theorem conj_conj {M : Type*} [Monoid M] (a b : Mˣ) (y : M) :
    a.val * (b.val * y * ↑(b⁻¹)) * ↑(a⁻¹) = (a * b).val * y * ↑((a * b)⁻¹) := by
  simp only [mul_inv_rev, Units.val_mul, mul_assoc]

/-- A monoid homomorphism maps a unit to another unit when it maps their values. -/
theorem map_eq_of_val_eq {A B G : Type*} [Monoid A] [Monoid B] [FunLike G A B]
    [MonoidHomClass G A B] {g : G} {u : Aˣ} {v : Bˣ} (h : g u = v) :
    Units.map (g : A →* B) u = v :=
  Units.ext (by simpa only [Units.coe_map, MonoidHom.coe_ofClass] using h)

/-- A monoid homomorphism sending a unit `u` to a unit `v` sends `u ^ k` to `v ^ k`. -/
theorem map_val_zpow {A B G : Type*} [Monoid A] [Monoid B] [FunLike G A B]
    [MonoidHomClass G A B] {g : G} {u : Aˣ} {v : Bˣ} (h : g u = v) (k : ℤ) :
    g ((u ^ k : Aˣ) : A) = ((v ^ k : Bˣ) : B) := by
  rw [← map_eq_of_val_eq h, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass]

/-- If a monoid morphism `F` sends a unit `u` to `A u * B u`, then it sends `u⁻¹` to
`B u⁻¹ * A u⁻¹`. -/
theorem map_inv_eq_mul_of_map_eq_mul {G M N : Type*} [Monoid M] [Monoid N]
    [FunLike G M N] [MonoidHomClass G M N] (F A B : G) (u : Mˣ) (h : F u = A u * B u) :
    F ↑u⁻¹ = B ↑u⁻¹ * A ↑u⁻¹ := by
  have hu : Units.map (F : M →* N) u = Units.map (A : M →* N) u * Units.map (B : M →* N) u :=
    Units.ext h
  simpa using congrArg (fun v : Nˣ => ((v⁻¹ : Nˣ) : N)) hu


/-- `Units.map (Units.coeHom M) : Mˣˣ →* Mˣ` is bijective, being the inverse of Mathlib's
`toUnits : Mˣ ≃* Mˣˣ`: the units of the group `Mˣ` are the units of `M`. -/
theorem map_coeHom_bijective (M : Type*) [Monoid M] : Function.Bijective (map (coeHom M)) := by
  have h : ⇑(map (coeHom M)) = (toUnits (G := Mˣ)).symm := funext fun x => by
    ext; simp [toUnits_symm_apply]
  exact h ▸ (toUnits (G := Mˣ)).symm.bijective

/-- For an element `z` commuting with a unit `u`, the conjugate of `a` by `u` equals `z` exactly
when `a` does. -/
theorem mul_mul_inv_eq_iff_eq_of_commute {A : Type*} [Monoid A] {a z : A} (u : Aˣ)
    (hz : Commute z u) : (u : A) * a * ↑u⁻¹ = z ↔ a = z := by
  rw [Units.mul_inv_eq_iff_eq_mul, hz.eq, Units.mul_right_inj]

/-- In a commutative monoid, conjugation by a unit is trivial: `u⁻¹ * a * u = a`. -/
@[simp]
theorem inv_mul_cancel_comm {M : Type*} [CommMonoid M] (u : Mˣ) (a : M) :
    (↑u⁻¹ : M) * a * u = a :=
  Units.commute_iff_inv_mul_cancel.mp (.all _ _)

/-- Multiplication by the `n`-th power of the inverse of a unit `u` is undone by multiplication by
`u ^ n`: `u⁻¹ ^ n * a = b` exactly when `a = u ^ n * b`. -/
theorem inv_pow_mul_eq_iff_eq_pow_mul {M : Type*} [Monoid M] (u : Mˣ) (n : ℕ) {a b : M} :
    (↑u⁻¹ : M) ^ n * a = b ↔ a = (u : M) ^ n * b := by
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow,
    Units.inv_mul_eq_iff_eq_mul]

/-- If `(a : M) = z`, then `(l * a)⁻¹ * l * z = 1`. -/
theorem val_inv_mul_mul_mul_eq_one {M : Type*} [Monoid M] (a l : Mˣ) {z : M} (ha : (a : M) = z) :
    (↑(l * a)⁻¹ : M) * (l : M) * z = 1 := by
  rw [← ha, mul_assoc, ← Units.val_mul, Units.inv_mul]

/-- If `(a : M) = z` and `l ^ 2 * z = b`, then `(l * a)⁻¹ * l⁻¹ * b = 1`. -/
theorem val_inv_mul_mul_inv_mul_eq_one {M : Type*} [Monoid M] (a l : Mˣ) {z b : M}
    (ha : (a : M) = z) (hl : (l : M) ^ 2 * z = b) :
    (↑(l * a)⁻¹ : M) * (↑l⁻¹ : M) * b = 1 := by
  have h : (l * a)⁻¹ * l⁻¹ * (l ^ 2 * a) = 1 := by
    simp [sq, mul_assoc]
  simpa only [ha, hl, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one] using
    congrArg Units.val h

/-- Scaling the left factor by a unit `c` and the right factor by `c⁻¹` leaves a product
unchanged. -/
theorem smul_mul_inv_smul {M α : Type*} [Monoid M] [Mul α] [MulAction M α]
    [IsScalarTower M α α] [SMulCommClass M α α] (c : Mˣ) (a b : α) :
    (c • a) * (c⁻¹ • b) = a * b := by
  rw [Units.smul_def, Units.smul_def, smul_mul_smul_comm, Units.mul_inv, one_smul]

/-- The value of an integer power of a unit factors at any intermediate exponent. -/
theorem val_zpow_eq_val_zpow_mul_val_zpow_sub {M : Type*} [Monoid M] (u : Mˣ) (k i : ℤ) :
    ((u ^ k : Mˣ) : M) = ((u ^ i : Mˣ) : M) * ((u ^ (k - i) : Mˣ) : M) := by
  rw [← val_mul, ← zpow_add, show i + (k - i) = k by omega]

/-- Successive scalar actions by integer powers of a unit `u` combine by adding the exponents. -/
theorem val_zpow_smul_val_zpow_smul {M α : Type*} [Monoid M] [MulAction M α]
    (u : Mˣ) (m n : ℤ) (x : α) :
    ((u ^ m : Mˣ) : M) • ((u ^ n : Mˣ) : M) • x = ((u ^ (m + n) : Mˣ) : M) • x := by
  rw [smul_smul, ← Units.val_mul, ← zpow_add]

/-- In a Dedekind-finite monoid, `B * K * A = K` holds if and only if `A * K⁻¹ * B = K⁻¹`,
for any unit `K : Mˣ`. -/
theorem mul_unit_mul_eq_iff_mul_inv_mul_eq {M : Type*} [Monoid M] [IsDedekindFiniteMonoid M]
    (K : Mˣ) {A B : M} : B * (K : M) * A = K ↔ A * (↑K⁻¹ : M) * B = ↑K⁻¹ := by
  constructor <;> intro h
  · have h1 : A * (↑K⁻¹ * B * K) = 1 := _root_.mul_eq_one_comm.mp <| by
      rw [mul_assoc, mul_assoc, ← mul_assoc B, h, Units.inv_mul]
    calc A * ↑K⁻¹ * B = A * (↑K⁻¹ * B * K) * ↑K⁻¹ := by
          simp only [mul_assoc, Units.mul_inv, mul_one]
      _ = ↑K⁻¹ := by rw [h1, one_mul]
  · have h1 : B * (K * A * ↑K⁻¹) = 1 := _root_.mul_eq_one_comm.mp <| by
      rw [mul_assoc, mul_assoc, ← mul_assoc A, h, Units.mul_inv]
    calc B * K * A = B * (K * A * ↑K⁻¹) * K := by simp only [mul_assoc, Units.inv_mul, mul_one]
      _ = K := by rw [h1, one_mul]

/-- For a nonnegative integer exponent, the coercion of an integer power of a unit equals the
corresponding natural-number power of its underlying element. -/
theorem val_zpow_eq_pow_toNat {M : Type*} [Monoid M] (u : Mˣ) {a : ℤ} (ha : 0 ≤ a) :
    ((u ^ a : Mˣ) : M) = (u : M) ^ a.toNat := by
  simpa only [← zpow_natCast, Int.toNat_of_nonneg ha] using Units.val_pow_eq_pow_val u a.toNat

/-- Multiplying two elements scaled on the right by integer powers of a unit `x` moves the
first power past the middle factor by conjugation. -/
theorem mul_zpow_mul_zpow {M : Type*} [Monoid M] (x : Mˣ) (a b : M) (i j : ℤ) :
    (a * ↑(x ^ i)) * (b * ↑(x ^ j)) =
      (a * (↑(x ^ i) * b * ↑(x ^ (-i)))) * ↑(x ^ (i + j)) := by
  simp only [zpow_add, zpow_neg, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]

end Units

namespace IsUnit

/-- In a commutative division monoid, a strictly negative power of a product `a * b` with `a` a
unit, multiplied by `a`, is the inverse of the monomial with the consecutive exponents exchanged.
The second factor `b` need not be a unit. -/
theorem mul_zpow_neg_natCast_succ_mul {M : Type*} [DivisionCommMonoid M] {a : M}
    (ha : IsUnit a) (b : M) (n : ℕ) :
    (a * b) ^ (-((n : ℤ) + 1)) * a = (b ^ (n + 1) * a ^ n)⁻¹ := by
  -- Split one factor `a` off the positive power, so that it cancels against the trailing `a`.
  have h : (a * b) ^ (n + 1) = b ^ (n + 1) * a ^ n * a := by
    rw [mul_pow, pow_succ a, mul_comm, mul_assoc]
  rw [← Int.negSucc_eq, zpow_negSucc, h, mul_inv, ha.inv_mul_cancel_right]

end IsUnit

/-- Bundled dependent maps on a monoid are equal if they agree at the units and at the nonunits. -/
theorem DFunLike.ext_units {F M : Type*} {X : M → Sort*} [Monoid M] [DFunLike F M X] {f g : F}
    (h : ∀ u : Mˣ, f u = g u) (h₀ : ∀ x, ¬IsUnit x → f x = g x) : f = g :=
  DFunLike.ext' (TauCeti.funext_units h h₀)

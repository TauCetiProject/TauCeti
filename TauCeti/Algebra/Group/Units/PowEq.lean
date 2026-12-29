/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Commute.Units
public import Mathlib.Algebra.GroupWithZero.Hom
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# The roots of a unit

In a monoid `M`, for `n ≠ 0`, every root of `x ^ n = u` with `u` a unit is a unit, by
Mathlib's `isUnit_pow_iff`. Thus the roots of `x ^ n = u` in `M` are the roots of `y ^ n = u` in the
unit group `Mˣ`, and the two sets have the same cardinality. This reduces a count of roots in a
monoid with zero, such as a finite field, to a count in its unit group, where group theory
applies. Likewise a unit is an `n`-th root of unity in `M` exactly when it is one in `Mˣ`.

In a group with zero the only element that is not a unit is `0`, which is its own `n`-th root for
`n ≠ 0`. So if the units have `n`-th roots in a monoid with zero, all elements do.

## Main results

* `Units.natCard_pow_eq_val`: `Nat.card {x : M // x ^ n = u} = Nat.card {y : Mˣ // y ^ n = u}`
  for `n ≠ 0`.
* `Units.val_pow_eq_one`: `(u : M) ^ n = 1 ↔ u ^ n = 1` for a unit `u` and every `n`.
* `TauCeti.exists_pow_eq_map_of_forall_isUnit`: for `n ≠ 0` and a map `f` from a group with zero to
  a monoid with zero with `f 0 = 0`, if `f a` has an `n`-th root for every unit `a`, it has one for
  every `a`.
-/

public section

/-- **The roots of a unit are units.** In a monoid `M`, for `n ≠ 0`, every root of `x ^ n = u`
with `u` a unit is a unit (Mathlib's `isUnit_pow_iff`). Thus the roots of `x ^ n = u` in `M` are as
many as the roots of `y ^ n = u` in `Mˣ`. -/
theorem Units.natCard_pow_eq_val {M : Type*} [Monoid M] {n : ℕ} (hn : n ≠ 0) (u : Mˣ) :
    Nat.card {x : M // x ^ n = u} = Nat.card {y : Mˣ // y ^ n = u} :=
  Nat.card_congr <| .symm <| .ofBijective
    (fun y => ⟨(y.val : M), by rw [← val_pow_eq_pow_val, y.property]⟩)
    ⟨fun _ _ h => Subtype.ext <| Units.ext <| congrArg Subtype.val h, fun x =>
      have hx : IsUnit x.val := (isUnit_pow_iff hn).mp (by rw [x.property]; exact u.isUnit)
      ⟨⟨hx.unit, Units.ext <| by rw [val_pow_eq_pow_val, IsUnit.unit_spec, x.property]⟩,
        Subtype.ext hx.unit_spec⟩⟩

/-- **A unit is an `n`-th root of unity in `M` exactly when it is one in `Mˣ`**: the value of
`u ^ n` is `(u : M) ^ n`, and only the unit `1` has value `1`. -/
@[to_additive /-- An additive unit `u` has `n • (u : M) = 0` exactly when `n • u = 0` in the
additive units of `M`. -/]
theorem Units.val_pow_eq_one {M : Type*} [Monoid M] {u : Mˣ} {n : ℕ} :
    (u : M) ^ n = 1 ↔ u ^ n = 1 := by
  rw [← val_pow_eq_pow_val, val_eq_one]

/-- **Roots of all elements from roots of units.** Let `f` be a map from a group with zero to a
monoid with zero with `f 0 = 0`, for instance a homomorphism of fields, and let `n ≠ 0`. If `f a`
has an `n`-th root for every unit `a`, then it has one for every `a`. -/
theorem TauCeti.exists_pow_eq_map_of_forall_isUnit {G₀ M₀ F : Type*} [GroupWithZero G₀]
    [MonoidWithZero M₀] [FunLike F G₀ M₀] [ZeroHomClass F G₀ M₀] {f : F} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ a : G₀, IsUnit a → ∃ x : M₀, x ^ n = f a) (a : G₀) : ∃ x : M₀, x ^ n = f a := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, by rw [map_zero, zero_pow hn]⟩
  · exact h a ha.isUnit

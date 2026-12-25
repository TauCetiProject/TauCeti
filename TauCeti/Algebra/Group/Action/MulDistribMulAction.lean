/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Irreducible.Lemmas

/-!
# Multiplicative distributive actions on monoids

A multiplicative distributive action of `G` on a monoid `A`, such as a `MulSemiringAction`, has
`g • (a * b) = g • a * g • b`. Read with `A` acting on itself by left multiplication, this is
`SMulDistribClass G A A`, the form taken by statements about semilinear actions on `A`-modules
when the module is `A` itself. Moreover, because two-sided inverses in a monoid are unique, any
`g : G` fixing a unit also fixes its inverse, so inclusion `FixedPoints.submonoid G B →* B`
reflects and preserves units. When `G` is a group, each `g • ·` is a multiplicative
automorphism of `A`, so it preserves irreducibility.

## Main results

* `TauCeti.smulDistribClass_self`: `SMulDistribClass G A A` for a `MulDistribMulAction G A`.
* `TauCeti.smul_val_inv_eq_of_smul_eq`: if `g` fixes a unit `u`, then `g` fixes `u⁻¹`.
* `TauCeti.smul_val_zpow_eq_of_smul_eq`: if `g` scales a unit `t` by a unit `u`, then `g` scales
  `t ^ c` by `u ^ c` for every integer `c`.
* `TauCeti.smul_val_zpow_eq_map_zpow_mul`: the corresponding scaling identity when the scalar is
  pushed forward along a monoid homomorphism `f : A →* B`.
* `TauCeti.isUnit_coe_fixedPoints_submonoid_iff`: inclusion `FixedPoints.submonoid G B →* B`
  reflects and preserves units.
* `TauCeti.commute_smul_smul_iff`: a multiplicative distributive group action preserves and reflects
  commuting pairs.
* `Irreducible.smul`: irreducibility is preserved by a multiplicative distributive group action.
-/

public section

namespace TauCeti

/-- A multiplicative distributive action of `G` on a monoid `A` distributes over the action of `A`
on itself by left multiplication. -/
instance smulDistribClass_self (G A : Type*) [Monoid G] [Monoid A] [MulDistribMulAction G A] :
    SMulDistribClass G A A :=
  ⟨smul_mul'⟩

/-- Acting on both elements by the same group element preserves and reflects commuting pairs. -/
@[simp]
theorem commute_smul_smul_iff {G A : Type*} [Group G] [Monoid A] [MulDistribMulAction G A] {g : G}
    {a b : A} : Commute (g • a) (g • b) ↔ Commute a b := by
  rw [commute_iff_eq, commute_iff_eq, ← smul_mul', ← smul_mul', smul_left_cancel_iff]

/-- If `g` fixes a unit `u : Bˣ` under a multiplicative action, `g` also fixes `u⁻¹`. -/
theorem smul_val_inv_eq_of_smul_eq {B G : Type*} [Monoid B] [Monoid G] [MulDistribMulAction G B]
    {u : Bˣ} {g : G} (hu : g • (u : B) = u) : g • (↑u⁻¹ : B) = ↑u⁻¹ :=
  Units.mul_eq_one_iff_eq_inv.mp <| by rw [← hu, ← smul_mul', Units.inv_mul, smul_one]

/-- If a multiplicative distributive action scales a unit `t : Bˣ` by a unit `u : Bˣ`, then it
scales `t ^ c` by `u ^ c` for every integer `c`. -/
theorem smul_val_zpow_eq_of_smul_eq {B G : Type*} [CommMonoid B] [Monoid G]
    [MulDistribMulAction G B] {u t : Bˣ} {g : G} (ht : g • (t : B) = (u : B) * t) (c : ℤ) :
    g • ((t ^ c : Bˣ) : B) = ((u ^ c : Bˣ) : B) * ((t ^ c : Bˣ) : B) := by
  have h1 : Units.map (MulDistribMulAction.toMonoidHom B g) t = u * t :=
    Units.ext <| by
      rw [Units.coe_map, MulDistribMulAction.toMonoidHom_apply, Units.val_mul]
      exact ht
  have hpow := congrArg Units.val (congrArg (· ^ c) h1)
  rw [← map_zpow, mul_zpow, Units.coe_map, MulDistribMulAction.toMonoidHom_apply,
    Units.val_mul] at hpow
  exact hpow

/-- If a multiplicative distributive action scales a unit `t : Bˣ` by `f u` for a monoid
homomorphism `f : A →* B` and a unit `u : Aˣ`, then it scales `t ^ c` by `f (u ^ c)` for every
integer `c`. -/
theorem smul_val_zpow_eq_map_zpow_mul {A B G : Type*} [Monoid A] [CommMonoid B] [Monoid G]
    [MulDistribMulAction G B] (f : A →* B) {u : Aˣ} {t : Bˣ} {g : G}
    (ht : g • (t : B) = f u * t) (c : ℤ) :
    g • ((t ^ c : Bˣ) : B) = f ((u ^ c : Aˣ) : A) * ((t ^ c : Bˣ) : B) := by
  have h := smul_val_zpow_eq_of_smul_eq (u := Units.map f u) (t := t)
    (by rw [Units.coe_map]; exact ht) c
  rw [← map_zpow, Units.coe_map] at h
  exact h

/-- Inclusion `FixedPoints.submonoid G B →* B` reflects and preserves units. -/
@[simp] theorem isUnit_coe_fixedPoints_submonoid_iff {B G : Type*} [Monoid B] [Monoid G]
    [MulDistribMulAction G B] {x : FixedPoints.submonoid G B} : IsUnit (x : B) ↔ IsUnit x :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨⟨x, ⟨↑u⁻¹, fun g ↦ smul_val_inv_eq_of_smul_eq (hu ▸ x.property g)⟩,
    Subtype.ext (by simp [← hu]), Subtype.ext (by simp [← hu])⟩, rfl⟩,
   fun ⟨u, hu⟩ ↦ ⟨⟨u.val, u.inv, congrArg Subtype.val u.val_inv, congrArg Subtype.val u.inv_val⟩,
    hu ▸ rfl⟩⟩

end TauCeti

/-- Irreducibility is preserved by a multiplicative distributive group action. -/
theorem Irreducible.smul {G A : Type*} [Group G] [Monoid A] [MulDistribMulAction G A]
    {a : A} (ha : Irreducible a) (g : G) : Irreducible (g • a) :=
  ha.map (MulDistribMulAction.toMulEquiv A g)

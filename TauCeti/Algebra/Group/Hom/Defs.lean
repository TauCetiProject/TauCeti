/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Algebra.Group.AddChar

/-!
# Multiplicative maps applied entrywise

Suppose that `u` sends sums to products. If `u 0` is a unit, then `u 0 = 1`.
For a homomorphism `ρ` into a group, the flow `ρ ∘ u` sends zero to one and
negation to inversion.

A multiplicative map applied entrywise to a scalar multiple `c • v` of a family gives
`f c • (f ∘ v)`. This is the scalar companion of Mathlib's `map_comp_mul` and `map_comp_pow`.

Composing a monoid homomorphism with an injective one does not change whether it is trivial.
This is the triviality companion of Mathlib's `MonoidHom.cancel_left`. If a monoid homomorphism has
finite image on a set, then so do its composites with homomorphisms out of its codomain.

A bare map from a monoid to an additive monoid that turns products into sums turns powers into
multiples. This is the unbundled form of `map_pow` for such maps, for use when the map is not
packaged as a homomorphism into `Multiplicative`. A multiplicative map that need not preserve `1`
still preserves positive powers.

For a group endomorphism `φ`, solutions to `φ y = a * y` differ by right multiplication by a
unique `φ`-fixed element.

## Main results

* `TauCeti.map_zero_eq_one_of_map_add_eq_mul_of_isUnit` gives the criterion at zero.
* `MonoidHom.map_flow_zero` gives `ρ (u 0) = 1`.
* `MonoidHom.map_flow_neg` gives `ρ (u (-t)) = (ρ (u t))⁻¹`.
* `TauCeti.map_comp_smul`: `f ∘ (c • v) = f c • (f ∘ v)`.
* `MonoidHom.comp_eq_one_iff`: for injective `g`, `g.comp f = 1 ↔ f = 1`.
* `MonoidHom.finite_image_comp`: if `f` has finite image on a set, then so does `g.comp f`.
* `TauCeti.map_pow_eq_nsmul_of_map_mul_eq_add`: if `u (g * h) = u g + u h` then
  `u (g ^ n) = n • u g`.
* `TauCeti.map_pow_succ`: for `f` in a `MulHomClass`, `f (a ^ (n + 1)) = f a ^ (n + 1)`.
* `MulHomClass.map_one_iff_one_mem_range` says that a multiplicative map preserves `1` exactly
  when `1` belongs to its range. The additive analogue is `AddHomClass.map_zero_iff_zero_mem_range`.
* `MonoidHom.map_inv_mul_eq_self_of_map_eq_mul` and
  `MonoidHom.map_eq_mul_iff_existsUnique_fixed`: transition-element invariance and unique-factor
  characterization for solutions of `φ y = a * y`.
-/

public section

namespace TauCeti

/-- A function that sends sums to products sends zero to one if its value at zero is a unit. -/
theorem map_zero_eq_one_of_map_add_eq_mul_of_isUnit {A M : Type*} [AddZeroClass A] [Monoid M]
    {u : A → M} (hm : ∀ s t, u (s + t) = u s * u t) (h : IsUnit (u 0)) : u 0 = 1 :=
  h.mul_left_cancel (by rw [← hm, add_zero, mul_one])

/-- A homomorphism into a group takes the value of an additive flow at zero to one. -/
theorem _root_.MonoidHom.map_flow_zero {A G H : Type*} [AddZeroClass A] [MulOne G] [Group H]
    (ρ : G →* H) {u : A → G} (hm : ∀ s t, u (s + t) = u s * u t) : ρ (u 0) = 1 := by
  exact map_zero_eq_one_of_map_add_eq_mul_of_isUnit (u := fun t ↦ ρ (u t))
    (fun s t ↦ by rw [hm, map_mul]) (Group.isUnit _)

/-- A homomorphism into a group takes negation of the flow parameter to inversion. -/
theorem _root_.MonoidHom.map_flow_neg {A G H : Type*} [AddGroup A] [MulOne G] [Group H]
    (ρ : G →* H) {u : A → G} (hm : ∀ s t, u (s + t) = u s * u t) (t : A) :
    ρ (u (-t)) = (ρ (u t))⁻¹ := by
  exact (⟨fun t ↦ ρ (u t), ρ.map_flow_zero hm, fun s t ↦ by rw [hm, map_mul]⟩ :
    AddChar A H).map_neg_eq_inv t

/-- A multiplicative map applied entrywise to `c • v` gives `f c • (f ∘ v)`. -/
@[simp]
theorem map_comp_smul {F M N ι : Type*} [Mul M] [Mul N] [FunLike F M N] [MulHomClass F M N]
    (f : F) (c : M) (v : ι → M) : f ∘ (c • v) = f c • (f ∘ v) :=
  funext fun _ ↦ map_mul f _ _

/-- A map from a monoid to an additive left-cancellative monoid that sends products to sums sends
powers to multiples: `u (g ^ n) = n • u g`. -/
theorem map_pow_eq_nsmul_of_map_mul_eq_add {M A : Type*} [Monoid M] [AddLeftCancelMonoid A]
    {u : M → A} (hu : ∀ g h, u (g * h) = u g + u h) (g : M) (n : ℕ) : u (g ^ n) = n • u g := by
  induction n with
  | zero =>
    rw [pow_zero, zero_nsmul]
    exact add_left_cancel (a := u 1) (by rw [add_zero, ← hu, mul_one])
  | succ n ih => rw [pow_succ, hu, ih, succ_nsmul]

/-- A multiplicative map between monoids, not necessarily preserving `1`, preserves positive
powers. This is the form of `map_pow` for `MulHomClass`. -/
theorem map_pow_succ {F M N : Type*} [FunLike F M N] [Monoid M] [Monoid N] [MulHomClass F M N]
    (f : F) (a : M) (n : ℕ) : f (a ^ (n + 1)) = f a ^ (n + 1) := by
  induction n with
  | zero => rw [pow_one, pow_one]
  | succ n ih => rw [pow_succ, map_mul, ih, ← pow_succ]

end TauCeti

/-- Composing with an injective monoid homomorphism detects the trivial homomorphism. -/
@[to_additive /-- Composing with an injective additive monoid homomorphism detects the zero
homomorphism. -/]
theorem MonoidHom.comp_eq_one_iff {M N P : Type*} [MulOne M] [MulOneClass N] [MulOneClass P]
    {g : N →* P} (hg : Function.Injective g) {f : M →* N} : g.comp f = 1 ↔ f = 1 := by
  simpa only [MonoidHom.comp_one] using MonoidHom.cancel_left (f₁ := f) (f₂ := 1) hg

/-- If a homomorphism has finite image on a set, then so do its composites with homomorphisms out of
its codomain. -/
@[to_additive /-- If an additive homomorphism has finite image on a set, then so do its composites
with additive homomorphisms out of its codomain. -/]
theorem MonoidHom.finite_image_comp {G M N : Type*} [MulOneClass G] [MulOneClass M] [MulOneClass N]
    {f : G →* M} {S : Set G} (hf : (f '' S).Finite) (g : M →* N) : (g.comp f '' S).Finite := by
  rw [MonoidHom.coe_comp, Set.image_comp]
  exact hf.image g

/-- If an endomorphism `φ` of a group satisfies `φ y = a * y` and `φ y' = a * y'`, then `φ` fixes
the transition element `y⁻¹ * y'`. -/
@[to_additive
  /-- If an endomorphism `φ` of an additive group satisfies `φ y = a + y` and `φ y' = a + y'`,
  then `φ` fixes the difference `-y + y'`. -/]
theorem MonoidHom.map_inv_mul_eq_self_of_map_eq_mul {G : Type*} [Group G] (φ : G →* G)
    {a y y' : G} (hy : φ y = a * y) (hy' : φ y' = a * y') :
    φ (y⁻¹ * y') = y⁻¹ * y' := by
  rw [map_mul, map_inv, hy, hy', mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- Given `φ y = a * y` for a group endomorphism `φ`, another element `y'` satisfies
`φ y' = a * y'` if and only if `y' = y * p` for a unique `φ`-fixed element `p`. -/
@[to_additive
  /-- Given `φ y = a + y` for an additive group endomorphism `φ`, another element `y'`
  satisfies `φ y' = a + y'` if and only if `y' = y + p` for a unique `φ`-fixed element `p`. -/]
theorem MonoidHom.map_eq_mul_iff_existsUnique_fixed {G : Type*} [Group G] (φ : G →* G)
    {a y y' : G} (hy : φ y = a * y) :
    φ y' = a * y' ↔ ∃! p : G, φ p = p ∧ y' = y * p := by
  constructor
  · intro hy'
    have hmul : y' = y * (y⁻¹ * y') := (mul_inv_cancel_left y y').symm
    exact ⟨y⁻¹ * y', ⟨φ.map_inv_mul_eq_self_of_map_eq_mul hy hy', hmul⟩,
      fun p hp ↦ mul_left_cancel (hp.2.symm.trans hmul)⟩
  · rintro ⟨p, ⟨hp, rfl⟩, _⟩
    rw [map_mul, hy, hp, mul_assoc]

/-- A multiplicative map of unital magmas preserves the unit precisely when it hits it.
In particular, every surjective multiplicative map is unital. -/
@[to_additive /-- An additive map between additive magmas with zero preserves zero precisely
when zero belongs to its range. In particular, every surjective additive map preserves zero. -/]
theorem MulHomClass.map_one_iff_one_mem_range {F A B : Type*} [MulOneClass A] [MulOneClass B]
    [FunLike F A B] [MulHomClass F A B] (f : F) : f 1 = 1 ↔ 1 ∈ Set.range f := by
  refine ⟨fun h ↦ ⟨1, h⟩, ?_⟩
  rintro ⟨x, hx⟩
  simpa only [one_mul, hx, mul_one] using (map_mul f 1 x).symm

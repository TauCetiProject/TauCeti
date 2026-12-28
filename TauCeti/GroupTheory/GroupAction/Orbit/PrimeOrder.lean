/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import TauCeti.Algebra.Group.Action.End
import TauCeti.GroupTheory.OrderOfElement.Basic

/-!
# Orbits of cyclic and prime-order group actions

Let a monoid `G` act on a type `X`. If `σ : G` generates `G` as a monoid
(`Submonoid.powers σ = ⊤`), then the powers of `σ` sweep out each orbit: this gives an orbit
induction principle along `σ`, and `σ` fixes `x` exactly when the orbit of `x` is `{x}`. For a
group `G` the exponent can be taken below `Nat.card G`. When `Nat.card G` is prime, every
`σ ≠ 1` is such a generator (`powers_eq_top_of_prime_card`), and every orbit has `1` or
`Nat.card G` elements; this is how a Galois group of prime degree acts on the primes above a prime.

## Main results

* `MulAction.induction_on_orbit_of_powers_eq_top`: orbit induction along `σ`.
* `MulAction.smul_eq_self_iff_orbit_eq_singleton_of_powers_eq_top`: `σ • x = x ↔ orbit G x = {x}`.
* `MulAction.exists_pow_smul_eq_of_powers_eq_top_of_mem_orbit`: in a group, powers `σ ^ k` with
  `k < Nat.card G` act transitively on each orbit.
* `MulAction.stabilizer_eq_bot_of_prime_card_of_smul_ne`: a prime-order group acts freely on the
  orbit of a moved point.
* `MulAction.natCard_orbit_eq_card_of_prime_card_of_smul_ne`,
  `MulAction.natCard_orbit_eq_one_or_eq_card_of_prime_card`: orbits of a prime-order group have
  `1` or `Nat.card G` elements.
* `MulAction.forall_arrowAction_smul_eq_iff`,
  `MulAction.stabilizer_arrowAction_eq_bot_of_prime_card`: if `G` permutes the letters of a word
  transitively, the fixed words are the constant ones; if moreover `G` has prime order, it acts
  freely on the orbits of the other words.
* `MulAction.intCast_sign_toPerm_zpow_of_prime_card`: a group of prime order `p` acts by
  permutations whose signs are trivial in every ring in which `p = 0`.

## Attribution

Generalizes the group-theoretic part of `New.FinPlace.induction_on_comap`, adapted from grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/GaloisRep/BaseChange/PrimeDegreeTransfer.lean`. Follows the earlier Tau Ceti
formalization of this orbit API by @weiwensangsang in Tau Ceti PR #53318.
-/

public section

namespace MulAction

variable {G X : Type*}

section Monoid

variable [Monoid G] [MulAction G X]

/-- Orbit induction along a monoid generator `σ` of `G`: a property of `x` that passes from each
point `u` of the orbit of `x` to `σ • u` holds on the whole orbit. -/
@[elab_as_elim]
theorem induction_on_orbit_of_powers_eq_top {σ : G} (hσ : Submonoid.powers σ = ⊤)
    {motive : X → Prop} {x : X} (y : X) (hy : y ∈ orbit G x) (hx : motive x)
    (h_smul : ∀ u ∈ orbit G x, motive u → motive (σ • u)) : motive y := by
  obtain ⟨τ, rfl⟩ := mem_orbit_iff.mp hy
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff τ σ).mp (hσ ▸ Submonoid.mem_top τ)
  clear hy
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    simpa [pow_succ', mul_smul] using h_smul (σ ^ n • x) (mem_orbit x (σ ^ n)) ih

/-- A monoid generator `σ` of `G` fixes `x` exactly when the orbit of `x` is `{x}`. -/
theorem smul_eq_self_iff_orbit_eq_singleton_of_powers_eq_top {σ : G}
    (hσ : Submonoid.powers σ = ⊤) {x : X} :
    σ • x = x ↔ orbit G x = {x} := by
  refine ⟨fun h ↦ Set.eq_singleton_iff_unique_mem.2 ⟨mem_orbit_self x, fun y hy ↦ ?_⟩,
    fun h ↦ Set.mem_singleton_iff.1 (h ▸ mem_orbit x σ)⟩
  exact induction_on_orbit_of_powers_eq_top hσ (motive := (· = x)) y hy rfl fun _ _ hu ↦ hu ▸ h

end Monoid

variable [Group G] [MulAction G X]

/-- In a group `G` generated as a monoid by `σ` (hence finite), the powers `σ ^ k` with
`k < Nat.card G` carry `x` to every point of its orbit. -/
theorem exists_pow_smul_eq_of_powers_eq_top_of_mem_orbit {σ : G}
    (hσ : Submonoid.powers σ = ⊤) {x y : X} (hy : y ∈ orbit G x) :
    ∃ k < Nat.card G, σ ^ k • x = y := by
  have := TauCeti.finite_of_powers_eq_top hσ
  obtain ⟨τ, rfl⟩ := mem_orbit_iff.mp hy
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff τ σ).mp (hσ ▸ Submonoid.mem_top τ)
  exact ⟨n % Nat.card G, Nat.mod_lt n Nat.card_pos, by rw [pow_mod_natCard]⟩

/-- In a group `G` of prime order, a point moved by some `σ : G` has trivial stabilizer: `G` acts
freely on its orbit. -/
theorem stabilizer_eq_bot_of_prime_card_of_smul_ne (hprime : (Nat.card G).Prime) {σ : G} {x : X}
    (hx : σ • x ≠ x) : stabilizer G x = ⊥ :=
  (Subgroup.eq_bot_or_eq_top_of_prime_card (hp := ⟨hprime⟩) _).resolve_right
    fun htop ↦ hx (mem_stabilizer_iff.mp (htop ▸ Subgroup.mem_top σ))

/-- In a group `G` of prime order, the orbit of a point moved by some `σ : G` has `Nat.card G`
elements. -/
theorem natCard_orbit_eq_card_of_prime_card_of_smul_ne (hprime : (Nat.card G).Prime) {σ : G}
    {x : X} (hx : σ • x ≠ x) :
    Nat.card (orbit G x) = Nat.card G := by
  rw [Nat.card_coe_set_eq, ← index_stabilizer,
    stabilizer_eq_bot_of_prime_card_of_smul_ne hprime hx, Subgroup.index_bot]

/-- In a group `G` of prime order, every orbit has `1` or `Nat.card G` elements. -/
theorem natCard_orbit_eq_one_or_eq_card_of_prime_card (hprime : (Nat.card G).Prime) (x : X) :
    Nat.card (orbit G x) = 1 ∨ Nat.card (orbit G x) = Nat.card G := by
  rw [Nat.card_coe_set_eq, ← index_stabilizer]
  exact hprime.eq_one_or_self_of_dvd _ (stabilizer G x).index_dvd_card

section Words

variable {A B : Type*} [MulAction G A] [IsPretransitive G A] [Nonempty A]

/-- If `G` acts transitively on `A`, the words `w : A → B` fixed by permuting the letters are the
constant ones. -/
theorem forall_arrowAction_smul_eq_iff {w : A → B} :
    letI := arrowAction (G := G) (A := A) (B := B)
    (∀ g : G, g • w = w) ↔ w ∈ Set.range (Function.const A) := by
  let := arrowAction (G := G) (A := A) (B := B)
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨a⟩ := ‹Nonempty A›
    refine ⟨w a, funext fun a' ↦ ?_⟩
    obtain ⟨g, rfl⟩ := exists_smul_eq G a a'
    rw [Function.const_apply, ← congrFun (h g) (g • a), TauCeti.arrowAction_smul_apply,
      inv_smul_smul]
  · rintro ⟨b, rfl⟩ g
    exact TauCeti.arrowAction_smul_eq_comp g _

/-- A transitive group of prime order acts freely on the orbits of the nonconstant words. -/
theorem stabilizer_arrowAction_eq_bot_of_prime_card (hprime : (Nat.card G).Prime) {w : A → B}
    (hw : w ∉ Set.range (Function.const A)) :
    letI := arrowAction (G := G) (A := A) (B := B)
    stabilizer G w = ⊥ := by
  let := arrowAction (G := G) (A := A) (B := B)
  obtain ⟨g, hg⟩ := not_forall.1 (mt (forall_arrowAction_smul_eq_iff (G := G)).1 hw)
  exact stabilizer_eq_bot_of_prime_card_of_smul_ne hprime hg

end Words

section Sign

variable {k A : Type*} [Ring k] [MulAction G A] [Fintype A] [DecidableEq A]

/-- If `G` has prime order `p` and `p = 0` in `k`, then `G` acts on a finite set by permutations
whose signs, and their powers, are trivial in `k`: the permutations are even for odd `p`, and
`-1 = 1` in `k` for `p = 2`. -/
theorem intCast_sign_toPerm_zpow_of_prime_card (hprime : (Nat.card G).Prime)
    (hk : (Nat.card G : k) = 0) (s : ℤ) (g : G) :
    (((Equiv.Perm.sign (toPerm g : Equiv.Perm A) ^ s : ℤˣ) : ℤ) : k) = 1 := by
  rcases hprime.eq_two_or_odd' with h2 | hodd
  · have h : (-1 : k) = 1 := by
      rw [h2, Nat.cast_two] at hk
      rw [neg_eq_iff_add_eq_zero, one_add_one_eq_two, hk]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (toPerm g : Equiv.Perm A) ^ s) with hs | hs <;>
      simp [hs, h]
  · have hpow : Equiv.Perm.sign (toPerm g : Equiv.Perm A) ^ Nat.card G = 1 := by
      rw [← map_pow, ← toPermHom_apply, ← map_pow, pow_card_eq_one', map_one, map_one]
    have hs : Equiv.Perm.sign (toPerm g : Equiv.Perm A) = 1 :=
      (Int.units_eq_one_or _).resolve_right fun h ↦ by simp [h, hodd.neg_one_pow] at hpow
    simp [hs]

end Sign

end MulAction

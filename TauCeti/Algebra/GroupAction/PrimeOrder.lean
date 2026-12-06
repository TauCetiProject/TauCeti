/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Orbits of finite cyclic and prime-order group actions

General orbit properties for a finite group `G` acting on a type `X`:

* If `σ : G` generates `G` as a submonoid (`Submonoid.powers σ = ⊤`), then natural powers
  `σ ^ k` with `k < Nat.card G` act transitively on each orbit, giving an orbit induction
  principle along `σ` and characterizing `σ • x = x` as `orbit G x = {x}`.
* When `(Nat.card G).Prime`, every `σ ≠ 1` satisfies `Submonoid.powers σ = ⊤`, yielding the
  prime-order corollaries together with the orbit cardinality dichotomy (`1` or `Nat.card G`).

## Main results

* `MulAction.exists_pow_smul_eq_of_powers_eq_top_of_mem_orbit`,
  `MulAction.exists_pow_smul_eq_of_prime_card_of_mem_orbit`: natural powers `< Nat.card G` of a
  generator (or any `σ ≠ 1` in prime order) act transitively on each orbit.
* `MulAction.induction_on_orbit_of_powers_eq_top`,
  `MulAction.induction_on_orbit_of_prime_card`: orbit induction along a generator (or `σ ≠ 1`).
* `MulAction.smul_eq_self_iff_orbit_eq_singleton_of_powers_eq_top`,
  `MulAction.smul_eq_self_iff_orbit_eq_singleton_of_prime_card`: `σ • x = x` iff
  `orbit G x = {x}`.
* `MulAction.natCard_orbit_eq_card_of_prime_card_of_smul_ne`,
  `MulAction.natCard_orbit_eq_one_or_eq_card_of_prime_card`: orbit cardinality dichotomy (`1` or
  `Nat.card G`).
-/

public section

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X]

/-- In a finite group `G` acting on `X`, a generator `σ` with `Submonoid.powers σ = ⊤` carries `x`
to any `y ∈ orbit G x` via `σ ^ k` with `k < Nat.card G`. -/
theorem exists_pow_smul_eq_of_powers_eq_top_of_mem_orbit [Finite G] {σ : G}
    (hσ : Submonoid.powers σ = ⊤) {x y : X} (hy : y ∈ orbit G x) :
    ∃ k < Nat.card G, σ ^ k • x = y := by
  obtain ⟨τ, rfl⟩ := hy
  obtain ⟨n, rfl⟩ : τ ∈ Submonoid.powers σ := hσ ▸ Submonoid.mem_top τ
  exact ⟨n % Nat.card G, Nat.mod_lt n Nat.card_pos, by rw [pow_mod_natCard]⟩

/-- Orbit induction along a generator `σ` with `Submonoid.powers σ = ⊤` for a finite group `G`
acting on `X`. -/
@[elab_as_elim]
theorem induction_on_orbit_of_powers_eq_top [Finite G] {σ : G} (hσ : Submonoid.powers σ = ⊤)
    {motive : X → Prop} {x : X} (y : X) (hy : y ∈ orbit G x) (hx : motive x)
    (h_smul : ∀ u ∈ orbit G x, motive u → motive (σ • u)) : motive y := by
  obtain ⟨k, -, rfl⟩ := exists_pow_smul_eq_of_powers_eq_top_of_mem_orbit hσ hy
  clear hy
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    simpa [pow_succ', mul_smul] using h_smul (σ ^ k • x) (mem_orbit x (σ ^ k)) ih

/-- In a finite group `G` acting on `X`, a generator `σ` with `Submonoid.powers σ = ⊤` fixes `x`
iff `orbit G x = {x}`. -/
theorem smul_eq_self_iff_orbit_eq_singleton_of_powers_eq_top [Finite G] {σ : G}
    (hσ : Submonoid.powers σ = ⊤) {x : X} :
    σ • x = x ↔ orbit G x = {x} := by
  refine ⟨fun hfix ↦ Set.ext fun y ↦
      ⟨fun hy ↦ induction_on_orbit_of_powers_eq_top hσ y hy (Set.mem_singleton_iff.mpr rfl)
          fun _ _ hu ↦ by rw [Set.mem_singleton_iff.mp hu]; exact Set.mem_singleton_iff.mpr hfix,
        fun hy ↦ by simp [Set.mem_singleton_iff.mp hy]⟩,
    fun horb ↦ Set.mem_singleton_iff.mp (horb ▸ mem_orbit x σ)⟩

/-- In a prime-order group `G` acting on `X`, any `σ ≠ 1` carries `x` to any `y ∈ orbit G x` via
`σ ^ k` with `k < Nat.card G`. -/
theorem exists_pow_smul_eq_of_prime_card_of_mem_orbit (hprime : (Nat.card G).Prime) {σ : G}
    (hσ : σ ≠ 1) {x y : X} (hy : y ∈ orbit G x) :
    ∃ k < Nat.card G, σ ^ k • x = y := by
  have : Fact (Nat.card G).Prime := ⟨hprime⟩
  have : Finite G := Nat.finite_of_card_ne_zero hprime.ne_zero
  exact exists_pow_smul_eq_of_powers_eq_top_of_mem_orbit
    (powers_eq_top_of_prime_card rfl hσ) hy

/-- Orbit induction along `σ ≠ 1` for a prime-order group `G` acting on `X`. -/
@[elab_as_elim]
theorem induction_on_orbit_of_prime_card (hprime : (Nat.card G).Prime) {σ : G} (hσ : σ ≠ 1)
    {motive : X → Prop} {x : X} (y : X) (hy : y ∈ orbit G x) (hx : motive x)
    (h_smul : ∀ u ∈ orbit G x, motive u → motive (σ • u)) : motive y := by
  have : Fact (Nat.card G).Prime := ⟨hprime⟩
  have : Finite G := Nat.finite_of_card_ne_zero hprime.ne_zero
  exact induction_on_orbit_of_powers_eq_top
    (powers_eq_top_of_prime_card rfl hσ) y hy hx h_smul

/-- In a prime-order group `G` acting on `X`, a nontrivial `σ : G` fixes `x` iff
`orbit G x = {x}`. -/
theorem smul_eq_self_iff_orbit_eq_singleton_of_prime_card (hprime : (Nat.card G).Prime) {σ : G}
    (hσ : σ ≠ 1) {x : X} :
    σ • x = x ↔ orbit G x = {x} := by
  have : Fact (Nat.card G).Prime := ⟨hprime⟩
  have : Finite G := Nat.finite_of_card_ne_zero hprime.ne_zero
  exact smul_eq_self_iff_orbit_eq_singleton_of_powers_eq_top
    (powers_eq_top_of_prime_card rfl hσ)

/-- If a prime-order group `G` acts on `X` and some `σ : G` moves `x`, then `orbit G x` has
cardinality `Nat.card G`. -/
theorem natCard_orbit_eq_card_of_prime_card_of_smul_ne (hprime : (Nat.card G).Prime) {σ : G}
    {x : X} (hx : σ • x ≠ x) :
    Nat.card (orbit G x) = Nat.card G := by
  have : Fact (Nat.card G).Prime := ⟨hprime⟩
  have hstab_ne : stabilizer G x ≠ ⊤ := fun htop ↦
    hx (mem_stabilizer_iff.mp (htop ▸ Subgroup.mem_top σ))
  have hstab_bot : stabilizer G x = ⊥ :=
    (Subgroup.eq_bot_or_eq_top_of_prime_card _).resolve_right hstab_ne
  rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer, hstab_bot, Subgroup.index_bot]

/-- For a prime-order group `G` acting on `X`, every orbit has cardinality `1` or `Nat.card G`. -/
theorem natCard_orbit_eq_one_or_eq_card_of_prime_card (hprime : (Nat.card G).Prime) (x : X) :
    Nat.card (orbit G x) = 1 ∨ Nat.card (orbit G x) = Nat.card G := by
  rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer]
  exact hprime.eq_one_or_self_of_dvd _ (stabilizer G x).index_dvd_card

end MulAction

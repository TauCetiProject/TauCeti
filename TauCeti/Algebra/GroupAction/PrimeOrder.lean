/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Orbits of prime-order group actions

General orbit properties for a group `G` of prime order `(Nat.card G).Prime` acting on a type `X`:
any nontrivial `σ : G` generates `G` and therefore reaches every element of `orbit G x` by natural
powers `< Nat.card G`, yields an orbit induction principle along `σ`, fixes `x` iff `orbit G x` is
a singleton, and every orbit has cardinality `1` or `Nat.card G`.

## Main results

* `MulAction.exists_pow_smul_eq_of_mem_orbit_of_prime_card`: powers of any `σ ≠ 1` act transitively
  on each orbit.
* `MulAction.induction_on_orbit_of_prime_card`: orbit induction along any `σ ≠ 1`.
* `MulAction.smul_eq_self_iff_orbit_eq_singleton_of_prime_card`: `σ • x = x` iff `orbit G x = {x}`.
* `MulAction.natCard_orbit_eq_card_of_smul_ne_of_prime_card`,
  `MulAction.natCard_orbit_eq_one_or_eq_card_of_prime_card`: orbit cardinality dichotomy (`1` or
  `Nat.card G`).
-/

public section

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X]

/-- In a prime-order group `G` acting on `X`, any `σ ≠ 1` carries `x` to any `y ∈ orbit G x` via
`σ ^ k` with `k < Nat.card G`. -/
theorem exists_pow_smul_eq_of_mem_orbit_of_prime_card (hprime : (Nat.card G).Prime) {σ : G}
    (hσ : σ ≠ 1) {x y : X} (hy : y ∈ orbit G x) :
    ∃ k < Nat.card G, σ ^ k • x = y := by
  have : Fact (Nat.card G).Prime := ⟨hprime⟩
  obtain ⟨τ, rfl⟩ := hy
  obtain ⟨n, rfl⟩ := mem_powers_of_prime_card rfl hσ (g' := τ)
  have hord : orderOf σ = Nat.card G :=
    (hprime.eq_one_or_self_of_dvd _ (orderOf_dvd_natCard σ)).resolve_left
      (orderOf_eq_one_iff.not.mpr hσ)
  refine ⟨n % orderOf σ, hord ▸ Nat.mod_lt n (hord ▸ hprime.pos), ?_⟩
  rw [pow_mod_orderOf]

/-- Orbit induction along `σ ≠ 1` for a prime-order group `G` acting on `X`. -/
@[elab_as_elim]
theorem induction_on_orbit_of_prime_card (hprime : (Nat.card G).Prime) {σ : G} (hσ : σ ≠ 1)
    {motive : X → Prop} {x : X} (y : X) (hy : y ∈ orbit G x) (hx : motive x)
    (h_smul : ∀ u, motive u → motive (σ • u)) : motive y := by
  obtain ⟨k, -, rfl⟩ := exists_pow_smul_eq_of_mem_orbit_of_prime_card hprime hσ hy
  clear hy
  induction k with
  | zero => simpa using hx
  | succ k ih => simpa [pow_succ', mul_smul] using h_smul _ ih

/-- In a prime-order group `G` acting on `X`, a nontrivial `σ : G` fixes `x` iff
`orbit G x = {x}`. -/
theorem smul_eq_self_iff_orbit_eq_singleton_of_prime_card (hprime : (Nat.card G).Prime) {σ : G}
    (hσ : σ ≠ 1) {x : X} :
    σ • x = x ↔ orbit G x = {x} := by
  refine ⟨fun hfix ↦ Set.ext fun y ↦
      ⟨fun hy ↦ induction_on_orbit_of_prime_card hprime hσ y hy rfl fun _ hu ↦ by rwa [hu],
        fun hy ↦ by simp [Set.mem_singleton_iff.mp hy]⟩,
    fun horb ↦ Set.mem_singleton_iff.mp (horb ▸ mem_orbit x σ)⟩

/-- If a prime-order group `G` acts on `X` and some `σ : G` moves `x`, then `orbit G x` has
cardinality `Nat.card G`. -/
theorem natCard_orbit_eq_card_of_smul_ne_of_prime_card (hprime : (Nat.card G).Prime) {σ : G}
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
  by_cases h : ∀ σ : G, σ • x = x
  · left
    have horb : orbit G x = {x} :=
      Set.ext fun y ↦ ⟨fun ⟨τ, hτ⟩ ↦ hτ ▸ h τ, fun hy ↦ by simp [Set.mem_singleton_iff.mp hy]⟩
    rw [horb, Nat.card_unique]
  · right
    push Not at h
    obtain ⟨σ, hσ⟩ := h
    exact natCard_orbit_eq_card_of_smul_ne_of_prime_card hprime hσ

end MulAction

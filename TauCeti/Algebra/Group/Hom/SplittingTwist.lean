/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Set.Image
import Mathlib.Tactic.Group

/-!
# Twisted base-change identities for homomorphisms into a group

In the theory of splitting characters and Weil representations of unitary groups, characters of a
rank-`k` space are parametrized by twisting a base-change homomorphism `b : U →* G` by powers of a
distinguished character `υ : G` whose square lifts to `b u = υ ^ 2`. This file factors out the
pure group-homomorphism algebra of the rank-`k` twisted image `b ν * υ⁻¹ ^ k`, `k : ℤ`.

When `b` is injective and its range is cut out by `res g = 1` for a homomorphism `res : G →* K`
with `res υ ^ 2 = 1`, an element `χ : G` admits a unique `ν : U` with `b ν * υ⁻¹ ^ k = χ` if and
only if `res χ = res (υ ^ k)` (`MonoidHom.existsUnique_mul_inv_zpow_eq_iff_map_eq_map_zpow`). In a
commutative target `G` the twisted images are multiplicative (`MonoidHom.map_mul_mul_inv_zpow_add`).

Suppose now that `b u = υ ^ 2`. For integer ranks `k` and `l`:

* shifting `ν` by `u ^ l` changes the rank by `2 * l`
  (`MonoidHom.map_mul_zpow_mul_inv_zpow_add_two_mul`, and
  `MonoidHom.map_mul_pow_mul_inv_pow_add_two_mul` for natural ranks when `U` is only a monoid);
* in a commutative target the twisted images invert via `ν ↦ ν⁻¹ * u ^ k`
  (`MonoidHom.map_inv_mul_zpow_mul_inv_zpow_eq_inv`);
* in a commutative target, for injective `b` and even `k + l`, the twisted images of `ν` at rank `k`
  and `ν'` at rank `l` multiply to `(b μ)⁻¹` exactly when `ν * ν' = μ⁻¹ * u ^ ((k + l) / 2)`
  (`MonoidHom.map_mul_inv_zpow_mul_map_mul_inv_zpow_eq_inv_iff`).

For natural numbers `n` and `m`:

* `u ^ m` at rank `n + m` yields `υ ^ ((m : ℤ) - n)` (`MonoidHom.map_pow_mul_inv_pow_add`);
* twisting by `u ^ (n / 2)` reduces rank `n` to parity
  (`MonoidHom.map_mul_pow_div_two_mul_inv_pow_eq_ite`, and
  `MonoidHom.inv_map_inv_mul_pow_div_two_mul_inv_pow_eq_ite` for the inverse).

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `grh/src/Lib/ClassField/HeckeCharacter/SplittingCharacters.lean`:
`New.AutChar.spaceChar_eq_iff`, `New.HeckeChar.isSplitting_iff`, `New.AutChar.spaceChar_mul`,
`New.AutChar.spaceChar_inv_mul_upsilonU1_pow`, `New.AutChar.spaceChar_add_two_mul`,
`New.AutChar.spaceChar_stdChar`, `New.AutChar.spaceChar_rankTwist_eq_ite`, and
`New.AutChar.inv_spaceChar_rankTwist_inv`. The criterion for a product of twisted images to be
`(b μ)⁻¹` is adapted from `New.Exchange.spaceChar_mul_spaceChar_eq_iff` in
`src/New/Determinant/Exchange/TheoremForPartners.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

namespace MonoidHom

section GroupTarget

variable {U G : Type*} [MulOneClass U] [Group G] (b : U →* G)

/-- For an injective homomorphism `b : U →* G` into a group, `χ : G` is of the form
`b ν * υ⁻¹ ^ k` for a unique `ν : U` iff `χ * υ ^ k` lies in `Set.range b`. -/
theorem existsUnique_mul_inv_zpow_eq_iff (hb : Function.Injective b) (υ χ : G) (k : ℤ) :
    (∃! ν : U, b ν * υ⁻¹ ^ k = χ) ↔ χ * υ ^ k ∈ Set.range b := by
  have hiff (ν : U) : b ν * υ⁻¹ ^ k = χ ↔ b ν = χ * υ ^ k := by
    rw [inv_zpow, mul_inv_eq_iff_eq_mul]
  simp only [hiff]
  exact hb.mem_range_iff_existsUnique.symm

/-- **Splitting-character criterion.** Let `b : U →* G` be injective with range cut out by
`res g = 1` for a homomorphism `res : G →* K` such that `res υ ^ 2 = 1`. Then `χ : G` equals
`b ν * υ⁻¹ ^ k` for a unique `ν : U` iff `res χ = res (υ ^ k)`. -/
theorem existsUnique_mul_inv_zpow_eq_iff_map_eq_map_zpow {K : Type*} [Monoid K]
    (hb : Function.Injective b) (res : G →* K) (hrange : ∀ g : G, g ∈ Set.range b ↔ res g = 1)
    {υ : G} (hυ : res υ ^ 2 = 1) (χ : G) (k : ℤ) :
    (∃! ν : U, b ν * υ⁻¹ ^ k = χ) ↔ res χ = res (υ ^ k) := by
  rw [existsUnique_mul_inv_zpow_eq_iff b hb υ χ k, hrange, map_mul]
  have hsq : res (υ ^ k) * res (υ ^ k) = 1 := by
    have hker : υ ^ 2 ∈ res.ker := by rw [mem_ker, map_pow, hυ]
    rw [← map_mul, ← zpow_add, ← two_mul, zpow_mul, zpow_ofNat]
    exact res.ker.zpow_mem hker k
  exact ⟨fun h ↦ left_inv_eq_right_inv h hsq, fun h ↦ by rw [h, hsq]⟩

end GroupTarget

section MonoidSource

variable {U G : Type*} [Monoid U] [Group G] (b : U →* G)

/-- Adding `2 * l` to the rank while multiplying `ν` by `u ^ l` leaves `b ν * υ⁻¹ ^ k` unchanged
whenever `b u = υ ^ 2`. -/
theorem map_mul_pow_mul_inv_pow_add_two_mul {u : U} {υ : G} (hu : b u = υ ^ 2) (ν : U) (k l : ℕ) :
    b (ν * u ^ l) * υ⁻¹ ^ (k + 2 * l) = b ν * υ⁻¹ ^ k := by
  simp only [map_mul, map_pow, hu, ← pow_mul, Nat.add_comm k (2 * l), pow_add]
  group

/-- Evaluating `b (u ^ m) * υ⁻¹ ^ (n + m)` when `b u = υ ^ 2` gives `υ ^ ((m : ℤ) - n)`. -/
theorem map_pow_mul_inv_pow_add {u : U} {υ : G} (hu : b u = υ ^ 2) (n m : ℕ) :
    b (u ^ m) * υ⁻¹ ^ (n + m) = υ ^ ((m : ℤ) - n) := by
  simp only [map_pow, hu, zpow_sub, zpow_natCast]
  group

/-- Twisting `ν` by `u ^ (n / 2)` reduces the rank-`n` twisted image to its parity: `b ν` when
`n` is even and `b ν * υ⁻¹` when `n` is odd. -/
theorem map_mul_pow_div_two_mul_inv_pow_eq_ite {u : U} {υ : G} (hu : b u = υ ^ 2) (ν : U)
    (n : ℕ) :
    b (ν * u ^ (n / 2)) * υ⁻¹ ^ n = if Even n then b ν else b ν * υ⁻¹ := by
  have hmod : b (ν * u ^ (n / 2)) * υ⁻¹ ^ n = b ν * υ⁻¹ ^ (n % 2) := by
    simpa only [Nat.mod_add_div] using
      map_mul_pow_mul_inv_pow_add_two_mul b hu ν (n % 2) (n / 2)
  rw [hmod]
  split_ifs with hn
  · rw [Nat.even_iff.mp hn, pow_zero, mul_one]
  · rw [Nat.not_even_iff.mp hn, pow_one]

end MonoidSource

section GroupSource

variable {U G : Type*} [Group U] [Group G] (b : U →* G)

/-- For integer ranks, adding `2 * l` to the rank while multiplying `ν` by `u ^ l` leaves
`b ν * υ⁻¹ ^ k` unchanged whenever `b u = υ ^ 2`. -/
theorem map_mul_zpow_mul_inv_zpow_add_two_mul {u : U} {υ : G} (hu : b u = υ ^ 2) (ν : U)
    (k l : ℤ) :
    b (ν * u ^ l) * υ⁻¹ ^ (k + 2 * l) = b ν * υ⁻¹ ^ k := by
  simp only [map_mul, map_zpow, hu]
  group

end GroupSource

section CommGroupTarget

/-- Multiplicativity of rank-twisted images: multiplying `ν, ν'` adds the ranks `k, l`. -/
theorem map_mul_mul_inv_zpow_add {U G : Type*} [MulOneClass U] [CommGroup G] (b : U →* G) (υ : G)
    (ν ν' : U) (k l : ℤ) :
    b (ν * ν') * υ⁻¹ ^ (k + l) = (b ν * υ⁻¹ ^ k) * (b ν' * υ⁻¹ ^ l) := by
  rw [map_mul, zpow_add, mul_mul_mul_comm]

variable {U G : Type*} [Group U] [CommGroup G] (b : U →* G)

/-- Replacing `ν` by `ν⁻¹ * u ^ k` when `b u = υ ^ 2` inverts the rank-`k` twisted image
`b ν * υ⁻¹ ^ k`. -/
theorem map_inv_mul_zpow_mul_inv_zpow_eq_inv {u : U} {υ : G} (hu : b u = υ ^ 2) (ν : U) (k : ℤ) :
    b (ν⁻¹ * u ^ k) * υ⁻¹ ^ k = (b ν * υ⁻¹ ^ k)⁻¹ := by
  simp only [map_mul, map_inv, map_zpow, hu, mul_inv]
  group

/-- Inverting the parity-twisted image of `ν⁻¹` gives `b ν` when `n` is even and `b ν * υ` when
`n` is odd. -/
theorem inv_map_inv_mul_pow_div_two_mul_inv_pow_eq_ite {u : U} {υ : G} (hu : b u = υ ^ 2) (ν : U)
    (n : ℕ) :
    (b (ν⁻¹ * u ^ (n / 2)) * υ⁻¹ ^ n)⁻¹ = if Even n then b ν else b ν * υ := by
  rw [map_mul_pow_div_two_mul_inv_pow_eq_ite b hu ν⁻¹ n, map_inv]
  split_ifs
  · rw [inv_inv]
  · rw [mul_inv, inv_inv, inv_inv]

/-- If `b` is injective, `b u = υ ^ 2` and `k + l` is even, for integers `k` and `l`, then the
twisted images of `ν` at rank `k` and of `ν'` at rank `l` multiply to `(b μ)⁻¹` exactly when
`ν * ν' = μ⁻¹ * u ^ ((k + l) / 2)`. -/
theorem map_mul_inv_zpow_mul_map_mul_inv_zpow_eq_inv_iff (hb : Function.Injective b) {u : U}
    {υ : G} (hu : b u = υ ^ 2) (ν ν' μ : U) {k l : ℤ} (hkl : Even (k + l)) :
    (b ν * υ⁻¹ ^ k) * (b ν' * υ⁻¹ ^ l) = (b μ)⁻¹ ↔ ν * ν' = μ⁻¹ * u ^ ((k + l) / 2) := by
  have h := map_mul_zpow_mul_inv_zpow_add_two_mul b hu μ⁻¹ 0 ((k + l) / 2)
  rw [zero_add, Int.two_mul_ediv_two_of_even hkl, zpow_zero, mul_one, map_inv] at h
  rw [← map_mul_mul_inv_zpow_add, ← h, mul_left_inj, hb.eq_iff]

end CommGroupTarget

end MonoidHom

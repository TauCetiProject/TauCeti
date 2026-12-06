/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# Tame homomorphisms on groups with an integer grading

Let `G` be a group with a homomorphism `ord : G →* Multiplicative ℤ` and let `φ : G →* M` be
*tame of exponent `d`* on `ord.ker` (`∀ u ∈ ord.ker, φ u ^ d = 1`). This file establishes the pure
algebraic power identities and cyclic-image kernel-vanishing criteria:

* `Commute.pow_eq_pow_of_mul_inv_pow_eq_one`: if `a` commutes with `b` and `(a * b⁻¹) ^ d = 1`,
  then `a ^ d = b ^ d`.
* `MonoidHom.pow_eq_zpow_of_apply_ker_pow_eq_one`: `φ x ^ d = φ ϖ ^ (k * d)` when
  `ord x = ord ϖ ^ k` and `Commute (φ x) (φ ϖ)`.
* `MonoidHom.zpow_mul_eq_zpow_of_apply_ker_pow_eq_one`:
  `φ y ^ (toAdd (ord x) * d) = φ x ^ (toAdd (ord y) * d)` when `Commute (φ y) (φ x)`.
* `MonoidHom.natAbs_toAdd_eq_one_and_ker_le_ker_of_range_le_zpowers` and
  `MonoidHom.natAbs_toAdd_eq_one_and_ker_le_ker_of_comp_prod_range_le_zpowers`: when `ord` is
  surjective and `(ord.prod φ).range ≤ Subgroup.zpowers ((ord.prod φ) x)`, `ord x` has absolute
  value `1` and `ord.ker ≤ φ.ker`.

## Provenance

Adapted and generalized from `New.IsIwahoriEigen.antitone_norm`,
`New.IsIwahoriEigen.finiteIndex_comap_zpowers`, and `New.IsIwahoriEigen.order_eq_one_and_unramified`
in `src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

/-- If `a` commutes with `b` in a group and `(a * b⁻¹) ^ d = 1`, then `a ^ d = b ^ d`. -/
theorem Commute.pow_eq_pow_of_mul_inv_pow_eq_one {M : Type*} [Group M] {a b : M} {d : ℕ}
    (h : Commute a b) (hab : (a * b⁻¹) ^ d = 1) : a ^ d = b ^ d := by
  rwa [h.inv_right.mul_pow, inv_pow, mul_inv_eq_one] at hab

namespace MonoidHom

/-- Power relation `φ x ^ d = φ ϖ ^ (k * d)` for a tame homomorphism `φ` when `ord x = ord ϖ ^ k`
and `φ x` commutes with `φ ϖ`. -/
theorem pow_eq_zpow_of_apply_ker_pow_eq_one {G M : Type*} [Group G] [Group M]
    (ord : G →* Multiplicative ℤ) (φ : G →* M) {d : ℕ}
    (h_tame : ∀ u ∈ ord.ker, φ u ^ d = 1) {ϖ x : G} {k : ℤ} (hord : ord x = ord ϖ ^ k)
    (hcomm : Commute (φ x) (φ ϖ)) : φ x ^ d = φ ϖ ^ (k * (d : ℤ)) := by
  have hu : x * (ϖ ^ k)⁻¹ ∈ ord.ker := by simp [mem_ker, hord]
  have hpow : (φ x * (φ ϖ ^ k)⁻¹) ^ d = 1 := by
    simpa [map_mul, map_inv, map_zpow] using h_tame _ hu
  simpa [← zpow_natCast, ← zpow_mul] using
    (hcomm.zpow_right k).pow_eq_pow_of_mul_inv_pow_eq_one hpow

/-- Symmetric power relation `φ y ^ (toAdd (ord x) * d) = φ x ^ (toAdd (ord y) * d)` for a tame
homomorphism `φ` of exponent `d` on `ord.ker` when `φ y` commutes with `φ x`. -/
theorem zpow_mul_eq_zpow_of_apply_ker_pow_eq_one {G M : Type*} [Group G] [Group M]
    (ord : G →* Multiplicative ℤ) (φ : G →* M) {d : ℕ} (h_tame : ∀ u ∈ ord.ker, φ u ^ d = 1)
    {x y : G} (hcomm : Commute (φ y) (φ x)) :
    φ y ^ (Multiplicative.toAdd (ord x) * (d : ℤ)) =
      φ x ^ (Multiplicative.toAdd (ord y) * (d : ℤ)) := by
  set k : ℤ := Multiplicative.toAdd (ord x)
  set m : ℤ := Multiplicative.toAdd (ord y)
  have hu : y ^ k * (x ^ m)⁻¹ ∈ ord.ker := by
    rw [mem_ker, map_mul, map_inv, map_zpow, map_zpow, mul_inv_eq_one]
    exact Multiplicative.toAdd.injective (by simp [k, m, mul_comm])
  have hpow : (φ y ^ k * (φ x ^ m)⁻¹) ^ d = 1 := by
    simpa [map_mul, map_inv, map_zpow] using h_tame _ hu
  simpa [← zpow_natCast, ← zpow_mul] using
    ((hcomm.zpow_left k).zpow_right m).pow_eq_pow_of_mul_inv_pow_eq_one hpow

/-- If `ord : G →* Multiplicative ℤ` is surjective and `(ord.prod φ).range` lies in
`Subgroup.zpowers ((ord.prod φ) x)`, then `ord x` has absolute value `1` and `ord.ker ≤ φ.ker`. -/
theorem natAbs_toAdd_eq_one_and_ker_le_ker_of_range_le_zpowers {G M : Type*} [Group G] [Group M]
    (ord : G →* Multiplicative ℤ) (hord : Function.Surjective ord) (φ : G →* M) {x : G}
    (hgen : (ord.prod φ).range ≤ Subgroup.zpowers ((ord.prod φ) x)) :
    (Multiplicative.toAdd (ord x)).natAbs = 1 ∧ ord.ker ≤ φ.ker := by
  have hpow (y : G) :
      ∃ a : ℤ, a * Multiplicative.toAdd (ord x) = Multiplicative.toAdd (ord y) ∧
        φ x ^ a = φ y := by
    obtain ⟨a, ha⟩ := hgen ⟨y, rfl⟩
    exact ⟨a, by simpa [smul_eq_mul] using congrArg (Multiplicative.toAdd ∘ Prod.fst) ha,
      congrArg Prod.snd ha⟩
  have h_abs : (Multiplicative.toAdd (ord x)).natAbs = 1 := by
    obtain ⟨ϖ, hϖ⟩ := hord (Multiplicative.ofAdd 1)
    obtain ⟨a, ha, -⟩ := hpow ϖ
    rw [hϖ, toAdd_ofAdd] at ha
    have hmul : a.natAbs * (Multiplicative.toAdd (ord x)).natAbs = 1 := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs ha
    exact Nat.eq_one_of_mul_eq_one_left hmul
  refine ⟨h_abs, fun y hy ↦ ?_⟩
  obtain ⟨a, ha, hφ⟩ := hpow y
  have hx_ne : Multiplicative.toAdd (ord x) ≠ 0 := fun h0 ↦ by simp [h0] at h_abs
  have ha0 : a = 0 := by
    rw [mem_ker.mp hy, toAdd_one] at ha
    exact (Int.mul_eq_zero.mp ha).resolve_right hx_ne
  rw [mem_ker, ← hφ, ha0, zpow_zero]

/-- Post-composition variant of `MonoidHom.natAbs_toAdd_eq_one_and_ker_le_ker_of_range_le_zpowers`
for an injective homomorphism `ι : Multiplicative ℤ →* A`. -/
theorem natAbs_toAdd_eq_one_and_ker_le_ker_of_comp_prod_range_le_zpowers {G A M : Type*} [Group G]
    [Group A] [Group M] (ord : G →* Multiplicative ℤ) (hord : Function.Surjective ord)
    {ι : Multiplicative ℤ →* A} (hι : Function.Injective ι) (φ : G →* M) {x : G}
    (hgen : ((ι.comp ord).prod φ).range ≤ Subgroup.zpowers (((ι.comp ord).prod φ) x)) :
    (Multiplicative.toAdd (ord x)).natAbs = 1 ∧ ord.ker ≤ φ.ker := by
  refine natAbs_toAdd_eq_one_and_ker_le_ker_of_range_le_zpowers ord hord φ ?_
  rintro _ ⟨y, rfl⟩
  obtain ⟨a, ha⟩ := hgen ⟨y, rfl⟩
  exact ⟨a, Prod.ext (hι (by simpa [map_zpow] using congrArg Prod.fst ha))
    (by simpa using congrArg Prod.snd ha)⟩

end MonoidHom

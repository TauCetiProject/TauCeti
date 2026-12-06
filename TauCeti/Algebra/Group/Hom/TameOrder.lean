/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Group.Commute.Hom
import TauCeti.Algebra.Group.Basic

/-!
# Tame homomorphisms on groups with an integer grading

Let `G` be a group with a homomorphism `ord : G →* Multiplicative ℤ` and let `φ : G →* M` be
*tame of exponent `d`* on `ord.ker` (`∀ u ∈ ord.ker, φ u ^ d = 1`). This file establishes the pure
algebraic power identities and cyclic-image kernel-vanishing criteria:

* `MonoidHom.pow_eq_pow_of_apply_ker_pow_eq_one`: `φ a ^ d = φ b ^ d` whenever `ord a = ord b` and
  `Commute (φ a) (φ b)`.
* `MonoidHom.pow_eq_zpow_of_apply_ker_pow_eq_one`: `φ x ^ d = φ ϖ ^ (k * d)` when
  `ord x = ord ϖ ^ k` and `Commute (φ x) (φ ϖ)`.
* `MonoidHom.zpow_mul_eq_zpow_of_apply_ker_pow_eq_one`:
  `φ y ^ (toAdd (ord x) * d) = φ x ^ (toAdd (ord y) * d)` when `Commute (φ y) (φ x)`.
* `MonoidHom.range_powMonoidHom_le_comap_zpowers`: for commutative `G`, if `φ` kills `d`-th powers
  on `ord.ker` and `ord x = ofAdd (k : ℤ)`, then `(k * d)`-th powers lie in
  `(Subgroup.zpowers (φ x)).comap φ`.
* `MonoidHom.natAbs_toAdd_eq_one_and_ker_le_ker_of_range_le_zpowers`: when `ord` is surjective and
  `(ord.prod φ).range ≤ Subgroup.zpowers ((ord.prod φ) x)`, `ord x` has absolute value `1` and
  `ord.ker ≤ φ.ker`.

## Provenance

Adapted and generalized from `New.IsIwahoriEigen.antitone_norm`,
`New.IsIwahoriEigen.finiteIndex_comap_zpowers`, and `New.IsIwahoriEigen.order_eq_one_and_unramified`
in `src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace MonoidHom

/-- If `φ : G →* M` kills `d`-th powers on `ord.ker`, then elements `a, b : G` with `ord a = ord b`
and commuting images satisfy `φ a ^ d = φ b ^ d`. -/
theorem pow_eq_pow_of_apply_ker_pow_eq_one {G M : Type*} [Group G] [Group M]
    (ord : G →* Multiplicative ℤ) (φ : G →* M) {d : ℕ}
    (h_tame : ∀ u ∈ ord.ker, φ u ^ d = 1) {a b : G} (hord : ord a = ord b)
    (hcomm : Commute (φ a) (φ b)) : φ a ^ d = φ b ^ d := by
  have hu : a * b⁻¹ ∈ ord.ker := by simp [mem_ker, hord]
  have hpow : (φ a * (φ b)⁻¹) ^ d = 1 := by simpa [map_mul, map_inv] using h_tame _ hu
  exact hcomm.pow_eq_pow_of_mul_inv_pow_eq_one hpow

/-- Power relation `φ x ^ d = φ ϖ ^ (k * d)` for a tame homomorphism `φ` when `ord x = ord ϖ ^ k`
and `φ x` commutes with `φ ϖ`. -/
theorem pow_eq_zpow_of_apply_ker_pow_eq_one {G M : Type*} [Group G] [Group M]
    (ord : G →* Multiplicative ℤ) (φ : G →* M) {d : ℕ}
    (h_tame : ∀ u ∈ ord.ker, φ u ^ d = 1) {ϖ x : G} {k : ℤ} (hord : ord x = ord ϖ ^ k)
    (hcomm : Commute (φ x) (φ ϖ)) : φ x ^ d = φ ϖ ^ (k * (d : ℤ)) := by
  have h := pow_eq_pow_of_apply_ker_pow_eq_one ord φ h_tame (a := x) (b := ϖ ^ k)
    (by simpa [map_zpow] using hord) (by simpa [map_zpow] using hcomm.zpow_right k)
  simpa [map_zpow, ← zpow_natCast, ← zpow_mul] using h

/-- Symmetric power relation `φ y ^ (toAdd (ord x) * d) = φ x ^ (toAdd (ord y) * d)` for a tame
homomorphism `φ` of exponent `d` on `ord.ker` when `φ y` commutes with `φ x`. -/
theorem zpow_mul_eq_zpow_of_apply_ker_pow_eq_one {G M : Type*} [Group G] [Group M]
    (ord : G →* Multiplicative ℤ) (φ : G →* M) {d : ℕ} (h_tame : ∀ u ∈ ord.ker, φ u ^ d = 1)
    {x y : G} (hcomm : Commute (φ y) (φ x)) :
    φ y ^ (Multiplicative.toAdd (ord x) * (d : ℤ)) =
      φ x ^ (Multiplicative.toAdd (ord y) * (d : ℤ)) := by
  set k : ℤ := Multiplicative.toAdd (ord x)
  set m : ℤ := Multiplicative.toAdd (ord y)
  have hord : ord (y ^ k) = ord (x ^ m) := by
    rw [map_zpow, map_zpow]
    exact Multiplicative.toAdd.injective (by simp [k, m, mul_comm])
  have h := pow_eq_pow_of_apply_ker_pow_eq_one ord φ h_tame (a := y ^ k) (b := x ^ m) hord
    (by simpa [map_zpow] using (hcomm.zpow_left k).zpow_right m)
  simpa [map_zpow, ← zpow_natCast, ← zpow_mul] using h

/-- For commutative `G`, tame `φ` of exponent `d` on `ord.ker`, and `ord x = ofAdd (k : ℤ)`,
`(k * d)`-th powers lie in `(Subgroup.zpowers (φ x)).comap φ`. -/
theorem range_powMonoidHom_le_comap_zpowers {G M : Type*} [CommGroup G] [Group M]
    (ord : G →* Multiplicative ℤ) (φ : G →* M) {d k : ℕ}
    (h_tame : ∀ u ∈ ord.ker, φ u ^ d = 1) {x : G} (hx : ord x = Multiplicative.ofAdd (k : ℤ)) :
    (powMonoidHom (α := G) (k * d)).range ≤ (Subgroup.zpowers (φ x)).comap φ := by
  rintro _ ⟨y, rfl⟩
  refine Subgroup.mem_comap.mpr ⟨Multiplicative.toAdd (ord y) * (d : ℤ), ?_⟩
  have h := zpow_mul_eq_zpow_of_apply_ker_pow_eq_one ord φ h_tame
    (Commute.map (Commute.all y x) φ)
  simpa [hx, powMonoidHom_apply, map_pow, ← zpow_natCast] using h.symm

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

end MonoidHom

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.ZMod.Torsion
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.ZMod.PrimitiveRoot

/-!
# Lifting primitive roots modulo `p` to `ℤ_[p]` and its algebras

For a prime `p`, some unit of `ℤ_[p]` reduces to a primitive `(p - 1)`-st root of unity in `ZMod p`
(`PadicInt.exists_unit_isPrimitiveRoot_toZMod`).

Given moreover a natural number `N` coprime to `p`,
`Nat.Coprime.exists_modEq_one_isPrimitiveRoot` lifts a primitive `(p - 1)`-st root of unity in
`ZMod p` to a natural number `a ≡ 1 [MOD N]` coprime to `p`.

Consequently, for any ring `R` equipped with a `ℤ_[p]`-algebra structure, `(a : R) ^ k - 1` is a
unit in `R` for every `k : ℕ` not divisible by `p - 1`
(`Nat.Coprime.exists_modEq_one_forall_isUnit_pow_sub_one`).

## Main results

* `PadicInt.exists_unit_isPrimitiveRoot_toZMod`: there is a unit of `ℤ_[p]` whose reduction modulo
  `p` is a primitive `(p - 1)`-st root of unity.
* `Nat.Coprime.exists_modEq_one_forall_isUnit_pow_sub_one`: for a prime `p` coprime to `N` and any
  `ℤ_[p]`-algebra `R`, there is `a : ℕ` with `a ≡ 1 [MOD N]`, `p.Coprime a`, and
  `IsUnit ((a : R) ^ k - 1)` for all `k : ℕ` with `¬ (p - 1) ∣ k`.
* `PadicInt.exists_unit_forall_isUnit_pow_sub_one`: there is a unit `u` of `ℤ_[p]` with
  `IsUnit (u ^ k - 1)` for all `k : ℕ` with `¬ p - 1 ∣ k`.

## Provenance

`Nat.Coprime.exists_modEq_one_forall_isUnit_pow_sub_one` is adapted from grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
Copyright 2026 Anthropic, PBC), file src/Lib/Cyclotomic/Kolyvagin/ReciprocityComponentBounds.lean
(`exists_modEq_one_forall_isUnit_pow_sub_one`).
-/

public section

/-- **A primitive root modulo `p` lifts to a unit of `ℤ_[p]`**: there is a unit `u` of `ℤ_[p]` whose
reduction modulo `p` is a primitive `(p - 1)`-st root of unity, that is, generates `(ZMod p)ˣ`. -/
theorem PadicInt.exists_unit_isPrimitiveRoot_toZMod (p : ℕ) [Fact p.Prime] :
    ∃ u : ℤ_[p]ˣ, IsPrimitiveRoot (toZMod (u : ℤ_[p])) (p - 1) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (ZMod p) (p - 1)
  have hp : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt
  obtain ⟨u, hu⟩ := IsLocalRing.surjective_units_map_of_local_ringHom toZMod
    (ZMod.ringHom_surjective _) inferInstance (hζ.isUnit hp).unit
  have hu : toZMod (u : ℤ_[p]) = ζ := by simpa using congrArg Units.val hu
  exact ⟨u, hu ▸ hζ⟩

namespace Nat.Coprime

/-- For a prime `p` coprime to `N` and any `ℤ_[p]`-algebra `R`, there exists `a : ℕ` congruent to
`1` modulo `N` and coprime to `p` such that `(a : R) ^ k - 1` is a unit in `R` for every `k : ℕ`
not divisible by `p - 1`. -/
theorem exists_modEq_one_forall_isUnit_pow_sub_one {p N : ℕ} [Fact p.Prime]
    {R : Type*} [Ring R] [Algebra ℤ_[p] R] (hN : p.Coprime N) :
    ∃ a : ℕ, a ≡ 1 [MOD N] ∧ p.Coprime a ∧
      ∀ k : ℕ, ¬ (p - 1) ∣ k → IsUnit ((a : R) ^ k - 1) := by
  obtain ⟨a, ha, hpa, hb⟩ := Nat.Coprime.exists_modEq_one_isPrimitiveRoot hN
  refine ⟨a, ha, hpa, fun k hk ↦ ?_⟩
  have h_unit : IsUnit ((a : ℤ_[p]) ^ k - 1) :=
    .of_map PadicInt.toZMod _ (by
      simpa [sub_eq_zero] using (hb.pow_eq_one_iff_dvd k).not.2 hk)
  simpa using h_unit.map (algebraMap ℤ_[p] R)

end Nat.Coprime

/-- There is a unit `u` of `ℤ_[p]` such that `u ^ k - 1` is a unit for every `k : ℕ` not divisible
by `p - 1`. -/
theorem PadicInt.exists_unit_forall_isUnit_pow_sub_one (p : ℕ) [Fact p.Prime] :
    ∃ u : ℤ_[p]ˣ, ∀ k : ℕ, ¬ p - 1 ∣ k → IsUnit ((u : ℤ_[p]) ^ k - 1) := by
  obtain ⟨a, -, ha, h⟩ :=
    Nat.Coprime.exists_modEq_one_forall_isUnit_pow_sub_one (R := ℤ_[p]) p.coprime_one_right
  exact ⟨(isUnit_natCast_of_coprime ha).unit, by simpa only [IsUnit.unit_spec] using h⟩

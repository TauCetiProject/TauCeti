/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.RingTheory.Valuation.Basic
import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.RingTheory.Valuation.FrobeniusElement

/-!
# Cyclotomic characters at Frobenius lifts and inertia of a valuation

Evaluates Mathlib's `modularCyclotomicCharacter` and `cyclotomicCharacter` on ring automorphisms
`σ : L ≃+* L` of a commutative integral domain `L` satisfying a Frobenius congruence
`v (σ x - x ^ q) < 1` for all `x` with `v x ≤ 1` with respect to a valuation `v : Valuation L Γ₀`,
as well as the inertia specialization `q = 1`.

## Main results

* `TauCeti.coe_modularCyclotomicCharacter_eq_of_valuation_sub_pow_lt_one`,
  `TauCeti.modularCyclotomicCharacter_eq_one_of_valuation_sub_lt_one`,
  `TauCeti.mem_ker_modularCyclotomicCharacter_iff_of_valuation_sub_pow_lt_one`: values and kernel
  of `modularCyclotomicCharacter` at Frobenius lifts and inertia elements when `v n = 1`.
* `TauCeti.coe_cyclotomicCharacter_eq_of_valuation_sub_pow_lt_one`: value of the `l`-adic
  `cyclotomicCharacter` at a Frobenius lift when `v l = 1` and `L` contains primitive `l ^ i`-th
  roots of unity for every `i`.
* `TauCeti.cyclotomicCharacter_eq_one_of_valuation_sub_lt_one`: triviality of the `l`-adic
  `cyclotomicCharacter` on inertia elements when `v l = 1` (requiring no roots-of-unity assumption
  on `L`).

## Attribution

Adapted from `New.IsFrob.cyclotomicCharMod_eq`, `New.IsFrob.mem_ker_cyclotomicCharMod_iff`,
`New.cyclotomicCharMod_eq_one_of_mem_inertiaGroup`, `New.IsFrob.cyclotomicChar_eq`, and
`New.cyclotomicChar_eq_one_of_mem_inertiaGroup` in
`grh/src/Lib/ClassField/Places/DecompositionCyclotomic.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from algebraically closed characteristic-0
fields to arbitrary commutative integral domains with a valuation and stated directly for Mathlib's
`modularCyclotomicCharacter` and `cyclotomicCharacter`.
-/

public section

namespace TauCeti

variable {L Γ₀ : Type*} [CommRing L] [IsDomain L] [LinearOrderedCommMonoidWithZero Γ₀]
  {v : Valuation L Γ₀} {σ : L ≃+* L}

/-- If `σ : L ≃+* L` satisfies the Frobenius congruence `v (σ x - x ^ q) < 1` for all `x` with
`v x ≤ 1` and `v n = 1`, then `modularCyclotomicCharacter L hn σ = q`. -/
theorem coe_modularCyclotomicCharacter_eq_of_valuation_sub_pow_lt_one {n q : ℕ} [NeZero n]
    (hn : Nat.card (rootsOfUnity n L) = n) (hvn : v n = 1)
    (hfrob : ∀ x, v x ≤ 1 → v (σ x - x ^ q) < 1) :
    (modularCyclotomicCharacter L hn σ : ZMod n) = q := by
  refine (modularCyclotomicCharacter.unique L hn σ (c := (q : ZMod n)) fun t ht ↦ ?_).symm
  have ht' : (t : L) ^ n = 1 := (mem_rootsOfUnity' n t).1 ht
  rw [ZMod.val_natCast, ← pow_eq_pow_mod q ht']
  exact v.eq_pow_of_valuation_sub_pow_lt_one hvn ht' hfrob

/-- An automorphism acting trivially modulo the maximal ideal of `v` lies in the kernel of
`modularCyclotomicCharacter` at any level `n` with `v n = 1`. -/
theorem modularCyclotomicCharacter_eq_one_of_valuation_sub_lt_one {n : ℕ} [NeZero n]
    (hn : Nat.card (rootsOfUnity n L) = n) (hvn : v n = 1)
    (hinertia : ∀ x, v x ≤ 1 → v (σ x - x) < 1) :
    modularCyclotomicCharacter L hn σ = 1 :=
  Units.ext <| by
    simpa only [Units.val_one, Nat.cast_one] using
      coe_modularCyclotomicCharacter_eq_of_valuation_sub_pow_lt_one (q := 1) hn hvn
        (fun x hx ↦ by simpa only [pow_one] using hinertia x hx)

/-- Under the Frobenius congruence `v (σ x - x ^ q) < 1` with `v n = 1`, `σ` lies in the kernel of
`modularCyclotomicCharacter` if and only if `q ≡ 1 [MOD n]`. -/
theorem mem_ker_modularCyclotomicCharacter_iff_of_valuation_sub_pow_lt_one {n q : ℕ} [NeZero n]
    (hn : Nat.card (rootsOfUnity n L) = n) (hvn : v n = 1)
    (hfrob : ∀ x, v x ≤ 1 → v (σ x - x ^ q) < 1) :
    σ ∈ (modularCyclotomicCharacter L hn).ker ↔ q ≡ 1 [MOD n] := by
  rw [MonoidHom.mem_ker, ← Units.val_inj, Units.val_one,
    coe_modularCyclotomicCharacter_eq_of_valuation_sub_pow_lt_one hn hvn hfrob,
    ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]

/-- If `σ : L ≃+* L` satisfies `v (σ x - x ^ q) < 1` for all `x` with `v x ≤ 1`, `v l = 1` for a
prime `l`, and `L` contains primitive `l ^ i`-th roots of unity for every `i`, then the `l`-adic
cyclotomic character takes the value `q` at `σ`. -/
theorem coe_cyclotomicCharacter_eq_of_valuation_sub_pow_lt_one {l q : ℕ} [Fact l.Prime]
    [∀ i, HasEnoughRootsOfUnity L (l ^ i)] (hvl : v l = 1)
    (hfrob : ∀ x, v x ≤ 1 → v (σ x - x ^ q) < 1) :
    (cyclotomicCharacter L l σ : ℤ_[l]) = q :=
  coe_cyclotomicCharacter_eq_natCast l (c := q) fun r _ hζ ↦
    v.eq_pow_of_valuation_sub_pow_lt_one (by rw [Nat.cast_pow, map_pow, hvl, one_pow]) hζ hfrob

/-- An automorphism acting trivially modulo the maximal ideal of `v` lies in the kernel of the
`l`-adic cyclotomic character whenever `v l = 1` (requiring no roots-of-unity assumption on `L`).
-/
theorem cyclotomicCharacter_eq_one_of_valuation_sub_lt_one {l : ℕ} [Fact l.Prime]
    (hvl : v l = 1) (hinertia : ∀ x, v x ≤ 1 → v (σ x - x) < 1) :
    cyclotomicCharacter L l σ = 1 :=
  (cyclotomicCharacter_eq_of_forall_pow_eq_one l (h := 1) fun _ _ ht ↦ by
    simpa only [pow_one, RingAut.one_apply] using v.eq_pow_of_valuation_sub_pow_lt_one (q := 1)
      (by rw [Nat.cast_pow, map_pow, hvl, one_pow]) ht
      fun x hx ↦ by simpa only [pow_one] using hinertia x hx).trans (map_one _)

end TauCeti

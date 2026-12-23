/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.ResidueCharacteristic

/-!
# The decomposition group at a place above `q` and the roots of unity of order dividing `q - 1`

Let a group `Γ` act on a field `Ω` by ring automorphisms and let `A` be a valuation subring of
`Ω` whose residue field has prime characteristic `q`. Every root of unity `ζ` of order dividing
`q - 1` is congruent modulo the maximal ideal of `A` to an integer, since its residue is a root of
`X ^ q - X` and so lies in the prime field. An element `σ` of the decomposition group of `A` fixes
integers and preserves the maximal ideal, so `σ ζ ≡ ζ`, and two roots of unity of order prime to
`q` that are congruent are equal. Hence the decomposition group fixes these roots of unity.

## Main results

* `ValuationSubring.smul_eq_of_mem_decompositionGroup_of_pow_eq_one`: an element of the
  decomposition group of `A` fixes every `N`-th root of unity for `N ∣ q - 1`.
* `ValuationSubring.modularCyclotomicCharacter_eq_one_of_mem_decompositionGroup`: for `N ∣ q - 1`,
  the decomposition group lies in the kernel of the mod `N` cyclotomic character.

## Provenance

Adapted from `New.decompGroup_le_cycloGalGroup` in
`grh/src/Lib/ClassField/GreenbergWiles/SelmerModules.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), stated here
for any valuation subring of any field and any group acting by ring automorphisms, with the
residue characteristic read from `A.valuation q < 1`.
-/

public section

namespace ValuationSubring

variable {Ω : Type*} [Field Ω] {Γ : Type*} [Group Γ] [MulSemiringAction Γ Ω]
  {A : ValuationSubring Ω} {q : ℕ} {σ : Γ}

/-- **The decomposition group fixes the roots of unity of order dividing `q - 1`.** If the prime
`q` lies in the maximal ideal of `A` and `N ∣ q - 1`, every element of the decomposition group of
`A` fixes every `N`-th root of unity. -/
theorem smul_eq_of_mem_decompositionGroup_of_pow_eq_one (hq : q.Prime)
    (hqA : A.valuation q < 1) {N : ℕ} (hN : N ∣ q - 1) (hσ : σ ∈ A.decompositionGroup Γ) {ζ : Ω}
    (hζ : ζ ^ N = 1) : σ • ζ = ζ := by
  have hq1 : q - 1 ≠ 0 := by have := hq.two_le; omega
  have hN0 : N ≠ 0 := by rintro rfl; exact hq1 (zero_dvd_iff.1 hN)
  have hζA : ζ ∈ A := (A.valuation_le_one_iff ζ).1 (A.valuation.map_eq_one_of_pow_eq_one hN0 hζ).le
  have hζq : ζ ^ q = ζ := by
    obtain ⟨k, hk⟩ := hN
    rw [← Nat.sub_add_cancel hq.one_le, pow_succ, hk, pow_mul, hζ, one_pow, one_mul]
  obtain ⟨n, hn⟩ := A.exists_valuation_sub_intCast_lt_one_of_pow_eq_self hq hqA hζA hζq
  -- `σ ζ - n = σ (ζ - n)` lies in the maximal ideal, as `ζ - n` does
  have hσn : A.valuation (σ • ζ - n) < 1 := by
    have h := smul_mem_nonunits_of_mem_decompositionGroup Γ A hσ (A.mem_nonunits_iff.2 hn)
    rwa [smul_sub, show σ • (n : Ω) = n from map_intCast (MulSemiringAction.toRingHom Γ Ω σ) n,
      A.mem_nonunits_iff] at h
  have hsub : A.valuation (σ • ζ - ζ) < 1 := by
    rw [show σ • ζ - ζ = (σ • ζ - n) - (ζ - n) by ring]
    exact (A.valuation.map_sub _ _).trans_lt (max_lt hσn hn)
  -- `N` is prime to `q`, so congruent `N`-th roots of unity are equal
  have hNA : A.valuation N = 1 := by
    rw [A.valuation_natCast_eq_one_iff, (A.ringChar_residueField_eq_iff_valuation_lt_one hq).2 hqA]
    intro h
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) h
    have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hq1) hN
    omega
  exact A.valuation.eq_of_pow_eq_one_of_sub_lt_one (by rw [← smul_pow', hζ, smul_one]) hζ hNA hsub

/-- **The decomposition group lies in the kernel of the mod `N` cyclotomic character** at a place
above the prime `q`, for `N ∣ q - 1`. -/
theorem modularCyclotomicCharacter_eq_one_of_mem_decompositionGroup (hq : q.Prime)
    (hqA : A.valuation q < 1) {N : ℕ} [NeZero N] (hN : N ∣ q - 1)
    (hn : Nat.card (rootsOfUnity N Ω) = N) (hσ : σ ∈ A.decompositionGroup Γ) :
    modularCyclotomicCharacter Ω hn (MulSemiringAction.toRingEquiv Γ Ω σ) = 1 := by
  refine Units.ext ?_
  rw [Units.val_one, ← Nat.cast_one]
  refine (modularCyclotomicCharacter.unique Ω hn _ fun t ht ↦ ?_).symm
  have ht' : (t : Ω) ^ N = 1 := (mem_rootsOfUnity' N t).1 ht
  rw [ZMod.val_natCast, ← pow_eq_pow_mod 1 ht', pow_one, MulSemiringAction.toRingEquiv_apply_apply]
  exact smul_eq_of_mem_decompositionGroup_of_pow_eq_one hq hqA hN hσ ht'

end ValuationSubring

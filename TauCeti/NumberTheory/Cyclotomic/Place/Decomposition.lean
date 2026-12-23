/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic

/-!
# The decomposition group above `q` and cyclotomic characters of level dividing `q - 1`

Let a group `Γ` act on a field `Ω` by ring automorphisms and let `A` be a valuation subring of
`Ω` whose residue field has prime characteristic `q`. The decomposition group of `A` fixes every
root of unity of order dividing `q - 1`
(`ValuationSubring.smul_eq_of_mem_decompositionGroup_of_pow_eq_one`), so it lies in the kernel of
the mod `N` cyclotomic character for `N ∣ q - 1`.

## Main results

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
  exact smul_eq_of_mem_decompositionGroup_of_pow_eq_one Γ A hq hqA hN hσ ht'

end ValuationSubring

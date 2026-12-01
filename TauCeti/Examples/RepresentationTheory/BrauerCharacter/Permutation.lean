/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import TauCeti.RepresentationTheory.BrauerCharacter.Permutation

/-!
# Examples: the Brauer character of `Ind_1^{S₃}(1)` at `p = 2`

The module `Ind_1^{S₃}(1)` induced from the trivial module of the trivial subgroup is the regular
permutation module `k[S₃]`. Over a field `k` of characteristic `2` containing a primitive cube
root of unity (for instance `𝔽₄`), with `m = 3` and any `τ : rootsOfUnity 3 k ≃* rootsOfUnity 3 L`
into a domain `L`, its Brauer character takes the values `6` at `1` and `0` at the `3`-cycle
`r = (0 1 2)`, the numbers of fixed points (`Representation.brauerCharacter_ofMulAction`). These
are the values of ModularCharactersAndBlocks §2.1's `Ind_1^{S₃}(1)` Check.
-/

public section

namespace TauCeti.Examples.BrauerCharacterPermutation

open _root_.Representation

/-- The `3`-cycle `r = (0 1 2)` of `S₃`. -/
abbrev r : Equiv.Perm (Fin 3) := c[0, 1, 2]

theorem orderOf_r : orderOf r = 3 :=
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  orderOf_eq_prime (by decide) (by decide)

variable {k L : Type*} [Field k] [CommRing L] [IsDomain L] [HasEnoughRootsOfUnity k 3]
  (τ : rootsOfUnity 3 k ≃* rootsOfUnity 3 L)

-- The Brauer character of `k[S₃]` at `1` is `6`.
example : (ofMulAction k (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))).brauerCharacter 2 τ 1 = 6 := by
  rw [brauerCharacter_ofMulAction 2 τ (by simp) (by simp)]
  simp [MulAction.fixedBy, Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]

-- The Brauer character of `k[S₃]` at the `3`-cycle `r` is `0`: `r` fixes no element of `S₃`.
example : (ofMulAction k (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))).brauerCharacter 2 τ r = 0 := by
  rw [brauerCharacter_ofMulAction 2 τ (by rw [orderOf_r]; decide) (by rw [orderOf_r])]
  have : MulAction.fixedBy (Equiv.Perm (Fin 3)) r = ∅ := by
    ext x
    simp only [MulAction.mem_fixedBy, smul_eq_mul, Set.mem_empty_iff_false, iff_false]
    intro h
    exact absurd (mul_right_cancel (h.trans (one_mul x).symm)) (by decide)
  simp [this]

-- The same values through the induction formula for `H = 1`: `|1| φ(r) = #{x | x⁻¹ r x = 1} = 0`.
example : (Nat.card (⊥ : Subgroup (Equiv.Perm (Fin 3))) : L) *
    (ofMulAction k (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3) ⧸ (⊥ : Subgroup _))).brauerCharacter
      2 τ r = 0 := by
  rw [natCard_mul_brauerCharacter_ofMulAction 2 τ ⊥ (by rw [orderOf_r]; decide)
    (by rw [orderOf_r])]
  simp only [Subgroup.mem_bot]
  have : IsEmpty {x : Equiv.Perm (Fin 3) // x⁻¹ * r * x = 1} :=
    ⟨fun ⟨x, hx⟩ ↦ (by decide : r ≠ 1) <| calc
      r = x * (x⁻¹ * r * x) * x⁻¹ := by group
      _ = 1 := by rw [hx]; group⟩
  simp

end TauCeti.Examples.BrauerCharacterPermutation

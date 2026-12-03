/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import TauCeti.RepresentationTheory.BrauerCharacter.Permutation
public import TauCeti.RepresentationTheory.Symmetric.Standard
public import TauCeti.RepresentationTheory.Symmetric.Three.Endomorphism
import Mathlib.Algebra.Field.ZMod

/-!
# Examples: the Brauer character of `Ind_1^{S₃}(1)` at `p = 2`

The module `Ind_1^{S₃}(1)` induced from the trivial module of the trivial subgroup is the regular
permutation module `k[S₃]`. Over any field `k` containing a primitive cube root of unity (for
instance `𝔽₄`), with `p = 2`, `m = 3` and any `τ : rootsOfUnity 3 k ≃* rootsOfUnity 3 L` into a
domain `L`, its Brauer character takes the values `6` at `1` and `0` at the `3`-cycle
`r = (0 1 2)`, the numbers of fixed points (`Representation.brauerCharacter_ofMulAction`).

These values are `2·(1, 1) + 2·(2, −1)`. The trivial module has Brauer values `(1, 1)`
(`Representation.brauerCharacter_trivial`), and the standard representation of `S₃`, on the
vectors of `k[Fin 3]` whose coefficients sum to zero, has Brauer values `(2, −1)`, the number of
fixed points on `Fin 3` less one (`Representation.brauerCharacter_augmentationSubrepresentation`).
The standard representation is irreducible in characteristic `2`, since `3 ≠ 0` there
(`TauCeti.isIrreducible_standardRepresentation_fin_three`), so the Brauer character of `k[S₃]` is
twice the sum of the Brauer characters of these two simple modules at every element of `S₃`.

Over `𝔽₂`, which splits `S₃` without containing a primitive cube root of unity, the standard
representation is a simple module whose endomorphism ring is `𝔽₂`
(`TauCeti.bijective_algebraMap_intertwiningMap_standardRepresentation_fin_three`), as the §2.2
Check on `S₃` over `𝔽₂` records.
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

-- The value at `r` through the induction formula for `H = 1`: `|1| φ(r) = #{x | x⁻¹ r x = 1} = 0`.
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

/-- Every `2`-regular element of `S₃` has order dividing `3`. -/
theorem orderOf_dvd_three {g : Equiv.Perm (Fin 3)} (hg : Nat.Coprime 2 (orderOf g)) :
    orderOf g ∣ 3 := by
  have h : orderOf g ∣ Fintype.card (Equiv.Perm (Fin 3)) := orderOf_dvd_card
  rw [Fintype.card_perm, Fintype.card_fin] at h
  exact hg.symm.dvd_of_dvd_mul_right h

/-- An element of `S₃` of order dividing `3` fixes twice as many elements of `S₃` (under left
multiplication) as of `Fin 3`: `6 = 2 · 3` at the identity and `0 = 2 · 0` at a `3`-cycle. -/
theorem natCard_fixedBy_perm_eq {g : Equiv.Perm (Fin 3)} (hg : orderOf g ∣ 3) :
    Nat.card (MulAction.fixedBy (Equiv.Perm (Fin 3)) g) =
      2 * Nat.card (MulAction.fixedBy (Fin 3) g) := by
  have h3 : g ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.1 hg
  simp only [MulAction.fixedBy, smul_eq_mul, Equiv.Perm.smul_def, Nat.card_eq_fintype_card]
  clear hg
  revert g
  decide

-- The trivial module has Brauer character `1` at the `3`-cycle `r`.
example : (trivial k (Equiv.Perm (Fin 3)) k).brauerCharacter 2 τ r = 1 := by
  rw [brauerCharacter_trivial 2 τ (by rw [orderOf_r]; decide), Module.finrank_self,
    Nat.cast_one]

-- The standard representation of `S₃` has Brauer character `2` at `1`.
example : (TauCeti.standardRepresentation k (Fin 3)).brauerCharacter 2 τ 1 = 2 := by
  rw [← TauCeti.toRepresentation_augmentationSubrepresentation,
    brauerCharacter_augmentationSubrepresentation_eq_natCard_sub_one 2 τ (by simp) (by simp)]
  norm_num [MulAction.fixedBy_one_eq_univ, Nat.card_eq_fintype_card]

-- The standard representation of `S₃` has Brauer character `-1` at the `3`-cycle `r`, which fixes
-- no element of `Fin 3`.
example : (TauCeti.standardRepresentation k (Fin 3)).brauerCharacter 2 τ r = -1 := by
  rw [← TauCeti.toRepresentation_augmentationSubrepresentation,
    brauerCharacter_augmentationSubrepresentation_eq_natCard_sub_one 2 τ
      (by rw [orderOf_r]; decide) (by rw [orderOf_r])]
  have : MulAction.fixedBy (Fin 3) r = ∅ := by
    ext x
    simp only [MulAction.mem_fixedBy, Equiv.Perm.smul_def, Set.mem_empty_iff_false, iff_false]
    revert x
    decide
  simp [this]

-- In characteristic `2` the standard representation of `S₃` is irreducible.
example [CharP k 2] : (TauCeti.standardRepresentation k (Fin 3)).IsIrreducible :=
  TauCeti.isIrreducible_standardRepresentation_fin_three <| by
    have h : ((3 : ℕ) : k) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff k 2]
      decide
    exact_mod_cast h

/-- **`Ind_1^{S₃}(1) = 2·(1, 1) + 2·(2, −1)`.** At every element of `S₃`, the Brauer character
at `p = 2` of the regular module `k[S₃]` is twice the sum of those of the trivial module and of
the standard representation. Both sides vanish at the transpositions, which are `2`-singular. -/
theorem brauerCharacter_regular_eq (g : Equiv.Perm (Fin 3)) :
    (ofMulAction k (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))).brauerCharacter 2 τ g =
      2 * (trivial k (Equiv.Perm (Fin 3)) k).brauerCharacter 2 τ g +
        2 * (TauCeti.standardRepresentation k (Fin 3)).brauerCharacter 2 τ g := by
  by_cases hg : Nat.Coprime 2 (orderOf g)
  · have h3 := orderOf_dvd_three hg
    rw [brauerCharacter_ofMulAction 2 τ hg h3, brauerCharacter_trivial 2 τ hg,
      ← TauCeti.toRepresentation_augmentationSubrepresentation,
      brauerCharacter_augmentationSubrepresentation_eq_natCard_sub_one 2 τ hg h3,
      natCard_fixedBy_perm_eq h3, Module.finrank_self]
    push_cast
    ring
  · simp [brauerCharacter_of_not_coprime 2 τ _ hg]

/-- **The endomorphism ring of the standard representation of `S₃` is `F`**, in particular `𝔽₂`
over `𝔽₂`, which splits `S₃` although it contains no primitive cube root of unity. -/
noncomputable def standardEndAlgEquiv (F : Type*) [Field F] :
    F ≃ₐ[F] IntertwiningMap (TauCeti.standardRepresentation F (Fin 3))
      (TauCeti.standardRepresentation F (Fin 3)) :=
  AlgEquiv.ofBijective (Algebra.ofId _ _)
    TauCeti.bijective_algebraMap_intertwiningMap_standardRepresentation_fin_three

-- Over `𝔽₂` the endomorphisms of the standard representation of `S₃` form a line.
example := TauCeti.finrank_intertwiningMap_standardRepresentation_fin_three (k := ZMod 2)

end TauCeti.Examples.BrauerCharacterPermutation

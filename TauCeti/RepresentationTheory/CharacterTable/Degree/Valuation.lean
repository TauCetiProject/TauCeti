/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Table
import TauCeti.RepresentationTheory.Character.Basic
import TauCeti.RepresentationTheory.GroupAlgebra.Split

/-!
# The exponent of a prime in a character degree

For a character `χ` of a group `G` over a field of characteristic zero and a prime `p`, this file
defines the exponent `ν(χ(1))` of `p` in the degree `χ(1)`. For a finite group and an absolutely
irreducible character it is at most the exponent of `p` in `|G|`, because the degree divides `|G|`.
The heights and defects of the characters of a `p`-block are defined through this exponent.

## Main definitions

* `TauCeti.degreeValuation p χ`: the exponent of `p` in `χ(1)`, for any function `χ : G → K`.

## Main results

* `TauCeti.degreeValuation_eq`: if `χ(1) = n`, it is the exponent of `p` in `n`.
* `TauCeti.degreeValuation_character`: for the character of a representation `V` it is the exponent
  of `p` in `dim V`.
* `Representation.IsAbsolutelyIrreducible.degreeValuation_character_le`,
  `TauCeti.degreeValuation_le_of_mem_irreducibleCharacters`: the bound by the exponent of `p` in
  `|G|`, for an absolutely irreducible representation and for the irreducible characters over a
  splitting field.
-/

public section

namespace TauCeti

section DegreeValuation

variable {G K : Type*} [One G] [AddMonoidWithOne K]

/-- The **exponent of `p` in the degree** of `χ : G → K`: for `K` of characteristic zero and
`χ(1) = n` a natural number, as for every character `χ`, it is the exponent `ν(n)` of `p` in `n`
(`TauCeti.degreeValuation_eq`). It is a junk value when `χ(1)` is not a natural number. -/
noncomputable def degreeValuation (p : ℕ) (χ : G → K) : ℕ :=
  (Function.invFun (Nat.cast : ℕ → K) (χ 1)).factorization p

/-- The defining formula of `TauCeti.degreeValuation`. -/
theorem degreeValuation_def (p : ℕ) (χ : G → K) :
    degreeValuation p χ = (Function.invFun (Nat.cast : ℕ → K) (χ 1)).factorization p := by
  rw [degreeValuation]

/-- The exponent of `p` in the degree only depends on the value at `1`, so it is unchanged under
composition with a map that preserves `1`, for instance a homomorphism of groups. -/
@[simp]
theorem degreeValuation_comp {G' F : Type*} [One G'] [FunLike F G' G] [OneHomClass F G' G]
    (p : ℕ) (χ : G → K) (f : F) : degreeValuation p (χ ∘ f) = degreeValuation p χ := by
  simp [degreeValuation_def]

/-- The exponent of `p` in the degree does not change when the values of `χ` are read in a larger
field, or are moved by an automorphism of the field. -/
@[simp]
theorem degreeValuation_ringHom_comp {K L : Type*} [DivisionRing K] [Semiring L] [Nontrivial L]
    (f : K →+* L) (p : ℕ) (χ : G → K) :
    degreeValuation p (f ∘ χ) = degreeValuation p χ := by
  -- `f (χ 1)` is the image of `n : ℕ` exactly when `χ 1` is, so both sides choose the same `n`.
  have h : (fun n : ℕ ↦ (n : L) = f (χ 1)) = fun n : ℕ ↦ (n : K) = χ 1 :=
    funext fun n ↦ by rw [← map_natCast f, f.injective.eq_iff]
  rw [degreeValuation_def, degreeValuation_def, Function.comp_apply, Function.invFun,
    Function.invFun, h]

/-- If `χ(1) = n`, then `degreeValuation p χ` is the exponent of `p` in `n`. -/
theorem degreeValuation_eq [CharZero K] {p : ℕ} {χ : G → K} {n : ℕ} (h : χ 1 = n) :
    degreeValuation p χ = n.factorization p := by
  rw [degreeValuation_def, h, Function.leftInverse_invFun Nat.cast_injective n]

/-- At a number `p` that is not prime the exponent is `0`. -/
theorem degreeValuation_of_not_prime {p : ℕ} (hp : ¬p.Prime) (χ : G → K) :
    degreeValuation p χ = 0 := by
  rw [degreeValuation_def, Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The trivial character has degree `1`, so the exponent of every `p` in its degree is `0`. -/
@[simp]
theorem degreeValuation_const_one [CharZero K] (p : ℕ) :
    degreeValuation p (fun _ : G ↦ (1 : K)) = 0 := by
  rw [degreeValuation_eq (n := 1) (by simp), Nat.factorization_one, zero_apply]

/-- A linear character has degree `1`, so the exponent of every `p` in its degree is `0`. -/
@[simp]
theorem degreeValuation_linear {G K : Type*} [Monoid G] [Semiring K] [CharZero K] (p : ℕ)
    (χ : G →* Kˣ) : degreeValuation p (fun g ↦ (χ g : K)) = 0 := by
  rw [degreeValuation_eq (n := 1) (by simp), Nat.factorization_one, zero_apply]

end DegreeValuation

section DegreeOfCharacter

variable {G K : Type*} [Field K] [CharZero K]

/-- The exponent of `p` in the degree of the character of a representation `V` is the exponent of
`p` in `dim V`. -/
@[simp]
theorem degreeValuation_character [Monoid G] {V : Type*} [AddCommGroup V] [Module K V] (p : ℕ)
    (ρ : Representation K G V) :
    degreeValuation p ρ.character = (Module.finrank K V).factorization p := by
  by_cases hV : FiniteDimensional K V
  · exact degreeValuation_eq ρ.char_one
  · -- Both the trace and `finrank` are `0` by convention.
    refine degreeValuation_eq ?_
    rw [Module.finrank_of_not_finite hV, ρ.character_eq_zero_of_not_finite hV, Pi.zero_apply,
      Nat.cast_zero]

/-- **The exponent of `p` in the degree of an absolutely irreducible character is at most that in
`|G|`**, since the degree divides `|G|`. -/
theorem _root_.Representation.IsAbsolutelyIrreducible.degreeValuation_character_le [Group G]
    [Finite G] {V : Type*} [AddCommGroup V] [Module K V] {ρ : Representation K G V}
    (hρ : ρ.IsAbsolutelyIrreducible) (p : ℕ) :
    degreeValuation p ρ.character ≤ (Nat.card G).factorization p := by
  have := hρ.finiteDimensional
  rw [degreeValuation_character]
  exact (Nat.factorization_le_iff_dvd hρ.finrank_pos.ne' Nat.card_pos.ne').2 hρ.finrank_dvd_card p

open CategoryTheory in
/-- **The exponent of `p` in the degree of an irreducible character over a splitting field is at
most that in `|G|`.** The field `K` splits `G`: every simple finite-dimensional representation of
`G` over `K` has a one-dimensional endomorphism space. This applies to every character of a block,
by `TauCeti.blockCharacters_subset_irreducibleCharacters`. -/
theorem degreeValuation_le_of_mem_irreducibleCharacters [Group G] [Finite G]
    (hK : ∀ V : FDRep K G, Simple V → Module.finrank K (V ⟶ V) = 1) (p : ℕ) {χ : G → K}
    (hχ : χ ∈ irreducibleCharacters K G) :
    degreeValuation p χ ≤ (Nat.card G).factorization p := by
  obtain ⟨n, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.1 hχ
  exact (hρ.isAbsolutelyIrreducible_of_scalarSchur hK).degreeValuation_character_le p

end DegreeOfCharacter

end TauCeti

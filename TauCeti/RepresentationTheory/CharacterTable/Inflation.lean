/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Pairing
public import TauCeti.RepresentationTheory.CharacterTable.Table
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.RepresentationTheory.CharacterTable.Automorphism
import TauCeti.RepresentationTheory.CharacterTable.Kernel
import TauCeti.RepresentationTheory.Induction.Clifford.Basic
import TauCeti.RepresentationTheory.Quotient

/-!
# Inflation of characters

Let `f : G →* H` be a surjective homomorphism of groups with kernel `N`, for instance the quotient
map `G →* G ⧸ N` of a normal subgroup. Composition with `f` is the **inflation** of
functions from `H` to `G`; on class functions it is `TauCeti.ClassFunction.comap f`. This file
proves, over a field `k` that need not be algebraically closed:

* for finite groups, inflation preserves the character pairing,
  `⟨α ∘ f, β ∘ f⟩_G = ⟨α, β⟩_H`, if `|N|` is nonzero in `k`. In characteristic `p` dividing `|N|`
  the left side is `0`, because `|G| = 0` in `k`;
* in characteristic zero, inflation is a bijection from the irreducible characters of `H` onto the
  irreducible characters `χ` of `G` with `N` in their kernel, that is, with `χ n = χ 1` for all
  `n ∈ N`. Here the groups may be infinite.

## Main results

* `TauCeti.ClassFunction.characterPairing_comap_of_surjective`: inflation preserves the pairing.
* `TauCeti.comp_mem_irreducibleCharacters_iff`: a function on `H` is an irreducible character
  exactly when its inflation is one.
* `TauCeti.bijOn_comp_irreducibleCharacters`: inflation as a bijection of irreducible characters.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, §4.2, p. 53.
* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze 2024,
  §8.1, p. 51.
-/

public section

namespace TauCeti

namespace ClassFunction

/-- **Inflation preserves the character pairing.** Pulling two class functions back along a
surjection `f : G →* H` does not change their pairing, if the order of the kernel is nonzero in the
field of coefficients. -/
theorem characterPairing_comap_of_surjective {k G H : Type*} [Semifield k] [Group G] [Fintype G]
    [Group H] [Fintype H] (f : G →* H) (hf : Function.Surjective f)
    (hk : (Nat.card f.ker : k) ≠ 0) (α β : ClassFunction k H) :
    characterPairing (comap f α) (comap f β) = characterPairing α β := by
  have hcard : Nat.card G = Nat.card f.ker * Nat.card H :=
    (Subgroup.card_ker_mul_card_of_surjective hf).symm
  have hsum := f.sum_comp_of_surjective hf fun h ↦ α.val h * β.val h⁻¹
  simp only [characterPairing_apply, comap_apply, map_inv, hsum, hcard, Nat.cast_mul, mul_inv,
    nsmul_eq_mul]
  field_simp

end ClassFunction

section Irreducible

variable {k G H : Type*} [Field k] [CharZero k] [Group G] [Group H] {f : G →* H}

/-- **A function on `H` is an irreducible character exactly when its inflation is one.** -/
theorem comp_mem_irreducibleCharacters_iff (hf : Function.Surjective f)
    {β : H → k} : β ∘ f ∈ irreducibleCharacters k G ↔ β ∈ irreducibleCharacters k H := by
  refine ⟨fun h ↦ ?_, f.comp_mem_irreducibleCharacters hf⟩
  obtain ⟨n, ρ, hρ, h⟩ := mem_irreducibleCharacters_iff.1 h
  have := ρ.isSemisimpleRepresentation_comp_subtype_of_isIrreducible (N := f.ker)
  obtain ⟨σ, rfl⟩ := (ρ.exists_comp_eq_iff_ker_le hf).2 <|
    ρ.le_ker_iff_forall_character_eq.2 fun n hn ↦ by
      rw [h, Function.comp_apply, Function.comp_apply, MonoidHom.mem_ker.1 hn, map_one]
  exact mem_irreducibleCharacters_iff.2 ⟨n, σ, (f.isIrreducible_comp_surjective_iff hf σ).1 hρ,
    hf.injective_comp_right ((σ.character_comp f).symm.trans h)⟩

/-- **Inflation is a bijection of irreducible characters.** In characteristic zero, composition with
a surjection `f : G →* H` is a bijection from the irreducible characters of `H`
onto the irreducible characters of `G` whose kernel contains that of `f`, that is, which take their
value at `1` on all of `f.ker`. -/
theorem bijOn_comp_irreducibleCharacters (hf : Function.Surjective f) :
    Set.BijOn (fun β : H → k ↦ β ∘ f) (irreducibleCharacters k H)
      {χ | χ ∈ irreducibleCharacters k G ∧ ∀ n ∈ f.ker, χ n = χ 1} := by
  refine ⟨fun β hβ ↦ ⟨(comp_mem_irreducibleCharacters_iff hf).2 hβ, fun n hn ↦ by
    simp [MonoidHom.mem_ker.1 hn]⟩, hf.injective_comp_right.injOn, fun χ ⟨hχ, hker⟩ ↦ ?_⟩
  obtain ⟨n, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.1 hχ
  have := ρ.isSemisimpleRepresentation_comp_subtype_of_isIrreducible (N := f.ker)
  obtain ⟨σ, rfl⟩ := (ρ.exists_comp_eq_iff_ker_le hf).2 (ρ.le_ker_iff_forall_character_eq.2 hker)
  rw [σ.character_comp] at hχ ⊢
  exact ⟨σ.character, (comp_mem_irreducibleCharacters_iff hf).1 hχ, rfl⟩

end Irreducible

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Pairing
public import TauCeti.RepresentationTheory.CharacterTable.Table
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.RepresentationTheory.Induction.Clifford.Basic
import TauCeti.RepresentationTheory.Induction.Restriction
import TauCeti.RepresentationTheory.Quotient
import TauCeti.RepresentationTheory.Semisimple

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
* `Representation.le_ker_iff_forall_character_eq`: in characteristic zero, a subgroup with
  semisimple restriction lies in the kernel of a representation exactly when the character is
  constant on it.
* `TauCeti.comp_mem_irreducibleCharacters_iff`: a function on `H` is an irreducible character
  exactly when its inflation is one.
* `TauCeti.bijOn_comp_irreducibleCharacters`: inflation as a bijection of irreducible characters.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, §4.2, p. 53.
* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze 2024,
  §8.1, p. 51.
-/

public section

open Module

/-- **The kernel of a representation, read from its character.** In characteristic zero, let `ρ` be
a finite-dimensional representation of `G` whose restriction to the subgroup `N` is semisimple, for
instance because `N` is finite, or because `ρ` is irreducible and `N` is normal. Then `N` acts
trivially exactly when the character takes the value `χ 1` on all of `N`. -/
theorem Representation.le_ker_iff_forall_character_eq {k G V : Type*} [Field k] [CharZero k]
    [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k G V)
    {N : Subgroup G} [IsSemisimpleRepresentation (ρ.comp N.subtype)] :
    N ≤ ρ.ker ↔ ∀ n ∈ N, ρ.character n = ρ.character 1 := by
  refine ⟨fun h n hn ↦ ?_, fun h n hn ↦ ?_⟩
  · rw [character, character, MonoidHom.mem_ker.1 (h hn), ρ.map_one]
  · -- The restriction to `N` has the character of the trivial representation of dimension `dim V`.
    have : IsSemisimpleRepresentation (trivial k N V) := ⟨fun W ↦ by
      obtain ⟨C, hC⟩ := exists_isCompl W.toSubmodule
      exact ⟨⟨C, fun _ _ hv ↦ hv⟩, Subrepresentation.isCompl_toSubmodule.1 hC⟩⟩
    have htriv (m : N) : trivial k N V m = 1 := LinearMap.ext fun v ↦ by simp
    have hchar : character (ρ.comp N.subtype) = character (trivial k N V) := funext fun m ↦ by
      rw [character_comp, Function.comp_apply, Subgroup.subtype_apply, h m m.property, char_one,
        character, htriv, LinearMap.trace_one]
    obtain ⟨e⟩ := nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation _ _ hchar
    refine MonoidHom.mem_ker.2 (LinearMap.ext fun v ↦ e.toLinearEquiv.injective ?_)
    have := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' ⟨n, hn⟩) v
    simpa using this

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
  simp only [mem_irreducibleCharacters_iff]
  refine exists_congr fun n ↦ ⟨fun ⟨ρ, hρ, h⟩ ↦ ?_, fun ⟨ρ, hρ, h⟩ ↦
    ⟨ρ.comp f, (f.isIrreducible_comp_surjective_iff hf ρ).2 hρ, by
      rw [Representation.character_comp, h]⟩⟩
  have := ρ.isSemisimpleRepresentation_comp_subtype_of_isIrreducible (N := f.ker)
  have hker : f.ker ≤ ρ.ker := ρ.le_ker_iff_forall_character_eq.2 fun n hn ↦ by
    rw [h, Function.comp_apply, Function.comp_apply, MonoidHom.mem_ker.1 hn, map_one]
  have := ρ.isTrivial_comp_subtype_iff_le_ker.2 hker
  refine ⟨ρ.ofSurjective f hf, ?_, hf.injective_comp_right ?_⟩
  · rwa [← f.isIrreducible_comp_surjective_iff hf, ρ.ofSurjective_comp]
  · simpa only [← Representation.character_comp, ρ.ofSurjective_comp] using h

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
  have := ρ.isTrivial_comp_subtype_iff_le_ker.2 (ρ.le_ker_iff_forall_character_eq.2 hker)
  have h : (ρ.ofSurjective f hf).character ∘ f = ρ.character := by
    rw [← Representation.character_comp, ρ.ofSurjective_comp]
  exact ⟨_, (comp_mem_irreducibleCharacters_iff hf).1 (h ▸ hχ), h⟩

end Irreducible

end TauCeti

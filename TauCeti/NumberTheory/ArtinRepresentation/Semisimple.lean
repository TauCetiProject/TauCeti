/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.NumberTheory.ArtinRepresentation.FiniteLevel
public import TauCeti.RepresentationTheory.CharacterTable.Pairing

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RepresentationTheory.Compact.Semisimple
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Irreducible

/-!
# Semisimplicity, irreducibility and characters of Artin representations

This file transports the character theory of finite groups to Artin representations of a field
`F`. Every Artin representation is semisimple (`TauCeti.ArtinRep.isSemisimpleRepresentation`):
the absolute Galois group is compact and the action is continuous, so Maschke's theorem with Haar
averaging applies. Consequently two Artin representations are equivalent exactly when their
characters agree (`TauCeti.ArtinRep.nonempty_equiv_iff_character_eq`).

For any normal subextension `L` of `AlgebraicClosure F / F` containing the Artin fields of the
representations involved, each representation descends to a representation `toFinite` of
`Gal(L/F)` (`TauCeti.ArtinRep.toFinite`), and restriction `G_F → Gal(L/F)` is surjective. Hence
equivalence, irreducibility, intertwiners and invariants of Artin representations are those of
their descents. The absolute Galois group is infinite, so the character pairing is formed at a
finite level: when `L` is moreover finite over `F`, the group `Gal(L/F)` is finite and the
descents are computed by the pairing `TauCeti.ClassFunction.characterPairing` of characters of
`Gal(L/F)`:

* the intertwiners from `ρ` to `τ` form a space of dimension `⟨χ_ρ, χ_τ⟩`; for `ρ` irreducible this
  is the multiplicity of `ρ` in `τ`;
* the invariants of `ρ` form a space of dimension `⟨1, χ_ρ⟩`;
* `ρ` is irreducible exactly when `⟨χ_ρ, χ_ρ⟩ = 1`.

None of these depends on the choice of `L`, since the left-hand sides do not.

## Main results

* `TauCeti.ArtinRep.isSemisimpleRepresentation`: every Artin representation is semisimple.
* `TauCeti.ArtinRep.nonempty_equiv_iff_character_eq`: Artin representations are determined up to
  equivalence by their characters.
* `TauCeti.ArtinRep.nonempty_equiv_toFinite_iff`: two Artin representations are equivalent exactly
  when their descents to a common normal subextension are.
* `TauCeti.ArtinRep.isIrreducible_toFinite_iff`: an Artin representation is irreducible exactly
  when its descent to a normal subextension is.
* `TauCeti.ArtinRep.finrank_intertwiningMap_eq_characterPairing`: the dimension of the space of
  intertwiners is the character pairing at a finite level.
* `TauCeti.ArtinRep.finrank_invariants_eq_characterPairing`: the dimension of the invariants is the
  pairing with the trivial character.
* `TauCeti.ArtinRep.isIrreducible_iff_characterPairing_eq_one`: the irreducibility criterion
  `⟨χ_ρ, χ_ρ⟩ = 1`.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §§2.3–2.6.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §10.
-/

public section

noncomputable section

namespace TauCeti

namespace ArtinRep

open ClassFunction

variable {F : Type*} [Field F] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-! ### Semisimplicity and characters -/

/-- **Every Artin representation is semisimple**: every subrepresentation has an invariant
complement. The absolute Galois group is compact and the action is continuous, so this is
complete reducibility for compact groups. -/
instance isSemisimpleRepresentation (ρ : ArtinRep F V) :
    ρ.toRepresentation.IsSemisimpleRepresentation :=
  ρ.toContRepresentation.isSemisimpleRepresentation_of_continuous ρ.continuous

/-- **Artin representations are determined by their characters**: two Artin representations of
`F` are equivalent exactly when their characters agree. -/
theorem nonempty_equiv_iff_character_eq (ρ : ArtinRep F V) (τ : ArtinRep F W) :
    Nonempty (ρ.toRepresentation.Equiv τ.toRepresentation) ↔ ρ.character = τ.character :=
  ContRepresentation.nonempty_equiv_iff_character_eq ρ.continuous τ.continuous

/-! ### Descent to a normal subextension -/

section FiniteLevel

variable {L : IntermediateField F (AlgebraicClosure F)} [Normal F L]

/-- Two Artin representations have the same character exactly when their descents to a common
normal subextension `L` do, since restriction to `L` is surjective. -/
theorem character_toFinite_eq_iff {ρ : ArtinRep F V} {τ : ArtinRep F W}
    (hρ : ρ.artinField ≤ L) (hτ : τ.artinField ≤ L) :
    (ρ.toFinite L hρ).character = (τ.toFinite L hτ).character ↔ ρ.character = τ.character := by
  refine ⟨fun h ↦ ContinuousMap.ext fun g ↦ ?_, fun h ↦ funext fun x ↦ ?_⟩
  · exact (character_toFinite_restrictNormalHom hρ g).symm.trans
      ((congrFun h _).trans (character_toFinite_restrictNormalHom hτ g))
  · obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := L) (AlgebraicClosure F) x
    exact (character_toFinite_restrictNormalHom hρ g).trans
      ((DFunLike.congr_fun h g).trans (character_toFinite_restrictNormalHom hτ g).symm)

/-- **Equivalence of the descents**: two Artin representations are equivalent exactly when their
descents to a common normal subextension `L` are equivalent representations of `Gal(L/F)`, since
restriction to `L` is surjective. -/
theorem nonempty_equiv_toFinite_iff {ρ : ArtinRep F V} {τ : ArtinRep F W}
    (hρ : ρ.artinField ≤ L) (hτ : τ.artinField ≤ L) :
    Nonempty ((ρ.toFinite L hρ).Equiv (τ.toFinite L hτ)) ↔
      Nonempty (ρ.toRepresentation.Equiv τ.toRepresentation) :=
  -- As in `TauCeti.ArtinRep.isIrreducible_toFinite_iff`, the composites with restriction are
  -- representations of `Gal(AlgebraicClosure F/F)`, matched with `Field.absoluteGaloisGroup F`
  -- up to unfolding.
  (Representation.nonempty_equiv_comp_iff_of_surjective (AlgEquiv.restrictNormalHom L)
    (AlgEquiv.restrictNormalHom_surjective _)).symm.trans <|
    iff_of_eq <| congrArg₂ (fun (σ₁ : Representation ℂ (Field.absoluteGaloisGroup F) V)
        (σ₂ : Representation ℂ (Field.absoluteGaloisGroup F) W) ↦ Nonempty (σ₁.Equiv σ₂))
      (toRepresentation_eq_toFinite_comp hρ).symm (toRepresentation_eq_toFinite_comp hτ).symm

/-- **Irreducibility of the descent**: an Artin representation is irreducible exactly when its
descent to a normal subextension `L` containing its Artin field is irreducible. -/
@[simp]
theorem isIrreducible_toFinite_iff {ρ : ArtinRep F V} (h : ρ.artinField ≤ L) :
    (ρ.toFinite L h).IsIrreducible ↔ ρ.toRepresentation.IsIrreducible :=
  -- Restriction to `L` is surjective and `ρ.toRepresentation` is `toFinite` composed with it. The
  -- composite is a representation of `Gal(AlgebraicClosure F/F)`, which is
  -- `Field.absoluteGaloisGroup F` by definition, so the two steps are chained up to unfolding.
  (MonoidHom.isIrreducible_comp_surjective_iff _ (AlgEquiv.restrictNormalHom_surjective _)
    _).symm.trans
    (iff_of_eq (congrArg Representation.IsIrreducible (toRepresentation_eq_toFinite_comp h).symm))

/-- Inflation from a finite normal extension preserves and reflects irreducibility. -/
@[simp↓]
theorem _root_.Representation.isIrreducible_ofFinite_iff [FiniteDimensional F L]
    (σ : Representation ℂ Gal(L/F) V) :
    (ofFinite L σ).toRepresentation.IsIrreducible ↔ σ.IsIrreducible := by
  rw [← isIrreducible_toFinite_iff (artinField_ofFinite_le σ), toFinite_ofFinite]

/-- The intertwiners between two Artin representations have the dimension of the intertwiners
between their descents to a common normal subextension `L`: restriction to `L` is surjective, so a
linear map intertwines the descents exactly when it intertwines the Artin representations. -/
theorem finrank_intertwiningMap_toFinite {ρ : ArtinRep F V} {τ : ArtinRep F W}
    (hρ : ρ.artinField ≤ L) (hτ : τ.artinField ≤ L) :
    Module.finrank ℂ ((ρ.toFinite L hρ).IntertwiningMap (τ.toFinite L hτ)) =
      Module.finrank ℂ (ρ.toRepresentation.IntertwiningMap τ.toRepresentation) :=
  -- As in `TauCeti.ArtinRep.isIrreducible_toFinite_iff`, the composites with restriction are
  -- representations of `Gal(AlgebraicClosure F/F)`, matched with `Field.absoluteGaloisGroup F`
  -- up to unfolding.
  (Representation.IntertwiningMap.resLinearEquivOfSurjective (AlgEquiv.restrictNormalHom L)
    (AlgEquiv.restrictNormalHom_surjective _)).finrank_eq.trans <|
    congrArg₂ (fun (σ₁ : Representation ℂ (Field.absoluteGaloisGroup F) V)
        (σ₂ : Representation ℂ (Field.absoluteGaloisGroup F) W) ↦
          Module.finrank ℂ (σ₁.IntertwiningMap σ₂))
      (toRepresentation_eq_toFinite_comp hρ).symm (toRepresentation_eq_toFinite_comp hτ).symm

variable [FiniteDimensional F L]

/-- **The dimension of the space of intertwiners is the character pairing**: for a finite normal
subextension `L` containing the Artin fields of `ρ` and `τ`, the intertwiners from `ρ` to `τ` form
a space of dimension `⟨χ_ρ, χ_τ⟩`, the pairing of the characters of the descents to `Gal(L/F)`.
For an irreducible `ρ` this is the multiplicity of `ρ` in `τ`. -/
theorem finrank_intertwiningMap_eq_characterPairing {ρ : ArtinRep F V} {τ : ArtinRep F W}
    (hρ : ρ.artinField ≤ L) (hτ : τ.artinField ≤ L) :
    (Module.finrank ℂ (ρ.toRepresentation.IntertwiningMap τ.toRepresentation) : ℂ) =
      characterPairing (ofCharacter (ρ.toFinite L hρ)) (ofCharacter (τ.toFinite L hτ)) := by
  have : Invertible (Nat.card Gal(L/F) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [← finrank_intertwiningMap_toFinite hρ hτ, characterPairing_symm,
    characterPairing_ofCharacter_eq_finrank]

/-- **The dimension of the invariants is the pairing with the trivial character**: for a finite
normal subextension `L` containing the Artin field of `ρ`, the vectors fixed by the absolute
Galois group form a space of dimension `⟨1, χ_ρ⟩`, computed on `Gal(L/F)`. -/
theorem finrank_invariants_eq_characterPairing {ρ : ArtinRep F V} (h : ρ.artinField ≤ L) :
    (Module.finrank ℂ ρ.toRepresentation.invariants : ℂ) =
      characterPairing (ofCharacter (Representation.trivial ℂ Gal(L/F) ℂ))
        (ofCharacter (ρ.toFinite L h)) := by
  have : Invertible (Nat.card Gal(L/F) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  -- The invariants of `ρ` are those of its descent, restriction to `L` being surjective; as in
  -- `TauCeti.ArtinRep.isIrreducible_toFinite_iff`, the composite is matched with
  -- `ρ.toRepresentation` up to unfolding `Field.absoluteGaloisGroup F`.
  have hinv : ρ.toRepresentation.invariants = (ρ.toFinite L h).invariants :=
    (congrArg Representation.invariants (toRepresentation_eq_toFinite_comp h)).trans
      (Representation.invariants_comp_of_surjective _ _ (AlgEquiv.restrictNormalHom_surjective _))
  rw [characterPairing_ofCharacter_trivial_left, hinv,
    ← Representation.card_inv_mul_sum_char_eq_finrank]
  simp only [ofCharacter_apply]

/-- **The irreducibility criterion**: an Artin representation is irreducible exactly when the
character of its descent to a finite normal subextension containing its Artin field has
self-pairing `1`. -/
theorem isIrreducible_iff_characterPairing_eq_one {ρ : ArtinRep F V} (h : ρ.artinField ≤ L) :
    ρ.toRepresentation.IsIrreducible ↔
      characterPairing (ofCharacter (ρ.toFinite L h)) (ofCharacter (ρ.toFinite L h)) = 1 := by
  rw [← finrank_intertwiningMap_eq_characterPairing h h, Nat.cast_eq_one,
    Representation.isIrreducible_iff_finrank_intertwiningMap_self_eq_one]

end FiniteLevel

end ArtinRep

end TauCeti

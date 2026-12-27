/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Fintype.Fiber.Basic
public import TauCeti.NumberTheory.ArtinRepresentation.Semisimple

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RepresentationTheory.CharacterTable.Regrouping
import TauCeti.RepresentationTheory.Rep.DirectSum.Decomposition
import TauCeti.RepresentationTheory.Rep.DirectSum.Invariants

/-!
# Irreducible decompositions of Artin representations

Every Artin representation is equivalent to a finite direct sum of irreducible Artin
representations on coordinate spaces. The summands come from the character table of the
Galois group of the Artin field, using
`Representation.nonempty_equiv_directSum_irreducibleRepresentation`. We use
`Representation.directSum` for the underlying actions, so no choice of norm on a direct sum
enters the equivalence.

A character identity suffices to exhibit such a decomposition. In any decomposition into
irreducibles, the number of occurrences of a character is the dimension of the corresponding
intertwining space, by `TauCeti.finrank_linearMap_eq_natCard_of_linearEquiv_pi`. This relates
the multiplicities to the character pairing at any common finite level. Krull–Schmidt
uniqueness matches the summands of two such decompositions up to equivalence.

More generally, a sum of characters determines the Artin field as a compositum and
the dimension of each subgroup's fixed space as a sum of dimensions.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §§2.3–2.6.
-/

public section

namespace TauCeti.ArtinRep

open _root_.Module

variable {F : Type*} [Field F] {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- **Irreducible decomposition.** Every Artin representation is equivalent to a finite
direct sum of irreducible Artin representations. The index type and the coordinate spaces
of the summands can all be taken in the lowest universe, even for a large ground field. -/
theorem exists_irreducible_decomposition (ρ : ArtinRep F V) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ) (π : ∀ i, ArtinRep F (Fin (d i) → ℂ)),
      (∀ i, (π i).toRepresentation.IsIrreducible) ∧
      Nonempty (ρ.toRepresentation.Equiv
        (Representation.directSum fun i ↦ (π i).toRepresentation)) := by
  let L := ρ.artinField
  let σ := ρ.toFinite L le_rfl
  let : Invertible (Nat.card Gal(L/F) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let ι := Σ i, Fin (σ.intrinsicMultiplicity i)
  refine ⟨ι, inferInstance, fun p ↦ characterDegree ℂ p.1,
    fun p ↦ ofFinite L (irreducibleRepresentation ℂ p.1), fun p ↦ ?_, ?_⟩
  · rw [isIrreducible_ofFinite_iff]
    infer_instance
  · obtain ⟨e⟩ := σ.nonempty_equiv_directSum_irreducibleRepresentation
    have h := e.res (AlgEquiv.restrictNormalHom L : Field.absoluteGaloisGroup F →* Gal(L/F))
    rw [Representation.directSum_comp] at h
    rw [toRepresentation_eq_toFinite_comp (ρ := ρ) (L := L) le_rfl]
    simp only [toRepresentation_ofFinite]
    exact ⟨h⟩

variable {ι : Type*} [Fintype ι] {U : ι → Type*}
  [∀ i, NormedAddCommGroup (U i)] [∀ i, NormedSpace ℂ (U i)]
  [∀ i, FiniteDimensional ℂ (U i)]
  {ρ : ArtinRep F V} {π : ∀ i, ArtinRep F (U i)}

/-- A family of Artin representations gives a direct sum decomposition exactly when its
characters add up to the given character. The summands need not be irreducible. -/
theorem nonempty_equiv_directSum_iff_character_eq_sum :
    Nonempty (ρ.toRepresentation.Equiv
      (Representation.directSum fun i ↦ (π i).toRepresentation)) ↔
      ρ.character = ∑ i, (π i).character := by
  rw [← DFunLike.coe_fn_eq, FunLike.coe_sum]
  simp only [ContRepresentation.coe_character]
  exact Representation.nonempty_equiv_directSum_iff_character_eq_sum

/-- The Artin field of a representation is the compositum of the Artin fields of the
summands in any character decomposition. -/
theorem artinField_eq_iSup_of_character_eq_sum (h : ρ.character = ∑ i, (π i).character) :
    ρ.artinField = ⨆ i, (π i).artinField := by
  classical
  obtain ⟨e⟩ := nonempty_equiv_directSum_iff_character_eq_sum.mpr h
  apply le_antisymm
  · refine artinField_le_iff.mpr fun (g : Field.absoluteGaloisGroup F) hg ↦
      (mem_ker_iff_character_eq ρ).mpr ?_
    have hπ (i : ι) : g ∈ (π i).ker := artinField_le_iff.mp
      (le_iSup (fun j ↦ (π j).artinField) i) hg
    rw [h, FunLike.coe_sum, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ (mem_ker_iff_character_eq _).mp (hπ i)
  · refine iSup_le fun i ↦ artinField_le_iff.mpr ?_
    rw [fixingSubgroup_artinField, ← ker_toRepresentation, ← ker_toRepresentation, e.ker_eq]
    exact (Representation.IntertwiningMap.lof _ i).ker_le_ker_of_injective
      (Representation.IntertwiningMap.lof_injective _ i)

/-- The dimension fixed by an arbitrary subgroup of the absolute Galois group is additive
in character decompositions, including for subgroups of infinite index. -/
theorem finrank_invariants_eq_sum_of_character_eq_sum
    (h : ρ.character = ∑ i, (π i).character) (H : Subgroup (Field.absoluteGaloisGroup F)) :
    finrank ℂ (Representation.invariants (ρ.toRepresentation.comp H.subtype)) =
      ∑ i, finrank ℂ (Representation.invariants ((π i).toRepresentation.comp H.subtype)) := by
  obtain ⟨e⟩ := nonempty_equiv_directSum_iff_character_eq_sum.mpr h
  rw [(e.res H.subtype).invariantsLinearEquiv.finrank_eq, Representation.directSum_comp]
  rw [Representation.finrank_invariants_directSum]

/-- **Multiplicity in an irreducible decomposition.** For an irreducible Artin representation
`τ`, the dimension of the space of intertwiners from `τ` is the number of summands with
character `χ_τ`. This count includes repetitions. -/
theorem finrank_intertwiningMap_eq_occCount_of_character_eq_sum
    (h : ρ.character = ∑ i, (π i).character) (hirr : ∀ i, (π i).toRepresentation.IsIrreducible)
    (τ : ArtinRep F W) [τ.toRepresentation.IsIrreducible] :
    finrank ℂ (τ.toRepresentation.IntertwiningMap ρ.toRepresentation) =
      Function.occCount (fun i ↦ (π i).character) τ.character := by
  obtain ⟨e⟩ := nonempty_equiv_directSum_iff_character_eq_sum.mpr h
  rw [e.finrank_intertwiningMap_eq_natCard τ.toRepresentation, Function.occCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
  rw [nonempty_equiv_iff_character_eq, eq_comm]

/-- **The character pairing counts summands** at any common finite level of the ambient
representation and the irreducible being counted. The summands themselves need no chosen
finite presentations. -/
theorem characterPairing_eq_occCount_of_character_eq_sum
    (h : ρ.character = ∑ i, (π i).character) (hirr : ∀ i, (π i).toRepresentation.IsIrreducible)
    {τ : ArtinRep F W} [τ.toRepresentation.IsIrreducible]
    {L : IntermediateField F (AlgebraicClosure F)} [Normal F L] [FiniteDimensional F L]
    (hτ : τ.artinField ≤ L) (hρ : ρ.artinField ≤ L) :
    ClassFunction.characterPairing (ClassFunction.ofCharacter (τ.toFinite L hτ))
      (ClassFunction.ofCharacter (ρ.toFinite L hρ)) =
      (Function.occCount (fun i ↦ (π i).character) τ.character : ℂ) := by
  rw [← finrank_intertwiningMap_eq_characterPairing,
    finrank_intertwiningMap_eq_occCount_of_character_eq_sum h hirr]

/-- **Uniqueness up to permutation and equivalence.** Any two irreducible decompositions of
an Artin character admit a bijection matching equivalent summands, including repeated ones. -/
theorem exists_equiv_nonempty_equiv_of_sum_character_eq
    {κ : Type*} [Fintype κ] {T : κ → Type*}
    [∀ j, NormedAddCommGroup (T j)] [∀ j, NormedSpace ℂ (T j)]
    [∀ j, FiniteDimensional ℂ (T j)] {σ : ∀ j, ArtinRep F (T j)}
    (h : ∑ i, (π i).character = ∑ j, (σ j).character)
    (hπirr : ∀ i, (π i).toRepresentation.IsIrreducible)
    (hσirr : ∀ j, (σ j).toRepresentation.IsIrreducible) :
    ∃ e : ι ≃ κ, ∀ i, Nonempty ((π i).toRepresentation.Equiv (σ (e i)).toRepresentation) := by
  rw [← DFunLike.coe_fn_eq, FunLike.coe_sum, FunLike.coe_sum] at h
  simp only [ContRepresentation.coe_character] at h
  obtain ⟨e⟩ : Nonempty ((Representation.directSum fun i ↦ (π i).toRepresentation).Equiv
      (Representation.directSum fun j ↦ (σ j).toRepresentation)) := by
    apply Representation.nonempty_equiv_directSum_iff_character_eq_sum.mpr
    rw [← h]
    funext g
    rw [Representation.char_directSum, Finset.sum_apply]
  exact e.exists_equiv_nonempty_equiv_of_directSum

end TauCeti.ArtinRep

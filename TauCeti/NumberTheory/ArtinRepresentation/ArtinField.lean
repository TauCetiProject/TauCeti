/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.OpenSubgroup
public import TauCeti.NumberTheory.ArtinRepresentation.Basic

import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.LinearAlgebra.End.FiniteOrder

/-!
# The Artin field of an Artin representation

The kernel of an Artin representation `ρ` of a field `F` is an open normal subgroup of the absolute
Galois group `G_F = Gal(AlgebraicClosure F / F)` (`TauCeti.ArtinRep.isOpen_ker`), so it cuts out a
finite Galois extension of `F`: the *Artin field* `TauCeti.ArtinRep.artinField ρ`, the smallest
subextension of `AlgebraicClosure F / F` through whose Galois group `ρ` factors. It is defined as
the separable part of the fixed field of `ρ.ker` in the algebraic closure,

```
artinField ρ = fixedField ρ.ker ⊓ separableClosure F (AlgebraicClosure F).
```

Intersecting with the separable closure is essential over an imperfect field: the full fixed field
of an open subgroup of `G_F` contains the purely inseparable closure of `F` in the algebraic
closure and is then of infinite degree, while its separable part is the field of the Galois
correspondence (`TauCeti.intermediateFieldEquivClosedSubgroup`).

The Artin field is finite and Galois over `F`, its fixing subgroup is exactly the kernel of `ρ`,
and its degree is the order of the image of `ρ`; so `ρ` induces a faithful representation of
`Gal(artinField ρ / F)` (`TauCeti.ArtinRep.toFinite` in
`TauCeti.NumberTheory.ArtinRepresentation.FiniteLevel`). Since the kernel of a complex
representation of finite image is read off its character
(`TauCeti.ArtinRep.mem_ker_iff_character_eq`), so is the Artin field
(`TauCeti.ArtinRep.mem_artinField_iff_character`): this is how the Artin field is computed from a
character table.

## Main definitions

* `TauCeti.ArtinRep.artinField`: the Artin field of an Artin representation.

## Main results

* `TauCeti.ArtinRep.fixingSubgroup_artinField`: the fixing subgroup of the Artin field is the
  kernel.
* `TauCeti.ArtinRep.instFiniteDimensionalArtinField`, `TauCeti.ArtinRep.instIsGaloisArtinField`:
  the Artin field is finite and Galois over `F`.
* `TauCeti.ArtinRep.finrank_artinField`: its degree is the order of the image of `ρ`.
* `TauCeti.ArtinRep.artinField_le_iff`: an intermediate field contains the Artin field exactly
  when its fixing subgroup lies in the kernel of `ρ`.
* `TauCeti.ArtinRep.mem_ker_iff_character_eq`, `TauCeti.ArtinRep.mem_artinField_iff_character`:
  the kernel, hence the Artin field, is determined by the character.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §10.
* I. M. Isaacs, *Character Theory of Finite Groups*, Chapter 2 (the kernel of a representation
  is read off its character).
-/

public section

noncomputable section

namespace TauCeti

namespace ArtinRep

variable {F : Type*} [Field F] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V]

/-- The **Artin field** of an Artin representation `ρ` of `F`: the separable part of the field cut
out by the kernel of `ρ` in the algebraic closure of `F`. It is the finite Galois extension of `F`
whose fixing subgroup is `ρ.ker` (`TauCeti.ArtinRep.fixingSubgroup_artinField`), so that `ρ`
factors through a faithful representation of its Galois group. -/
def artinField (ρ : ArtinRep F V) : IntermediateField F (AlgebraicClosure F) :=
  IntermediateField.fixedField ρ.ker ⊓ separableClosure F (AlgebraicClosure F)

/-- An element of the algebraic closure lies in the Artin field of `ρ` exactly when it is fixed by
the kernel of `ρ` and separable over `F`. -/
theorem mem_artinField_iff {ρ : ArtinRep F V} {x : AlgebraicClosure F} :
    x ∈ ρ.artinField ↔
      (∀ g : Gal(AlgebraicClosure F/F), g ∈ ρ.ker → g x = x) ∧ IsSeparable F x := by
  rw [artinField, IntermediateField.mem_inf, mem_separableClosure_iff]
  exact and_congr_left' ⟨fun h g hg ↦ h ⟨g, hg⟩, fun h g ↦ h g g.property⟩

/-- The Artin field is separable over `F`. -/
theorem artinField_le_separableClosure (ρ : ArtinRep F V) :
    ρ.artinField ≤ separableClosure F (AlgebraicClosure F) :=
  inf_le_right

/-- **The fixing subgroup of the Artin field is the kernel** of the Artin representation: the
kernel is closed, and a closed subgroup is the fixing subgroup of the separable part of its fixed
field. -/
@[simp]
theorem fixingSubgroup_artinField (ρ : ArtinRep F V) : ρ.artinField.fixingSubgroup = ρ.ker := by
  rw [artinField, IntermediateField.fixingSubgroup_inf_separableClosure,
    fixingSubgroup_fixedField ρ.isClosed_ker]

/-- The Artin field is finite over `F`, being cut out by the open subgroup `ρ.ker`. -/
instance instFiniteDimensionalArtinField (ρ : ArtinRep F V) : FiniteDimensional F ρ.artinField :=
  IntermediateField.finiteDimensional_fixedField_inf_separableClosure_of_isOpen ρ.isOpen_ker

/-- The Artin field is Galois over `F`: it is separable, and it is normal as the intersection of
the separable closure with the field fixed by the normal subgroup `ρ.ker`. -/
instance instIsGaloisArtinField (ρ : ArtinRep F V) : IsGalois F ρ.artinField where
  to_isSeparable := (le_separableClosure_iff F _ _).mp ρ.artinField_le_separableClosure
  to_normal := by
    have : Normal F
        (IntermediateField.fixedField ρ.ker : IntermediateField F (AlgebraicClosure F)) :=
      IntermediateField.normal_fixedField (K := F) (M := AlgebraicClosure F) ρ.ker
        (hH := ρ.normal_ker)
    exact IntermediateField.normal_inf (F := F) (K := AlgebraicClosure F) _ _

/-- **The degree of the Artin field is the order of the image** of the Artin representation, as
`Gal(artinField ρ / F) ≅ G_F ⧸ ρ.ker ≅ ρ.range`. -/
theorem finrank_artinField (ρ : ArtinRep F V) :
    Module.finrank F ρ.artinField = Nat.card ρ.range := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index_of_le_separableClosure _
    ρ.artinField_le_separableClosure, fixingSubgroup_artinField, natCard_range]
  -- The two sides are the index of `ρ.ker` computed in `Gal(AlgebraicClosure F/F)` and in
  -- `Field.absoluteGaloisGroup F`, whose group structure is the one of the former.
  rfl

/-- **An intermediate field contains the Artin field exactly when the subgroup fixing it acts
trivially**, that is, when `ρ` factors through the Galois group of that field. -/
theorem artinField_le_iff {ρ : ArtinRep F V} {L : IntermediateField F (AlgebraicClosure F)} :
    ρ.artinField ≤ L ↔ L.fixingSubgroup ≤ ρ.ker := by
  rw [← IntermediateField.fixingSubgroup_le_iff_of_le_separableClosure
    ρ.artinField_le_separableClosure, fixingSubgroup_artinField]

/-- The Artin field of the trivial representation is `F`. -/
@[simp]
theorem artinField_trivial : (trivial F V).artinField = ⊥ :=
  le_bot_iff.mp <| artinField_le_iff.mpr <| by
    rw [ker_trivial]
    exact le_top

/-! ### The kernel and the Artin field from the character -/

/-- **The kernel of an Artin representation is read off its character**: `g` acts trivially
exactly when the character takes at `g` its value at the identity, the dimension. The operator
`ρ g` has finite order, a power of it being `ρ` of an element of the finite-index kernel. -/
theorem mem_ker_iff_character_eq (ρ : ArtinRep F V) {g : Field.absoluteGaloisGroup F} :
    g ∈ ρ.ker ↔ ρ.character g = ρ.character 1 := by
  have hpow : (ρ g : V →ₗ[ℂ] V) ^ ρ.ker.index = 1 := by
    rw [← ContinuousLinearMap.toLinearMap_pow, ← map_pow,
      mem_ker.mp (Subgroup.pow_index_mem ρ.ker g), ContinuousLinearMap.toLinearMap_one]
  rw [mem_ker, ContRepresentation.character_one, character_apply,
    Module.End.trace_eq_finrank_iff Subgroup.index_ne_zero_of_finite hpow,
    ← ContinuousLinearMap.toLinearMap_one, ContinuousLinearMap.coe_inj]

/-- **The Artin field is read off the character**: it is the separable part of the field fixed by
the elements at which the character takes its value at the identity. -/
theorem mem_artinField_iff_character {ρ : ArtinRep F V} {x : AlgebraicClosure F} :
    x ∈ ρ.artinField ↔
      (∀ g : Gal(AlgebraicClosure F/F), ρ.character g = ρ.character 1 → g x = x) ∧
        IsSeparable F x := by
  rw [mem_artinField_iff]
  exact and_congr_left' <| forall_congr' fun g ↦
    imp_congr_left (ρ.mem_ker_iff_character_eq (g := g))

end ArtinRep

end TauCeti

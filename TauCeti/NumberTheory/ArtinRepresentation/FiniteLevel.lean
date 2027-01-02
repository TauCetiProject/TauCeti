/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Quotient
public import TauCeti.NumberTheory.ArtinRepresentation.ArtinField

import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.RepresentationTheory.Continuous.Hom
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact

/-!
# Artin representations at a finite level

Every Artin representation of a field `F` is the inflation of a representation of the Galois group
of a finite Galois extension of `F`. This file sets up the dictionary between the two, through
which statements about an Artin representation are reduced to the representation theory of a
finite group.

For a finite normal subextension `L` of `AlgebraicClosure F / F` and a representation `W` of
`Gal(L/F)` on `V`, the *inflation* `TauCeti.ArtinRep.ofFinite L W` lets `g ∈ G_F` act through its
restriction `g|_L`; it is continuous because its kernel contains the open subgroup fixing `L`.

Conversely, when `L` contains the Artin field of `ρ`, the subgroup fixing `L` lies in the kernel of
`ρ` (`TauCeti.ArtinRep.artinField_le_iff`), so `ρ` descends along
`G_F ⧸ Gal(AlgebraicClosure F / L) ≅ Gal(L/F)` to a representation
`TauCeti.ArtinRep.toFinite ρ L h` of `Gal(L/F)`. The two constructions are inverse to each other
(`TauCeti.ArtinRep.ofFinite_toFinite`, `TauCeti.ArtinRep.toFinite_ofFinite`), and
`ρ` is an inflation from `L` exactly when `L` contains its Artin field
(`TauCeti.ArtinRep.exists_ofFinite_eq_iff`), the representation of `Gal(L/F)` being then unique
(`TauCeti.ArtinRep.ofFinite_injective`). At the Artin field itself the descended representation
is faithful (`TauCeti.ArtinRep.ker_toFinite_artinField`).

## Main definitions

* `TauCeti.ArtinRep.ofFinite L W`: the inflation of a representation `W` of `Gal(L/F)`.
* `TauCeti.ArtinRep.toFinite ρ L h`: the representation of `Gal(L/F)` through which `ρ` factors,
  for `L` containing the Artin field of `ρ`.

## Main results

* `TauCeti.ArtinRep.character_ofFinite_apply`: the character of an inflation is the inflated
  character.
* `TauCeti.ArtinRep.artinField_ofFinite_le`: the Artin field of an inflation from `L` lies in `L`.
* `TauCeti.ArtinRep.ofFinite_toFinite`, `TauCeti.ArtinRep.toFinite_ofFinite`: inflation and
  descent are inverse to each other.
* `TauCeti.ArtinRep.exists_ofFinite_eq_iff`: `ρ` is inflated from `L` iff `L` contains its Artin
  field.
* `TauCeti.ArtinRep.ker_toFinite_artinField`: the representation of the Galois group of the Artin
  field through which `ρ` factors is faithful.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §10.
-/

public section

noncomputable section

namespace TauCeti

namespace ArtinRep

variable {F : Type*} [Field F] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V]

/-! ### Inflation from a finite level -/

section ofFinite

variable (L : IntermediateField F (AlgebraicClosure F)) [Normal F L] [FiniteDimensional F L]

/-- The **inflation** of a representation `W` of the Galois group of a finite normal subextension
`L` of `AlgebraicClosure F / F`: the Artin representation of `F` in which `g` acts as `W (g|_L)`.
It is continuous because its kernel contains the open subgroup fixing `L`. -/
def ofFinite (W : Representation ℂ Gal(L/F) V) : ArtinRep F V where
  toContRepresentation := .ofMonoidHom <|
    ((Module.End.toContinuousLinearMap V).toMonoidHom.comp W).comp
      (AlgEquiv.restrictNormalHom L)
  continuous_toFun := (ContRepresentation.continuous_iff_isOpen_ker _).mpr <|
    -- The kernel contains the kernel of restriction to `L`, the open subgroup fixing `L`.
    Subgroup.isOpen_mono ((IntermediateField.restrictNormalHom_ker L).symm.trans_le
      ((MonoidHom.ker_le_comap _ _).trans_eq (MonoidHom.comap_ker _ _))) L.fixingSubgroup_isOpen

variable {L}

/-- An element of the absolute Galois group acts in the inflation through its restriction. -/
@[simp]
theorem ofFinite_apply (W : Representation ℂ Gal(L/F) V) (g : Field.absoluteGaloisGroup F)
    (v : V) : ofFinite L W g v = W (AlgEquiv.restrictNormalHom L g) v :=
  -- Both sides unfold to the application of `W (AlgEquiv.restrictNormalHom L g)` to `v`;
  -- `Module.End.toContinuousLinearMap` has no evaluation lemma in Mathlib.
  (rfl)

/-- The underlying linear representation of an inflation is the composite of the finite-level
representation with restriction. -/
@[simp]
theorem toRepresentation_ofFinite (W : Representation ℂ Gal(L/F) V) :
    (ofFinite L W).toRepresentation = W.comp (AlgEquiv.restrictNormalHom L) :=
  MonoidHom.ext fun g ↦ LinearMap.ext fun v ↦ (toRepresentation_apply _ g v).trans
    (ofFinite_apply W g v)

/-- The kernel of an inflation is the preimage of the kernel of the finite-level
representation. -/
theorem ker_ofFinite (W : Representation ℂ Gal(L/F) V) :
    (ofFinite L W).ker = W.ker.comap (AlgEquiv.restrictNormalHom L) := by
  rw [← ker_toRepresentation, toRepresentation_ofFinite, MonoidHom.comap_ker]
  -- The two kernels are those of the same homomorphism, read in `Field.absoluteGaloisGroup F`
  -- and in `Gal(AlgebraicClosure F/F)`, whose group structure is the one of the former.
  rfl

/-- The subgroup fixing `L` acts trivially in an inflation from `L`. -/
theorem fixingSubgroup_le_ker_ofFinite (W : Representation ℂ Gal(L/F) V) :
    L.fixingSubgroup ≤ (ofFinite L W).ker := by
  rw [ker_ofFinite, ← IntermediateField.restrictNormalHom_ker]
  exact MonoidHom.ker_le_comap _ _

/-- **The Artin field of an inflation from `L` lies in `L`.** -/
theorem artinField_ofFinite_le (W : Representation ℂ Gal(L/F) V) :
    (ofFinite L W).artinField ≤ L :=
  artinField_le_iff.mpr (fixingSubgroup_le_ker_ofFinite W)

/-- **The character of an inflation is the inflated character.** -/
theorem character_ofFinite_apply (W : Representation ℂ Gal(L/F) V)
    (g : Field.absoluteGaloisGroup F) :
    (ofFinite L W).character g = W.character (AlgEquiv.restrictNormalHom L g) := by
  rw [character_apply, Representation.character]
  exact congrArg _ (LinearMap.ext (ofFinite_apply W g))

/-- **Inflation is injective**: a representation of `Gal(L/F)` is recovered from its inflation,
since every automorphism of `L` is the restriction of an element of the absolute Galois group. -/
theorem ofFinite_injective : Function.Injective (ofFinite (V := V) L) := by
  intro W W' h
  ext x v
  obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := L) (AlgebraicClosure F) x
  exact (ofFinite_apply W g v).symm.trans
    ((congrArg (fun σ : ArtinRep F V ↦ σ g v) h).trans (ofFinite_apply W' g v))

/-- Two representations of `Gal(L/F)` with the same inflation are equal. -/
@[simp]
theorem ofFinite_inj {W W' : Representation ℂ Gal(L/F) V} :
    ofFinite L W = ofFinite L W' ↔ W = W' :=
  ofFinite_injective.eq_iff

/-- The inflation of the trivial representation is trivial. -/
@[simp]
theorem ofFinite_trivial : ofFinite L (Representation.trivial ℂ Gal(L/F) V) = trivial F V :=
  ext fun g ↦ ContinuousLinearMap.ext fun v ↦ by
    rw [ofFinite_apply, Representation.trivial_apply, trivial_apply, one_apply_eq_self]

end ofFinite

/-! ### Descent to a finite level -/

section toFinite

variable (ρ : ArtinRep F V) (L : IntermediateField F (AlgebraicClosure F)) [Normal F L]

/-- The representation of the Galois group of a normal subextension `L` of
`AlgebraicClosure F / F` containing the Artin field of `ρ` through which `ρ` factors: the subgroup
fixing `L` acts trivially, so `ρ` descends to `G_F ⧸ Gal(AlgebraicClosure F / L) ≅ Gal(L/F)`.
For `L` the Artin field it is faithful (`TauCeti.ArtinRep.ker_toFinite_artinField`). -/
def toFinite (h : ρ.artinField ≤ L) : Representation ℂ Gal(L/F) V :=
  (QuotientGroup.lift L.fixingSubgroup ρ.toRepresentation
      (ρ.ker_toRepresentation ▸ artinField_le_iff.mp h)).comp
    (absoluteGaloisGroupQuotientEquiv F L).symm.toMonoidHom

variable {ρ L}

/-- **`ρ` factors through `toFinite`**: the restriction of `g` to `L` acts through `toFinite` as
`g` acts through `ρ`. With `AlgEquiv.restrictNormalHom_surjective` this computes `toFinite` on
every element. -/
@[simp]
theorem toFinite_restrictNormalHom (h : ρ.artinField ≤ L) (g : Field.absoluteGaloisGroup F) :
    ρ.toFinite L h (AlgEquiv.restrictNormalHom L g) = ρ.toRepresentation g := by
  rw [toFinite, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ContinuousMulEquiv.toMulEquiv_eq_coe]
  exact (congrArg _ (absoluteGaloisGroupQuotientEquiv_symm_restrictNormalHom g)).trans
    (QuotientGroup.lift_mk _ _ _)

/-- **`ρ` is the inflation of `toFinite`** as a linear representation: the underlying
representation of `ρ` is `toFinite` composed with restriction to `L`. -/
theorem toRepresentation_eq_toFinite_comp (h : ρ.artinField ≤ L) :
    ρ.toRepresentation = (ρ.toFinite L h).comp (AlgEquiv.restrictNormalHom L) :=
  MonoidHom.ext fun g ↦ (toFinite_restrictNormalHom h g).symm

/-- The character of `toFinite` at the restriction of `g` is the character of `ρ` at `g`. -/
@[simp]
theorem character_toFinite_restrictNormalHom (h : ρ.artinField ≤ L)
    (g : Field.absoluteGaloisGroup F) :
    (ρ.toFinite L h).character (AlgEquiv.restrictNormalHom L g) = ρ.character g := by
  rw [Representation.character, toFinite_restrictNormalHom, character_apply]
  exact congrArg _ (LinearMap.ext (toRepresentation_apply ρ g))

/-- **Every Artin representation is the inflation of its descent** to any finite normal
subextension containing its Artin field. -/
@[simp]
theorem ofFinite_toFinite [FiniteDimensional F L] (h : ρ.artinField ≤ L) :
    ofFinite L (ρ.toFinite L h) = ρ :=
  ext fun g ↦ ContinuousLinearMap.ext fun v ↦ by
    rw [ofFinite_apply, toFinite_restrictNormalHom, toRepresentation_apply]

/-- **The descent of an inflation is the original representation.** -/
@[simp]
theorem toFinite_ofFinite [FiniteDimensional F L] (W : Representation ℂ Gal(L/F) V) :
    (ofFinite L W).toFinite L (artinField_ofFinite_le W) = W :=
  ofFinite_injective (ofFinite_toFinite _)

/-- **An Artin representation is inflated from a finite normal subextension `L` exactly when `L`
contains its Artin field.** The representation of `Gal(L/F)` is then unique, by
`TauCeti.ArtinRep.ofFinite_injective`, and is `TauCeti.ArtinRep.toFinite`. -/
theorem exists_ofFinite_eq_iff [FiniteDimensional F L] :
    (∃ W : Representation ℂ Gal(L/F) V, ofFinite L W = ρ) ↔ ρ.artinField ≤ L := by
  refine ⟨?_, fun h ↦ ⟨ρ.toFinite L h, ofFinite_toFinite h⟩⟩
  rintro ⟨W, rfl⟩
  exact artinField_ofFinite_le W

/-- **The descent of `ρ` to its Artin field is faithful.** An automorphism of the Artin field is
the restriction of some `g`, which acts trivially exactly when it lies in `ρ.ker`, the subgroup
fixing the Artin field, that is, exactly when its restriction is the identity. -/
theorem ker_toFinite_artinField (ρ : ArtinRep F V) :
    (ρ.toFinite ρ.artinField le_rfl).ker = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx ↦ ?_
  obtain ⟨g, rfl⟩ :=
    AlgEquiv.restrictNormalHom_surjective (K₁ := ρ.artinField) (AlgebraicClosure F) x
  have hg : g ∈ ρ.ker := ρ.ker_toRepresentation.le <|
    MonoidHom.mem_ker.mpr ((toFinite_restrictNormalHom (ρ := ρ) le_rfl g).symm.trans hx)
  exact MonoidHom.mem_ker.mp <| (IntermediateField.restrictNormalHom_ker _).ge <|
    (fixingSubgroup_artinField ρ).ge hg

end toFinite

end ArtinRep

end TauCeti

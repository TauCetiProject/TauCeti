/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Continuous
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite

/-!
# Continuous Galois modules attached to a group of multiplicative type

The character and cocharacter groups of a group of multiplicative type carry mutually
contragredient actions of the absolute Galois group. The character action is already known to be
continuous for the Krull topology and the discrete topology on the group. This file proves the
corresponding statement for cocharacters.

The key point is finite generation. Choose a finite generating family of the character group. The
intersection of the open stabilizers of its generators fixes every character, hence fixes every
functional on the character group under the contragredient action. This open subgroup therefore
lies in the stabilizer of any prescribed cocharacter.

## Main declarations

* `TauCeti.MultiplicativeTypeCommHopfAlgCat.instDistribMulActionCocharacterLattice`: the
  contragredient absolute-Galois action on cocharacters.
* `TauCeti.MultiplicativeTypeCommHopfAlgCat.smul_cocharacter_eq_of_forall_smul_eq`: a Galois
  element fixing every character fixes every cocharacter.
* `TauCeti.MultiplicativeTypeCommHopfAlgCat.stabilizer_cocharacterLattice_isOpen`: every
  cocharacter has open stabilizer.
* `TauCeti.MultiplicativeTypeCommHopfAlgCat.instContinuousSMulCocharacterLattice`: the
  cocharacter group is a continuous discrete Galois module.

## References

See J. S. Milne, *Algebraic Groups* (2017), Definitions 12.14 and 12.17.

For a torus these groups are finite free lattices with a perfect pairing.
-/

public section

namespace TauCeti

universe u

namespace MultiplicativeTypeCommHopfAlgCat

variable {k : Type u} [Field k]

/-- The absolute Galois group acts on the cocharacter group through the contragredient
representation. -/
noncomputable instance instDistribMulActionCocharacterLattice
    (T : MultiplicativeTypeCommHopfAlgCat k) :
    DistribMulAction (Field.absoluteGaloisGroup k)
      (cocharacterLattice T) where
  smul σ f := cocharacterGaloisRepresentation T σ f
  one_smul f := by
    exact LinearMap.congr_fun
      (map_one (cocharacterGaloisRepresentation T)) f
  mul_smul σ τ f := by
    exact LinearMap.congr_fun
      (map_mul (cocharacterGaloisRepresentation T) σ τ) f
  smul_zero σ := LinearMap.map_zero _
  smul_add σ f g := LinearMap.map_add _ f g

/-- Scalar multiplication on the cocharacter lattice is the existing contragredient Galois
representation. -/
@[simp]
theorem cocharacterLattice_smul_def (T : MultiplicativeTypeCommHopfAlgCat k)
    (σ : Field.absoluteGaloisGroup k) (f : cocharacterLattice T) :
    σ • f = cocharacterGaloisRepresentation T σ f :=
  rfl

/-- An absolute Galois element fixing every geometric character of a group of multiplicative type
fixes every cocharacter, since the Galois action on cocharacters is contragredient. -/
theorem smul_cocharacter_eq_of_forall_smul_eq (T : MultiplicativeTypeCommHopfAlgCat k)
    {σ : Field.absoluteGaloisGroup k}
    (hσ : ∀ χ : CommHopfAlgCat.geometricCharacterGroup T.obj.obj, σ • χ = χ)
    (f : cocharacterLattice T) : σ • f = f := by
  apply cocharacterLattice_ext
  intro x
  have hx : σ⁻¹ • x = x := by
    apply Additive.toMul.injective
    rw [CommHopfAlgCat.toMul_smul, inv_smul_eq_iff, hσ]
  rw [cocharacterLattice_smul_def, cocharacterGaloisRepresentation_apply_apply, hx]

/-- The cocharacter lattice carries the discrete topology. -/
noncomputable instance instTopologicalSpaceCocharacterLattice
    (T : MultiplicativeTypeCommHopfAlgCat k) :
    TopologicalSpace (cocharacterLattice T) := ⊥

/-- The topology on the cocharacter lattice is discrete. -/
instance instDiscreteTopologyCocharacterLattice (T : MultiplicativeTypeCommHopfAlgCat k) :
    DiscreteTopology (cocharacterLattice T) := ⟨rfl⟩

/-- The stabilizer of every cocharacter of a group of multiplicative type is open in the absolute
Galois group. -/
theorem stabilizer_cocharacterLattice_isOpen (T : MultiplicativeTypeCommHopfAlgCat k)
    (f : cocharacterLattice T) :
    IsOpen (MulAction.stabilizer (Field.absoluteGaloisGroup k) f :
      Set (Field.absoluteGaloisGroup k)) := by
  convert CommHopfAlgCat.isOpen_stabilizer_characterDualRepresentation T.obj.obj
    (cocharacterLatticeLinearEquivDual T f) using 1
  ext σ
  rw [SetLike.mem_coe, SetLike.mem_coe, MulAction.mem_stabilizer_iff,
    Representation.mem_stabilizer, cocharacterLattice_smul_def,
    ← cocharacterLatticeLinearEquivDual_cocharacterGaloisRepresentation,
    (cocharacterLatticeLinearEquivDual T).injective.eq_iff]

/-- The contragredient absolute-Galois action on the cocharacter lattice is continuous for the
Krull topology and the discrete topology on the lattice. -/
noncomputable instance instContinuousSMulCocharacterLattice
    (T : MultiplicativeTypeCommHopfAlgCat k) :
    ContinuousSMul (Field.absoluteGaloisGroup k)
      (cocharacterLattice T) :=
  continuousSMul_iff_stabilizer_isOpen.mpr (stabilizer_cocharacterLattice_isOpen T)

end MultiplicativeTypeCommHopfAlgCat

end TauCeti

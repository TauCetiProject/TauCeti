/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Basic
public import TauCeti.LinearAlgebra.PerfectPairing.Basis
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.RepresentationTheory.IsPermutation

/-!
# Dual bases of the character and cocharacter lattices of a torus

A basis of the character lattice of a torus has a dual basis of the cocharacter lattice for
the evaluation pairing. If the absolute Galois group permutes the first basis, that is if the torus
is induced and the basis is chosen accordingly, then it permutes the dual basis in the same way.

## Main definitions

* `TauCeti.TorusCommHopfAlgCat.cocharacterBasis`: the basis of cocharacters dual to a basis of
  characters.

## Main results

* `TauCeti.TorusCommHopfAlgCat.cocharacterGaloisRepresentation_cocharacterBasis`: the Galois action
  on the dual of a permuted basis.

## References

* J. S. Milne, *Algebraic Groups* (2017), Definitions 12.14 and 12.17.
-/

public section

noncomputable section

namespace TauCeti.TorusCommHopfAlgCat

open MultiplicativeTypeCommHopfAlgCat

universe u

variable {k : Type u} [Field k] {T : TorusCommHopfAlgCat k} {S : Type*}
  (b : Module.Basis S ℤ (CommHopfAlgCat.additiveCharacterGroup T.obj.obj))

/-- **The dual basis of cocharacters**: the basis of the cocharacter lattice of a torus dual to a
basis of the character lattice. -/
def cocharacterBasis :
    Module.Basis S ℤ (cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat T)) :=
  letI := Classical.decEq S
  haveI := Module.Finite.finite_basis b
  (characterCocharacterPairing (toMultiplicativeTypeCommHopfAlgCat T)).flip.leftDualBasis b

/-- The defining property of the dual basis. It is stated for the evaluation of cocharacters, the
`simp` normal form of `characterCocharacterPairing`. -/
@[simp]
theorem cocharacterLatticeLinearEquivDual_cocharacterBasis [DecidableEq S] (s t : S) :
    cocharacterLatticeLinearEquivDual (toMultiplicativeTypeCommHopfAlgCat T)
      (cocharacterBasis b s) (b t) = if t = s then 1 else 0 := by
  obtain rfl : ‹DecidableEq S› = Classical.decEq S := Subsingleton.elim _ _
  let _ := Classical.decEq S
  have := Module.Finite.finite_basis b
  rw [← characterCocharacterPairing_apply, ← LinearMap.flip_apply, cocharacterBasis,
    LinearMap.apply_leftDualBasis]

/-- The coordinates of a cocharacter in the dual basis are its values on the basis of
characters. -/
@[simp]
theorem cocharacterBasis_repr_apply
    (y : cocharacterLattice (toMultiplicativeTypeCommHopfAlgCat T)) (s : S) :
    (cocharacterBasis b).repr y s =
      cocharacterLatticeLinearEquivDual (toMultiplicativeTypeCommHopfAlgCat T) y (b s) := by
  let _ := Classical.decEq S
  have := Module.Finite.finite_basis b
  rw [cocharacterBasis, LinearMap.leftDualBasis_repr_apply, LinearMap.flip_apply,
    characterCocharacterPairing_apply]

/-- **The Galois action on the dual of a permuted basis.** If the absolute Galois group permutes the
basis `b` of characters, it permutes the dual basis in the same way. -/
theorem cocharacterGaloisRepresentation_cocharacterBasis
    [MulAction (Field.absoluteGaloisGroup k) S]
    (hb : ∀ (σ : Field.absoluteGaloisGroup k) s, σ • b s = b (σ • s))
    (σ : Field.absoluteGaloisGroup k) (s : S) :
    cocharacterGaloisRepresentation (toMultiplicativeTypeCommHopfAlgCat T) σ
      (cocharacterBasis b s) = cocharacterBasis b (σ • s) :=
  letI := Classical.decEq S
  haveI := Module.Finite.finite_basis b
  Representation.apply_leftDualBasis_flip _
    (characterCocharacterPairing_representation (toMultiplicativeTypeCommHopfAlgCat T)) b
    (fun σ s ↦ (CommHopfAlgCat.ofMulDistribMulAction_geometricCharacterGroup_apply_apply
      T.obj.obj σ (b s)).trans (hb σ s)) σ s

end TauCeti.TorusCommHopfAlgCat

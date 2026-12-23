/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.GaloisModule
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected

/-!
# Cocharacter lattices of tori

The geometric cocharacter lattice, its dual comparison, Galois action, and evaluation pairing are
defined for every group of multiplicative type in
`TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Cocharacter`. This file specializes that API to
tori and uses the finite freeness of their character lattices to prove perfectness, finite
freeness, and rank equality for their cocharacter lattices.

## Main declarations

* `TauCeti.TorusCommHopfAlgCat.toMultiplicativeTypeCommHopfAlgCat`: a torus regarded as a group of
  multiplicative type.
* `TauCeti.TorusCommHopfAlgCat.additiveCharacterGroup_module_free`: the character lattice is free
  over `ℤ`.
* `TauCeti.TorusCommHopfAlgCat.instCharacterCocharacterPairingIsPerfPair`: the character--
  cocharacter pairing of a torus is perfect.
* `TauCeti.TorusCommHopfAlgCat.cocharacterGaloisRepresentation_eq_one_iff`: a Galois element acts
  trivially on cocharacters exactly when it acts trivially on characters.
* `TauCeti.TorusCommHopfAlgCat.cocharacterLattice_module_free` and
  `TauCeti.TorusCommHopfAlgCat.cocharacterLattice_module_finite`: the cocharacter lattice is
  finite free over `ℤ`.

## References

See J. S. Milne, *Algebraic Groups* (2017), Definitions 12.14 and 12.17.
-/

public section

namespace TauCeti

universe u

namespace TorusCommHopfAlgCat

variable {k : Type u} [Field k]

/-- A torus regarded as a group of multiplicative type. -/
noncomputable abbrev toMultiplicativeTypeCommHopfAlgCat (T : TorusCommHopfAlgCat k) :
    MultiplicativeTypeCommHopfAlgCat k :=
  ⟨T.obj, torusCommHopfAlgProperty.multiplicativeType k T.obj T.property⟩

/-- The geometric character lattice of a torus is a free `ℤ`-module. -/
theorem additiveCharacterGroup_module_free (T : TorusCommHopfAlgCat k) :
    Module.Free ℤ (CommHopfAlgCat.additiveCharacterGroup T.obj.obj) :=
  CommHopfAlgCat.free_additiveCharacterGroup T.obj.obj
    (T.property.geometricallyReduced k T.obj) (T.property.geometricallyConnected k T.obj)

/-- The character--cocharacter pairing of a torus is perfect. -/
noncomputable instance instCharacterCocharacterPairingIsPerfPair (T : TorusCommHopfAlgCat k) :
    (MultiplicativeTypeCommHopfAlgCat.characterCocharacterPairing
      (toMultiplicativeTypeCommHopfAlgCat T)).IsPerfPair := by
  have := additiveCharacterGroup_module_free T
  apply LinearMap.IsPerfPair.congr
    (p := Module.Dual.eval ℤ (CommHopfAlgCat.additiveCharacterGroup T.obj.obj))
    (LinearEquiv.refl ℤ _) (MultiplicativeTypeCommHopfAlgCat.cocharacterLatticeLinearEquivDual
      (toMultiplicativeTypeCommHopfAlgCat T))
  ext x f
  simp

/-- An element of the absolute Galois group acts trivially on the cocharacters of a torus exactly
when it acts trivially on the geometric characters. -/
theorem cocharacterGaloisRepresentation_eq_one_iff (T : TorusCommHopfAlgCat k)
    (σ : Field.absoluteGaloisGroup k) :
    MultiplicativeTypeCommHopfAlgCat.cocharacterGaloisRepresentation
        (toMultiplicativeTypeCommHopfAlgCat T) σ = 1 ↔
      ∀ χ : CommHopfAlgCat.geometricCharacterGroup T.obj.obj, σ • χ = χ := by
  refine ⟨fun h χ ↦ Additive.ofMul.injective ?_, fun h ↦ LinearMap.ext fun y ↦ ?_⟩
  · refine (LinearMap.IsPerfPair.bijective_left
      (MultiplicativeTypeCommHopfAlgCat.characterCocharacterPairing
        (toMultiplicativeTypeCommHopfAlgCat T))).injective (LinearMap.ext fun y ↦ ?_)
    have hy := MultiplicativeTypeCommHopfAlgCat.characterCocharacterPairing_galois_invariant
      (toMultiplicativeTypeCommHopfAlgCat T) σ (.ofMul χ) y
    rwa [h] at hy
  · exact MultiplicativeTypeCommHopfAlgCat.smul_cocharacter_eq_of_forall_smul_eq _ h y

/-- The cocharacter lattice of a torus is free over the integers. -/
theorem cocharacterLattice_module_free (T : TorusCommHopfAlgCat k) :
    Module.Free ℤ (MultiplicativeTypeCommHopfAlgCat.cocharacterLattice
      (toMultiplicativeTypeCommHopfAlgCat T)) := by
  have := additiveCharacterGroup_module_free T
  exact Module.Free.of_equiv
    (MultiplicativeTypeCommHopfAlgCat.cocharacterLatticeLinearEquivDual
      (toMultiplicativeTypeCommHopfAlgCat T)).symm

/-- The cocharacter lattice of a torus is finitely generated over the integers. -/
theorem cocharacterLattice_module_finite (T : TorusCommHopfAlgCat k) :
    Module.Finite ℤ (MultiplicativeTypeCommHopfAlgCat.cocharacterLattice
      (toMultiplicativeTypeCommHopfAlgCat T)) := by
  have := additiveCharacterGroup_module_free T
  exact Module.Finite.equiv
    (MultiplicativeTypeCommHopfAlgCat.cocharacterLatticeLinearEquivDual
      (toMultiplicativeTypeCommHopfAlgCat T)).symm

/-- The character and cocharacter lattices of a torus have the same rank. -/
theorem finrank_cocharacterLattice_eq_characterLattice (T : TorusCommHopfAlgCat k) :
    Module.finrank ℤ (MultiplicativeTypeCommHopfAlgCat.cocharacterLattice
      (toMultiplicativeTypeCommHopfAlgCat T)) =
      Module.finrank ℤ (CommHopfAlgCat.additiveCharacterGroup T.obj.obj) := by
  have := additiveCharacterGroup_module_free T
  exact (Module.finrank_of_isPerfPair
    (MultiplicativeTypeCommHopfAlgCat.characterCocharacterPairing
      (toMultiplicativeTypeCommHopfAlgCat T))).symm

/-- A torus cocharacter lattice is noncanonically a finite-rank free abelian group. -/
theorem exists_cocharacterLattice_linearEquiv (T : TorusCommHopfAlgCat k) :
    ∃ n : ℕ, Nonempty
      (MultiplicativeTypeCommHopfAlgCat.cocharacterLattice
        (toMultiplicativeTypeCommHopfAlgCat T) ≃ₗ[ℤ] (Fin n → ℤ)) := by
  obtain ⟨n, ⟨e⟩⟩ := exists_characterLattice_addEquiv_of_torus k T.obj T.property
  exact ⟨n, ⟨
    (MultiplicativeTypeCommHopfAlgCat.cocharacterLatticeLinearEquivDual
      (toMultiplicativeTypeCommHopfAlgCat T)).trans
        (e.toIntLinearEquiv.symm.dualMap.trans (Finsupp.llift ℤ ℤ ℤ (Fin n)).symm)⟩⟩

end TorusCommHopfAlgCat

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.GeneralLinearGroup.Unipotent
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Unipotent matrix automorphisms

This file relates unipotence of the natural linear action of an invertible matrix to nilpotence
of the matrix obtained by subtracting the identity. An injective homomorphism of scalar rings
preserves and reflects unipotence in the standard representation.

## Main declarations

* `LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff` — a matrix acts unipotently exactly when
  subtracting the identity from the matrix gives a nilpotent matrix.
* `Matrix.GeneralLinearGroup.isUnipotent_toLin_map_iff` — extending scalars along an injective
  ring homomorphism preserves and reflects unipotence.
-/

public section

namespace LinearMap.GeneralLinearGroup

universe u

/-- An element of the general linear group is unipotent in its natural representation exactly
when subtracting the identity from its underlying matrix gives a nilpotent matrix. -/
theorem isUnipotent_toLin_iff
    (m : Type*) [Fintype m] [DecidableEq m] (R : Type u) [CommRing R] (g : GL m R) :
    IsUnipotent (Matrix.GeneralLinearGroup.toLin g) ↔
      _root_.IsNilpotent ((g : Matrix m m R) - 1) := by
  rw [isUnipotent_def, ← Matrix.isNilpotent_mulVecLin_iff]
  congr! 1
  ext v
  simp [Matrix.GeneralLinearGroup.coe_toLin]

end LinearMap.GeneralLinearGroup

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n]

/-- Extending scalars preserves and reflects unipotence in the standard representation. -/
theorem isUnipotent_toLin_map_iff [DecidableEq n]
    {R S : Type*} [CommRing R] [CommRing S]
    {φ : R →+* S} (hφ : Function.Injective φ) (g : GL n R) :
    (GeneralLinearGroup.toLin (GeneralLinearGroup.map φ g)).IsUnipotent ↔
      (GeneralLinearGroup.toLin g).IsUnipotent := by
  rw [LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff,
    LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff]
  have hi : Function.Injective (φ.mapMatrix (m := n)) := Matrix.map_injective hφ
  have hmap : (GeneralLinearGroup.map φ g).val = φ.mapMatrix g.val := by
    ext i j
    exact GeneralLinearGroup.map_apply φ i j g
  rw [← IsNilpotent.map_iff hi, _root_.map_sub, _root_.map_one, hmap]

end Matrix.GeneralLinearGroup

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.JordanChevalley.Multiplicative
public import TauCeti.RepresentationTheory.SymmetricPower
import TauCeti.LinearAlgebra.SymmetricPower.Derivation
import TauCeti.LinearAlgebra.SymmetricPower.Semisimple

/-!
# Symmetric powers of multiplicative Jordan decompositions

The symmetric powers `(Representation.symmetricPower (Units.coeHom _) m).toHomUnits` of the
tautological representation preserve unipotent automorphisms over any field, and semisimple
automorphisms over a perfect field. Over a perfect field they therefore preserve the
multiplicative Jordan decomposition.

## Main results

* `LinearMap.GeneralLinearGroup.IsUnipotent.symmetricPower`,
  `.IsSemisimple.symmetricPower`: symmetric powers of unipotent and semisimple automorphisms.
* `LinearMap.GeneralLinearGroup.semisimplePart_symmetricPower`, `.unipotentPart_symmetricPower`:
  the Jordan factors of a symmetric power.
-/

public section

namespace LinearMap.GeneralLinearGroup

open Module

variable {K : Type} {V : Type*} [Field K] [AddCommGroup V] [Module K V] (m : ℕ)

/-- The symmetric powers of a unipotent automorphism are unipotent. -/
theorem IsUnipotent.symmetricPower {g : GeneralLinearGroup K V} (hg : IsUnipotent g) :
    IsUnipotent ((Representation.symmetricPower (Units.coeHom (End K V)) m).toHomUnits g) := by
  rw [isUnipotent_def, MonoidHom.coe_toHomUnits, Representation.symmetricPower_apply,
    Units.coeHom_apply]
  exact SymmetricPower.isNilpotent_map_sub_one ((isUnipotent_def g).1 hg) m

variable [PerfectField K] [FiniteDimensional K V]

/-- The symmetric powers of a semisimple automorphism are semisimple. -/
theorem IsSemisimple.symmetricPower {g : GeneralLinearGroup K V} (hg : IsSemisimple g) :
    IsSemisimple ((Representation.symmetricPower (Units.coeHom (End K V)) m).toHomUnits g) := by
  rw [isSemisimple_def, MonoidHom.coe_toHomUnits, Representation.symmetricPower_apply,
    Units.coeHom_apply]
  exact ((isSemisimple_def g).1 hg).symmetricPower m

variable (g : GeneralLinearGroup K V)

/-- The semisimple part of a symmetric power is the symmetric power of the semisimple part. -/
@[simp]
theorem semisimplePart_symmetricPower :
    semisimplePart ((Representation.symmetricPower (Units.coeHom (End K V)) m).toHomUnits g) =
      (Representation.symmetricPower (Units.coeHom (End K V)) m).toHomUnits (semisimplePart g) :=
  semisimplePart_map _ (fun h ↦ h.symmetricPower m) (fun h ↦ h.symmetricPower m) g

/-- The unipotent part of a symmetric power is the symmetric power of the unipotent part. -/
@[simp]
theorem unipotentPart_symmetricPower :
    unipotentPart ((Representation.symmetricPower (Units.coeHom (End K V)) m).toHomUnits g) =
      (Representation.symmetricPower (Units.coeHom (End K V)) m).toHomUnits (unipotentPart g) :=
  unipotentPart_map _ (fun h ↦ h.symmetricPower m) (fun h ↦ h.symmetricPower m) g

end LinearMap.GeneralLinearGroup

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.JordanChevalley.Multiplicative
public import Mathlib.RepresentationTheory.Basic
import TauCeti.LinearAlgebra.Dual.Exp
import TauCeti.LinearAlgebra.Dual.Semisimple

/-!
# Contragredients of multiplicative Jordan decompositions

The contragredient `g ↦ (g⁻¹)ᵗ` from `GL(V)` to `GL(V^∨)` is the dual of the tautological
representation, `(Representation.dual (Units.coeHom _)).toHomUnits`. It preserves semisimple and
unipotent automorphisms, so over a perfect field it preserves the multiplicative Jordan
decomposition.

## Main results

* `LinearMap.GeneralLinearGroup.IsSemisimple.dual_toHomUnits`,
  `.IsUnipotent.dual_toHomUnits`: contragredients of semisimple and unipotent automorphisms.
* `LinearMap.GeneralLinearGroup.semisimplePart_dual_toHomUnits`, `.unipotentPart_dual_toHomUnits`:
  the Jordan factors of a contragredient.
-/

public section

namespace LinearMap.GeneralLinearGroup

open Module

variable {K V : Type*} [Field K] [PerfectField K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (g : GeneralLinearGroup K V)

omit [PerfectField K] in
/-- The contragredient of a semisimple automorphism is semisimple. -/
theorem IsSemisimple.dual_toHomUnits {g : GeneralLinearGroup K V} (hg : IsSemisimple g) :
    IsSemisimple ((Representation.dual (Units.coeHom (End K V))).toHomUnits g) := by
  rw [isSemisimple_def, MonoidHom.coe_toHomUnits, Representation.dual_apply,
    Units.coeHom_apply, ← LinearMap.dualMap_def]
  exact ((isSemisimple_def _).1 hg.inv).dualMap

omit [PerfectField K] [FiniteDimensional K V] in
/-- The contragredient of a unipotent automorphism is unipotent. -/
theorem IsUnipotent.dual_toHomUnits {g : GeneralLinearGroup K V} (hg : IsUnipotent g) :
    IsUnipotent ((Representation.dual (Units.coeHom (End K V))).toHomUnits g) := by
  rw [isUnipotent_def, MonoidHom.coe_toHomUnits, Representation.dual_apply,
    Units.coeHom_apply]
  have h := ((isUnipotent_def _).1 hg.inv).dualMap
  rwa [LinearMap.dualMap_def, map_sub, End.one_eq_id, ← LinearMap.dualMap_def LinearMap.id,
    LinearMap.dualMap_id, ← End.one_eq_id] at h

/-- The semisimple part of the contragredient is the contragredient of the semisimple part. -/
@[simp]
theorem semisimplePart_dual_toHomUnits :
    semisimplePart ((Representation.dual (Units.coeHom (End K V))).toHomUnits g) =
      (Representation.dual (Units.coeHom (End K V))).toHomUnits (semisimplePart g) :=
  semisimplePart_map _ (fun h ↦ h.dual_toHomUnits) (fun h ↦ h.dual_toHomUnits) g

/-- The unipotent part of the contragredient is the contragredient of the unipotent part. -/
@[simp]
theorem unipotentPart_dual_toHomUnits :
    unipotentPart ((Representation.dual (Units.coeHom (End K V))).toHomUnits g) =
      (Representation.dual (Units.coeHom (End K V))).toHomUnits (unipotentPart g) :=
  unipotentPart_map _ (fun h ↦ h.dual_toHomUnits) (fun h ↦ h.dual_toHomUnits) g

end LinearMap.GeneralLinearGroup

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.JordanChevalley.Multiplicative
public import TauCeti.RepresentationTheory.SymmetricPower
public import Mathlib.RepresentationTheory.Basic
import TauCeti.LinearAlgebra.Dual.Exp
import TauCeti.LinearAlgebra.Dual.Semisimple
import TauCeti.LinearAlgebra.SymmetricPower.Semisimple

/-!
# The multiplicative Jordan decomposition under homomorphisms

A group homomorphism between general linear groups which preserves semisimple and unipotent elements
preserves the multiplicative Jordan decomposition
(`LinearMap.GeneralLinearGroup.semisimplePart_map`). This file records three instances over perfect
fields: homomorphisms induced by an algebra homomorphism between endomorphism algebras, such as
scalar extension along a field extension; the contragredient `g ↦ (g⁻¹)ᵗ` from `GL(V)` to
`GL(V^∨)`, which is the dual of the tautological representation,
`(Representation.dual (Units.coeHom _)).toHomUnits`; and, in characteristic zero, the symmetric
powers `(Representation.symmetricPower (Units.coeHom _) m).toHomUnits`.

## Main results

* `LinearMap.GeneralLinearGroup.semisimplePart_unitsMap`, `.unipotentPart_unitsMap`: algebra
  homomorphisms.
* `LinearMap.GeneralLinearGroup.semisimplePart_contragredient`, `.unipotentPart_contragredient`:
  contragredients.
* `LinearMap.GeneralLinearGroup.semisimplePart_symmetricPower`, `.unipotentPart_symmetricPower`:
  symmetric powers.
-/

public section

namespace LinearMap.GeneralLinearGroup

open Module

variable {K L V W : Type*} [Field K] [PerfectField K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Field L] [PerfectField L] [AddCommGroup W] [Module L W]
  [FiniteDimensional L W]

section AlgHom

omit [PerfectField K] [FiniteDimensional K V] [PerfectField L] [FiniteDimensional L W] in
/-- An algebra homomorphism between endomorphism algebras preserves unipotent automorphisms. -/
theorem IsUnipotent.unitsMap [Algebra K (End L W)] {g : GeneralLinearGroup K V}
    (hg : IsUnipotent g) (φ : End K V →ₐ[K] End L W) :
    IsUnipotent (Units.map (φ : End K V →* End L W) g) := by
  rw [isUnipotent_def] at hg ⊢
  simpa using hg.map φ

variable [Algebra K L] [Module K W] [IsScalarTower K L W]

omit [PerfectField L] [FiniteDimensional L W] in
/-- An algebra homomorphism between endomorphism algebras preserves semisimple automorphisms, if
the source is over a perfect field. -/
theorem IsSemisimple.unitsMap {g : GeneralLinearGroup K V} (hg : IsSemisimple g)
    (φ : End K V →ₐ[K] End L W) : IsSemisimple (Units.map (φ : End K V →* End L W) g) := by
  rw [isSemisimple_def] at hg ⊢
  have hp : (minpoly K (g : End K V)).Separable :=
    PerfectField.separable_iff_squarefree.2 hg.minpoly_squarefree
  refine End.isSemisimple_of_squarefree_aeval_eq_zero (hp.map (f := algebraMap K L)).squarefree ?_
  rw [Units.coe_map, Polynomial.aeval_map_algebraMap]
  exact (Polynomial.aeval_algHom_apply φ (g : End K V) _).trans (by rw [minpoly.aeval, map_zero])

variable (φ : End K V →ₐ[K] End L W) (g : GeneralLinearGroup K V)

/-- **Semisimple parts are preserved by algebra homomorphisms** between endomorphism algebras,
for instance by scalar extension. -/
theorem semisimplePart_unitsMap :
    semisimplePart (Units.map (φ : End K V →* End L W) g) =
      Units.map (φ : End K V →* End L W) (semisimplePart g) :=
  semisimplePart_map _ (fun h ↦ h.unitsMap φ) (fun h ↦ h.unitsMap φ) g

/-- **Unipotent parts are preserved by algebra homomorphisms** between endomorphism algebras,
for instance by scalar extension. -/
theorem unipotentPart_unitsMap :
    unipotentPart (Units.map (φ : End K V →* End L W) g) =
      Units.map (φ : End K V →* End L W) (unipotentPart g) :=
  unipotentPart_map _ (fun h ↦ h.unitsMap φ) (fun h ↦ h.unitsMap φ) g

end AlgHom

section Contragredient

variable (g : GeneralLinearGroup K V)

omit [PerfectField K] in
/-- The contragredient of a semisimple automorphism is semisimple. -/
theorem IsSemisimple.contragredient {g : GeneralLinearGroup K V} (hg : IsSemisimple g) :
    IsSemisimple ((Representation.dual (Units.coeHom (End K V))).toHomUnits g) := by
  rw [isSemisimple_def, MonoidHom.coe_toHomUnits, Representation.dual_apply]
  exact ((isSemisimple_def _).1 hg.inv).dualMap

omit [PerfectField K] [FiniteDimensional K V] in
/-- The contragredient of a unipotent automorphism is unipotent. -/
theorem IsUnipotent.contragredient {g : GeneralLinearGroup K V} (hg : IsUnipotent g) :
    IsUnipotent ((Representation.dual (Units.coeHom (End K V))).toHomUnits g) := by
  rw [isUnipotent_def, MonoidHom.coe_toHomUnits, Representation.dual_apply]
  convert ((isUnipotent_def _).1 hg.inv).dualMap using 1
  ext φ v
  simp [Dual.transpose_apply]

/-- The semisimple part of the contragredient is the contragredient of the semisimple part. -/
@[simp]
theorem semisimplePart_contragredient :
    semisimplePart ((Representation.dual (Units.coeHom (End K V))).toHomUnits g) =
      (Representation.dual (Units.coeHom (End K V))).toHomUnits (semisimplePart g) :=
  semisimplePart_map _ (fun h ↦ h.contragredient) (fun h ↦ h.contragredient) g

/-- The unipotent part of the contragredient is the contragredient of the unipotent part. -/
@[simp]
theorem unipotentPart_contragredient :
    unipotentPart ((Representation.dual (Units.coeHom (End K V))).toHomUnits g) =
      (Representation.dual (Units.coeHom (End K V))).toHomUnits (unipotentPart g) :=
  unipotentPart_map _ (fun h ↦ h.contragredient) (fun h ↦ h.contragredient) g

end Contragredient

section SymmetricPower

variable {K : Type} {V : Type*} [Field K] [AddCommGroup V] [Module K V] (m : ℕ)

/-- In characteristic zero, the symmetric powers of a unipotent automorphism are unipotent. -/
theorem IsUnipotent.symmetricPower [CharZero K] {g : GeneralLinearGroup K V}
    (hg : IsUnipotent g) :
    IsUnipotent ((Representation.symmetricPower (Units.coeHom (End K V)) m).toHomUnits g) := by
  rw [isUnipotent_def, MonoidHom.coe_toHomUnits, Representation.symmetricPower_apply]
  exact ((isUnipotent_def g).1 hg).symmetricPower_map_sub_one m

/-- The symmetric powers of a semisimple automorphism are semisimple. -/
theorem IsSemisimple.symmetricPower [PerfectField K] [FiniteDimensional K V]
    {g : GeneralLinearGroup K V} (hg : IsSemisimple g) :
    IsSemisimple ((Representation.symmetricPower (Units.coeHom (End K V)) m).toHomUnits g) := by
  rw [isSemisimple_def, MonoidHom.coe_toHomUnits, Representation.symmetricPower_apply]
  exact ((isSemisimple_def g).1 hg).symmetricPower m

variable [CharZero K] [FiniteDimensional K V] (g : GeneralLinearGroup K V)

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

end SymmetricPower

end LinearMap.GeneralLinearGroup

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
import TauCeti.LinearAlgebra.SymmetricPower.Derivation
import TauCeti.LinearAlgebra.SymmetricPower.Semisimple

/-!
# The multiplicative Jordan decomposition under homomorphisms

A group homomorphism between general linear groups which preserves semisimple and unipotent elements
preserves the multiplicative Jordan decomposition
(`LinearMap.GeneralLinearGroup.semisimplePart_map`). This file records three instances over perfect
fields: homomorphisms induced by a ring homomorphism between endomorphism rings which carries
scalars to scalars, such as an algebra homomorphism or scalar extension of the value field (see
`TauCeti.LinearAlgebra.JordanChevalley.ScalarExtension`); the contragredient `g ↦ (g⁻¹)ᵗ` from
`GL(V)` to `GL(V^∨)`, which is the dual of the tautological representation,
`(Representation.dual (Units.coeHom _)).toHomUnits`; and the symmetric powers
`(Representation.symmetricPower (Units.coeHom _) m).toHomUnits`.

## Main results

* `LinearMap.GeneralLinearGroup.IsSemisimple.unitsMap`, `.IsUnipotent.unitsMap`: ring
  homomorphisms between endomorphism rings carrying scalars to scalars preserve semisimple and
  unipotent automorphisms.
* `LinearMap.GeneralLinearGroup.semisimplePart_unitsMap`, `.unipotentPart_unitsMap`: algebra
  homomorphisms.
* `LinearMap.GeneralLinearGroup.semisimplePart_dual_toHomUnits`, `.unipotentPart_dual_toHomUnits`:
  contragredients.
* `LinearMap.GeneralLinearGroup.semisimplePart_symmetricPower`, `.unipotentPart_symmetricPower`:
  symmetric powers.
-/

public section

namespace LinearMap.GeneralLinearGroup

open Module

section Unipotent

variable {K L V W : Type*} [Semiring K] [AddCommGroup V] [Module K V] [Semiring L]
  [AddCommGroup W] [Module L W]

/-- A ring homomorphism between endomorphism rings preserves unipotent automorphisms. -/
theorem IsUnipotent.unitsMap {g : GeneralLinearGroup K V} (hg : IsUnipotent g)
    (φ : End K V →+* End L W) : IsUnipotent (Units.map (φ : End K V →* End L W) g) := by
  rw [isUnipotent_def] at hg ⊢
  simpa using hg.map φ

end Unipotent

variable {K L V W : Type*} [Field K] [PerfectField K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Field L] [PerfectField L] [AddCommGroup W] [Module L W]
  [FiniteDimensional L W]

section RingHom

omit [PerfectField L] [FiniteDimensional L W] in
/-- A ring homomorphism between endomorphism rings that carries scalars to scalars along a field
homomorphism `σ : K →+* L` preserves semisimple automorphisms, if the source is over a perfect
field. -/
theorem IsSemisimple.unitsMap {g : GeneralLinearGroup K V} (hg : IsSemisimple g) (σ : K →+* L)
    (φ : End K V →+* End L W)
    (hφ : (algebraMap L (End L W)).comp σ = φ.comp (algebraMap K (End K V))) :
    IsSemisimple (Units.map (φ : End K V →* End L W) g) := by
  rw [isSemisimple_def] at hg ⊢
  have hp : (minpoly K (g : End K V)).Separable :=
    PerfectField.separable_iff_squarefree.2 hg.minpoly_squarefree
  refine End.isSemisimple_of_squarefree_aeval_eq_zero (hp.map (f := σ)).squarefree ?_
  rw [Units.coe_map, MonoidHom.coe_ofClass, ← Polynomial.map_aeval_eq_aeval_map hφ, minpoly.aeval,
    map_zero]

end RingHom

section AlgHom

variable [Algebra K L] [Module K W] [IsScalarTower K L W]

variable (φ : End K V →ₐ[K] End L W) (g : GeneralLinearGroup K V)

/-- **Semisimple parts are preserved by algebra homomorphisms** between endomorphism algebras,
for instance by scalar extension. -/
@[simp]
theorem semisimplePart_unitsMap :
    semisimplePart (Units.map (φ : End K V →* End L W) g) =
      Units.map (φ : End K V →* End L W) (semisimplePart g) :=
  semisimplePart_map _ (fun h ↦ h.unitsMap (algebraMap K L) φ.toRingHom (by ext; simp))
    (fun h ↦ h.unitsMap φ.toRingHom) g

/-- **Unipotent parts are preserved by algebra homomorphisms** between endomorphism algebras,
for instance by scalar extension. -/
@[simp]
theorem unipotentPart_unitsMap :
    unipotentPart (Units.map (φ : End K V →* End L W) g) =
      Units.map (φ : End K V →* End L W) (unipotentPart g) :=
  unipotentPart_map _ (fun h ↦ h.unitsMap (algebraMap K L) φ.toRingHom (by ext; simp))
    (fun h ↦ h.unitsMap φ.toRingHom) g

end AlgHom

section Dual

variable (g : GeneralLinearGroup K V)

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

end Dual

section SymmetricPower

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

end SymmetricPower

end LinearMap.GeneralLinearGroup

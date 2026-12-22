/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.JordanChevalley.Multiplicative
public import TauCeti.LinearAlgebra.Dual.Contragredient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.Dual.Exp

/-!
# The multiplicative Jordan decomposition under homomorphisms

A group homomorphism `F` between general linear groups which preserves semisimple and unipotent
elements preserves the multiplicative Jordan decomposition. This file records the general statement
and two instances over perfect fields: homomorphisms induced by an algebra homomorphism between
endomorphism algebras, such as scalar extension along a field extension; and the contragredient.

## Main definitions

* `LinearMap.GeneralLinearGroup.contragredient`: the homomorphism `g ↦ (g⁻¹)ᵗ` from `GL(V)` to
  `GL(V^∨)`.

## Main results

* `LinearMap.GeneralLinearGroup.semisimplePart_map`, `.unipotentPart_map`: the general statement.
* `LinearMap.GeneralLinearGroup.semisimplePart_unitsMap`: algebra homomorphisms.
* `LinearMap.GeneralLinearGroup.semisimplePart_contragredient`: contragredients.
-/

public section

open Polynomial

namespace Module.End

/-- Applying a polynomial commutes with transposition. -/
theorem aeval_dualMap {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] (f : End R M)
    (p : R[X]) : aeval f.dualMap p = (aeval f p).dualMap := by
  have hpow (n : ℕ) : (f ^ n).dualMap = f.dualMap ^ n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, pow_succ', ← ih]; rfl
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
    ext φ v
    simp
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, ← hpow]
    ext φ v
    simp

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The transpose of a semisimple endomorphism is semisimple. -/
theorem IsSemisimple.dualMap {f : End K V} (hf : f.IsSemisimple) :
    IsSemisimple (R := K) (M := Module.Dual K V) f.dualMap :=
  isSemisimple_of_squarefree_aeval_eq_zero hf.minpoly_squarefree
    (by rw [aeval_dualMap, minpoly.aeval]; ext φ v; simp)

end Module.End

namespace LinearMap.GeneralLinearGroup

open Module

variable {K L V W : Type*} [Field K] [PerfectField K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Field L] [PerfectField L] [AddCommGroup W] [Module L W]
  [FiniteDimensional L W]

section Map

variable (F : GeneralLinearGroup K V →* GeneralLinearGroup L W)
  (hs : ∀ {a}, IsSemisimple a → IsSemisimple (F a))
  (hu : ∀ {a}, IsUnipotent a → IsUnipotent (F a)) (g : GeneralLinearGroup K V)

include hs hu

/-- A group homomorphism preserving semisimple and unipotent automorphisms preserves the
multiplicative Jordan decomposition. -/
theorem jordanDecomposition_map :
    jordanDecomposition (F g) = (F (semisimplePart g), F (unipotentPart g)) :=
  ((eq_jordanDecomposition_iff _ _ _).2
    ⟨hs (isSemisimple_semisimplePart g), hu (isUnipotent_unipotentPart g),
      (commute_semisimplePart_unipotentPart g).map F,
      by rw [← map_mul, semisimplePart_mul_unipotentPart]⟩).symm

/-- A group homomorphism preserving semisimple and unipotent automorphisms preserves semisimple
parts. -/
theorem semisimplePart_map : semisimplePart (F g) = F (semisimplePart g) := by
  rw [semisimplePart_def (F g), jordanDecomposition_map F hs hu]

/-- A group homomorphism preserving semisimple and unipotent automorphisms preserves unipotent
parts. -/
theorem unipotentPart_map : unipotentPart (F g) = F (unipotentPart g) := by
  rw [unipotentPart_def (F g), jordanDecomposition_map F hs hu]

end Map

/-- The semisimple part of a power is the corresponding power of the semisimple part. -/
@[simp]
theorem semisimplePart_zpow (g : GeneralLinearGroup K V) (m : ℤ) :
    semisimplePart (g ^ m) = semisimplePart g ^ m := by
  rw [← mul_left_inj (unipotentPart (g ^ m)), semisimplePart_mul_unipotentPart, unipotentPart_zpow,
    ← (commute_semisimplePart_unipotentPart g).mul_zpow, semisimplePart_mul_unipotentPart]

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
  rw [Units.coe_map, aeval_map_algebraMap]
  exact (aeval_algHom_apply φ (g : End K V) _).trans (by rw [minpoly.aeval, map_zero])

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

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

variable (R M) in
/-- **The contragredient** `g ↦ (g⁻¹)ᵗ`, as a homomorphism from `GL(M)` to `GL(M^∨)`: Mathlib's
units of the endomorphism ring in place of the linear automorphisms of
`LinearEquiv.contragredientHom`. -/
def contragredient : GeneralLinearGroup R M →* GeneralLinearGroup R (Dual R M) :=
  ((generalLinearEquiv R (Dual R M)).symm.toMonoidHom.comp
    (LinearEquiv.contragredientHom R M)).comp (generalLinearEquiv R M).toMonoidHom

/-- The contragredient of `g` is the transpose of `g⁻¹`. -/
@[simp]
theorem coe_contragredient (g : GeneralLinearGroup R M) :
    (contragredient R M g : End R (Dual R M)) =
      ((g⁻¹ : GeneralLinearGroup R M) : End R M).dualMap := by
  ext φ v
  exact LinearEquiv.contragredientHom_apply_apply (generalLinearEquiv R M g) φ v

variable (g : GeneralLinearGroup K V)

omit [PerfectField K] in
/-- The contragredient of a semisimple automorphism is semisimple. -/
theorem IsSemisimple.contragredient {g : GeneralLinearGroup K V} (hg : IsSemisimple g) :
    IsSemisimple (contragredient K V g) := by
  rw [isSemisimple_def, coe_contragredient]
  exact ((isSemisimple_def _).1 hg.inv).dualMap

omit [PerfectField K] [FiniteDimensional K V] in
/-- The contragredient of a unipotent automorphism is unipotent. -/
theorem IsUnipotent.contragredient {g : GeneralLinearGroup K V} (hg : IsUnipotent g) :
    IsUnipotent (contragredient K V g) := by
  rw [isUnipotent_def, coe_contragredient]
  convert ((isUnipotent_def _).1 hg.inv).dualMap using 1
  ext φ v
  simp

/-- The semisimple part of the contragredient is the contragredient of the semisimple part. -/
@[simp]
theorem semisimplePart_contragredient :
    semisimplePart (contragredient K V g) = contragredient K V (semisimplePart g) :=
  semisimplePart_map _ (fun h ↦ h.contragredient) (fun h ↦ h.contragredient) g

/-- The unipotent part of the contragredient is the contragredient of the unipotent part. -/
@[simp]
theorem unipotentPart_contragredient :
    unipotentPart (contragredient K V g) = contragredient K V (unipotentPart g) :=
  unipotentPart_map _ (fun h ↦ h.contragredient) (fun h ↦ h.contragredient) g

end Contragredient

end LinearMap.GeneralLinearGroup

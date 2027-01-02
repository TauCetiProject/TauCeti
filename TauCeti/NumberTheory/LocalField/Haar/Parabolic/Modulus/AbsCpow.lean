/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Haar.Parabolic.Modulus
public import TauCeti.NumberTheory.LocalField.QuasiCharacter
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.LeviProjection

/-!
# Complex powers of the modulus character of a parabolic subgroup

Let `F` be a nonarchimedean local field with residue field of order `q`, and `P` the standard
parabolic subgroup of `GL m F` for a ranking of the indices, with unipotent radical `N`. The modulus
character `TauCeti.blockModulusChar` of `P` depends on a unit `r` of the coefficients. For
coefficients in `ℂ` and `r = q ^ s` it is the quasi-character `|·| ^ s` of the determinant of the
adjoint action of `P` on the Lie algebra of `N`. For `s = 1 / 2` this is `δ_P^{1/2}`, by which
parabolic induction is normalized.

## Main results

* `TauCeti.blockModulusChar_apply_eq_normalizedAbsCpowCharacter`: for `r = q ^ s` the character is
  `p ↦ |det(Ad(p) | 𝔫)| ^ s`.
* `TauCeti.blockModulusChar_fin_two_apply_inclusion`: for `GL₂` and `r = q ^ s` the character is
  `diag(α, β) ↦ |α/β| ^ s` on the diagonal subgroup.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5 and Lemma 1.5.1.
-/

public section

open Matrix ValuativeRel

namespace TauCeti

variable {m α : Type*} [Fintype m] [DecidableEq m] [LinearOrder α] {F : Type*} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {b : m → α}

/-- **Complex powers of the modulus character**: if `r = q ^ s` for the order `q` of the residue
field, the modulus character for `r` is `p ↦ |det(Ad(p) | 𝔫)| ^ s`. For `s = 1 / 2` this is
`δ_P^{1/2}`. -/
theorem blockModulusChar_apply_eq_normalizedAbsCpowCharacter {r : ℂˣ} {s : ℂ}
    (hr : (r : ℂ) = (Nat.card 𝓀[F] : ℂ) ^ s) (p : blockTriangularGroup F b) :
    blockModulusChar F b r p = normalizedAbsCpowCharacter F s (blockRadicalAdDet F b p) := by
  ext
  rw [Units.blockModulusChar_apply, coe_normalizedAbsCpowCharacter_apply_eq_zpow]
  simp [hr, Complex.cpow_neg]

/-- **Complex powers of the modulus character of the upper triangular subgroup of `GL₂(F)`**: if
`r = q ^ s` for the order `q` of the residue field, the modulus character for `r` is
`diag(α, β) ↦ |α/β| ^ s` on the diagonal subgroup. For `s = 1 / 2` this is `δ_P^{1/2}`. -/
theorem blockModulusChar_fin_two_apply_inclusion {r : ℂˣ} {s : ℂ}
    (hr : (r : ℂ) = (Nat.card 𝓀[F] : ℂ) ^ s) (a : leviSubgroup (id : Fin 2 → Fin 2) F) :
    blockModulusChar F (id : Fin 2 → Fin 2) r
        (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup a) =
      normalizedAbsCpowCharacter F s
        ((piUnitsEquivLeviSubgroup Function.injective_id).symm a 0 /
          (piUnitsEquivLeviSubgroup Function.injective_id).symm a 1) := by
  obtain ⟨t, rfl⟩ := (piUnitsEquivLeviSubgroup (R := F) Function.injective_id).surjective a
  have h : Subgroup.inclusion leviSubgroup_le_blockTriangularGroup
      (piUnitsEquivLeviSubgroup Function.injective_id t) =
        Subgroup.inclusion (upperTriangularGroup_le_blockTriangularGroup monotone_id)
          (UpperTriangularGroup.diagonalHom t) := Subtype.ext (by simp)
  have ht : borelModulusChar (MonoidHom.id Fˣ) t = t 0 / t 1 := by
    simp [borelModulusChar_eq_prod_zpow_fin, div_eq_mul_inv]
  rw [ContinuousMulEquiv.symm_apply_apply, h,
    blockModulusChar_apply_eq_normalizedAbsCpowCharacter hr, blockRadicalAdDet_id,
    UpperTriangularGroup.diag_diagonalHom, ht]

end TauCeti

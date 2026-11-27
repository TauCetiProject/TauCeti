/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Chevalley

/-!
# The conjugation quotient of `GL₂`

For `H = GL₂` over a field `K`, the quotient map `χ : GL₂ ⟶ Conj_{GL₂}` is `(tr, det)`. On
`K`-points, `χ(g)` is the restriction of the point `g` to the conjugation invariants
(`TauCeti.GeneralLinear.GLTwoConjCheck.chi`); it sends the invariant coordinates `c₀, c₁` (the
coefficients of the characteristic polynomial of the generic matrix) to `det g` and `-tr g`
(`chi_charpolyCoeffInvariant_zero`, `chi_charpolyCoeffInvariant_one`), and two matrices have the
same image exactly when they have the same trace and determinant (`chi_eq_chi_iff`).

A unipotent matrix `(1 a; 0 1)` (Mathlib's `Matrix.GeneralLinearGroup.upperRightHom a`) and the
identity both map to `(tr, det) = (2, 1)` (`chi_upperRightHom`), although for `a ≠ 0` they are not
conjugate (`exists_conj_upperRightHom_eq_one_iff`): `χ` does not separate a non-semisimple class
from its semisimple part.
-/

public section

open Matrix

namespace TauCeti.GeneralLinear.GLTwoConjCheck

universe u

variable {K : Type u} [Field K]

/-- The image `χ(g)` of `g ∈ GL₂(K)` in `Conj_{GL₂}(K)`: the restriction of the `K`-point `g` of
`GL₂` to the conjugation invariants. -/
noncomputable def chi (g : GL (Fin 2) K) :
    HopfAlgebra.conjugationInvariants K (coordinateHopfAlgebra K 2) →ₐ[K] K :=
  (generalLinearToPoint (R := K) 2 g).ofConv.comp
    (HopfAlgebra.conjugationInvariants K (coordinateHopfAlgebra K 2)).val

/-- The matrix of the point `generalLinearToPoint g` is `g`. -/
theorem map_genericMatrix_generalLinearToPoint (g : GL (Fin 2) K) :
    (genericMatrix K 2).map (generalLinearToPoint (R := K) 2 g).ofConv = (g : Matrix _ _ K) := by
  rw [map_genericMatrix_eq_coe_pointToGeneralLinear, WithConv.toConv_ofConv,
    pointToGeneralLinear_generalLinearToPoint]

/-- `χ(g)` sends the invariant `c₀` to the constant coefficient `det g` of the characteristic
polynomial of `g`. -/
theorem chi_charpolyCoeffInvariant_zero (g : GL (Fin 2) K) :
    chi g (charpolyCoeffInvariant K 2 0) = det (g : Matrix (Fin 2) (Fin 2) K) := by
  simp [chi, ofConv_charpoly_coeff_genericMatrix, map_genericMatrix_generalLinearToPoint,
    charpoly_fin_two]

/-- `χ(g)` sends the invariant `c₁` to `-tr g`. -/
theorem chi_charpolyCoeffInvariant_one (g : GL (Fin 2) K) :
    chi g (charpolyCoeffInvariant K 2 1) = -trace (g : Matrix (Fin 2) (Fin 2) K) := by
  simp [chi, ofConv_charpoly_coeff_genericMatrix, map_genericMatrix_generalLinearToPoint,
    charpoly_fin_two]

/-- **`χ = (tr, det)` on `GL₂`**: two matrices have the same image in `Conj_{GL₂}(K)` exactly when
they have the same trace and determinant. -/
theorem chi_eq_chi_iff (g h : GL (Fin 2) K) :
    chi g = chi h ↔ trace (g : Matrix (Fin 2) (Fin 2) K) = trace (h : Matrix (Fin 2) (Fin 2) K) ∧
      det (g : Matrix (Fin 2) (Fin 2) K) = det (h : Matrix (Fin 2) (Fin 2) K) := by
  rw [chi, chi, comp_val_eq_iff_charpoly_eq, map_genericMatrix_generalLinearToPoint,
    map_genericMatrix_generalLinearToPoint, charpoly_fin_two, charpoly_fin_two]
  constructor
  · intro hc
    have h1 := congrArg (·.coeff 1) hc
    have h0 := congrArg (·.coeff 0) hc
    exact ⟨by simpa [Polynomial.coeff_X] using h1, by simpa using h0⟩
  · rintro ⟨ht, hd⟩
    rw [ht, hd]

/-- **A unipotent matrix and the identity have the same image `(2, 1)`** in `Conj_{GL₂}(K)`. -/
theorem chi_upperRightHom (a : K) : chi (GeneralLinearGroup.upperRightHom a) = chi 1 := by
  rw [chi_eq_chi_iff]
  simp [trace_fin_two, det_fin_two, one_fin_two]

/-- **The unipotent matrix `(1 a; 0 1)` is conjugate to the identity only when `a = 0`**: so
`χ`, which identifies the two, does not separate conjugacy classes of non-semisimple elements. -/
theorem exists_conj_upperRightHom_eq_one_iff (a : K) :
    (∃ P : GL (Fin 2) K, P * GeneralLinearGroup.upperRightHom a * P⁻¹ = 1) ↔ a = 0 := by
  simp only [conj_eq_one_iff, exists_const]
  exact GeneralLinearGroup.injective_upperRightHom.eq_iff' (AddChar.map_zero_eq_one _)

end TauCeti.GeneralLinear.GLTwoConjCheck

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `Matrix.GeneralLinearGroup.map_upperRightHom`.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
-- `Matrix.GeneralLinearGroup.mem_range_map_iff_det_mem_range`.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# A power-series deformation that is not conjugate to a constant one

Over a commutative ring `K`, a representation `ρ : G →* GL_r(K⟦t⟧)` is *constant* when it takes
values in the constant matrices `GL_r(K) ⊆ GL_r(K⟦t⟧)`, the image of
`Matrix.GeneralLinearGroup.map PowerSeries.C`. These examples accompany the constancy criterion
of A. Landesman and D. Litt, *Canonical representations of surface groups*, Ann. of Math. 199
(2024), Proposition 3.2.1, pp. 21–23 (arXiv:2205.15352v4), which gives conditions under which a
constant-determinant deformation of a representation over `ℂ⟦t⟧` is conjugate to a constant one.

* The representation `ρ_∞ : ℤ →* GL₂(K⟦t⟧)`, `n ↦ [[1, t], [0, 1]] ^ n`
  (`TauCeti.Examples.PowerSeriesDeformation.ρ`), reduces to the trivial representation modulo `t`
  (`map_constantCoeff_comp_ρ`) and has determinant `1` (`det_comp_ρ`). For nontrivial `K`, no
  element of `GL₂(K⟦t⟧)` conjugates it into the constant matrices
  (`not_exists_conj_mem_range_map_C`): a constant conjugate of `[[1, t], [0, 1]]` reduces to the
  identity modulo `t`, so it is the identity, while `[[1, t], [0, 1]] ≠ 1`.
* In rank one, if `det (ρ₁ g)` is a constant unit then `ρ₁ g` is a constant matrix, since a
  `1 × 1` matrix is its determinant. This is the case `f = PowerSeries.C` of
  `Matrix.GeneralLinearGroup.mem_range_map_iff_det_mem_range`, spelled out below.
-/

public section

namespace TauCeti.Examples.PowerSeriesDeformation

open Matrix GeneralLinearGroup PowerSeries

variable {K : Type*} [CommRing K]

/-- The representation `ρ_∞ : ℤ →* GL₂(K⟦t⟧)`, `n ↦ [[1, t], [0, 1]] ^ n`. -/
noncomputable def ρ : Multiplicative ℤ →* GL (Fin 2) K⟦X⟧ :=
  zpowersHom _ (upperRightHom X)

@[simp]
theorem ρ_apply (n : Multiplicative ℤ) :
    ρ n = upperRightHom (Multiplicative.toAdd n • (X : K⟦X⟧)) := by
  rw [ρ, zpowersHom_apply, AddChar.map_zsmul_eq_zpow]

-- Not a simp lemma: `simp` proves it from `ρ_apply`.
theorem ρ_ofAdd_one : ρ (Multiplicative.ofAdd (1 : ℤ)) = upperRightHom (X : K⟦X⟧) := by
  simp [ρ]

/-- `ρ_∞` reduces to the trivial representation modulo `t`. -/
theorem map_constantCoeff_comp_ρ :
    (GeneralLinearGroup.map constantCoeff).comp (ρ : Multiplicative ℤ →* GL (Fin 2) K⟦X⟧) = 1 := by
  ext1
  simp [-upperRightHom_apply, map_upperRightHom]

/-- `ρ_∞` has constant determinant `1`. -/
theorem det_comp_ρ :
    GeneralLinearGroup.det.comp (ρ : Multiplicative ℤ →* GL (Fin 2) K⟦X⟧) = 1 := by
  ext1
  simp [Units.ext_iff]

/-- A constant invertible matrix reduces to itself modulo `t`. -/
private theorem map_constantCoeff_map_C {n : Type*} [Fintype n] [DecidableEq n] (A : GL n K) :
    GeneralLinearGroup.map constantCoeff (GeneralLinearGroup.map (C : K →+* K⟦X⟧) A) = A := by
  ext
  simp

/-- **`ρ_∞` is not conjugate over `K⟦t⟧` to a constant representation.** -/
theorem not_exists_conj_mem_range_map_C [Nontrivial K] :
    ¬ ∃ P : GL (Fin 2) K⟦X⟧, ∀ n,
      P * ρ n * P⁻¹ ∈ (GeneralLinearGroup.map (C : K →+* K⟦X⟧)).range := by
  rintro ⟨P, hP⟩
  obtain ⟨A, hA⟩ := hP (Multiplicative.ofAdd 1)
  rw [ρ_ofAdd_one] at hA
  -- Reducing modulo `t`, the constant matrix `A` is the identity.
  have hA1 : A = 1 := by
    have h := congrArg (GeneralLinearGroup.map (constantCoeff : K⟦X⟧ →+* K)) hA
    rw [map_constantCoeff_map_C] at h
    simpa only [map_mul, map_inv, map_upperRightHom, constantCoeff_X, AddChar.map_zero_eq_one,
      mul_one, mul_inv_cancel] using h
  rw [hA1, map_one, eq_comm, mul_inv_eq_one, mul_eq_left] at hA
  exact X_ne_zero (injective_upperRightHom (hA.trans (AddChar.map_zero_eq_one _).symm))

-- The rank-one case: a constant determinant at `g` makes `ρ₁ g` constant.
example {G : Type*} [Monoid G] (ρ₁ : G →* GL (Fin 1) K⟦X⟧) (g : G)
    (h : GeneralLinearGroup.det (ρ₁ g) ∈ (Units.map ((C : K →+* K⟦X⟧) : K →* K⟦X⟧)).range) :
    ρ₁ g ∈ (GeneralLinearGroup.map (C : K →+* K⟦X⟧)).range :=
  (mem_range_map_iff_det_mem_range (C : K →+* K⟦X⟧) (ρ₁ g)).2 h

end TauCeti.Examples.PowerSeriesDeformation
